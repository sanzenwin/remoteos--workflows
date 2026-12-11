import { randomBytes, timingSafeEqual } from 'node:crypto';
import { spawn as spawnProcess } from 'node:child_process';
import { closeSync, mkdirSync, openSync } from 'node:fs';
import fsp from 'node:fs/promises';
import { createServer } from 'node:http';
import { createRequire } from 'node:module';
import os from 'node:os';
import path from 'node:path';
import { setTimeout as sleep } from 'node:timers/promises';
import { fileURLToPath } from 'node:url';
import { gunzipSync, gzipSync } from 'node:zlib';
import {
  newHandshake,
  channelFromHandshake,
  decodePsk,
  canonicalQuery,
} from './channel.mjs';

/**
 * Pure helpers shared by the runner-side agent. Nothing here touches the
 * network, the filesystem or the clock, so every function is safe to unit
 * test in isolation.
 *
 * All ranges are half-open `[start, end)` unless noted otherwise.
 */

const BYTE_RANGE = /^bytes=(\d*)-(\d*)$/;
const JOURNAL_LINE = /^(\d+) (\d+)$/;

/** Compare two tokens without leaking their common prefix length. */
export function constantTimeEqual(a, b) {
  const left = Buffer.from(a, 'utf8');
  const right = Buffer.from(b, 'utf8');
  // timingSafeEqual throws on length mismatch; differing lengths are already
  // distinguishable from the answer, so reject them up front.
  if (left.length !== right.length) return false;
  return timingSafeEqual(left, right);
}

/**
 * Parse a single-range `Range` header against a resource of `size` bytes.
 * Returns `null` when no header was sent. `end` is inclusive, matching HTTP.
 * Throws `RangeError` for malformed, multi-range or unsatisfiable requests.
 */
export function parseByteRange(header, size) {
  if (header === undefined) return null;

  const match = BYTE_RANGE.exec(header.trim());
  if (!match) throw new RangeError(`unsupported byte range: ${header}`);
  const [, first, second] = match;
  if (first === '' && second === '') throw new RangeError(`empty byte range: ${header}`);

  if (first === '') {
    const suffix = Number(second);
    if (suffix <= 0 || size <= 0) throw new RangeError(`unsatisfiable byte range: ${header}`);
    return { start: Math.max(0, size - suffix), end: size - 1 };
  }

  const start = Number(first);
  if (start >= size) throw new RangeError(`unsatisfiable byte range: ${header}`);
  const end = second === '' ? size - 1 : Math.min(Number(second), size - 1);
  if (start > end) throw new RangeError(`unsatisfiable byte range: ${header}`);
  return { start, end };
}

/** Sort, drop empty and merge overlapping or adjacent half-open ranges. */
export function mergeRanges(ranges) {
  const sorted = ranges
    .filter(([start, end]) => end > start)
    .map(([start, end]) => [start, end])
    .sort((a, b) => a[0] - b[0]);

  const merged = [];
  for (const [start, end] of sorted) {
    const last = merged[merged.length - 1];
    if (last && start <= last[1]) {
      last[1] = Math.max(last[1], end);
    } else {
      merged.push([start, end]);
    }
  }
  return merged;
}

/** Return the `[start, end)` holes inside `[0, size)` not covered by `covered`. */
export function missingRanges(covered, size) {
  const missing = [];
  let cursor = 0;
  for (const [rawStart, rawEnd] of mergeRanges(covered)) {
    const start = Math.max(0, rawStart);
    const end = Math.min(size, rawEnd);
    if (end <= start) continue;
    if (start > cursor) missing.push([cursor, start]);
    cursor = Math.max(cursor, end);
  }
  if (cursor < size) missing.push([cursor, size]);
  return missing;
}

/**
 * Read a journal of `<start> <end>` lines. Blank lines are skipped and the
 * final line is ignored unless it was fully written (terminated by a newline).
 */
export function parseJournal(text) {
  const lines = text.split('\n');
  lines.pop(); // whatever follows the last newline is partial, or the empty tail

  const ranges = [];
  for (const line of lines) {
    const trimmed = line.trim();
    if (trimmed === '') continue;
    const match = JOURNAL_LINE.exec(trimmed);
    if (!match) continue;
    ranges.push([Number(match[1]), Number(match[2])]);
  }
  return mergeRanges(ranges);
}

/** Serialize one completed journal entry. */
export function journalLine(start, end) {
  return `${start} ${end}\n`;
}

/**
 * Normalize a client-supplied relative path to `/` separators and refuse
 * anything that could escape the artifact root.
 */
export function normalizeRelative(rel) {
  if (typeof rel !== 'string' || rel === '') throw new Error('path is empty');
  if (rel.includes('\0')) throw new Error('path contains NUL');

  const posix = rel.replace(/\\/g, '/');
  if (posix.startsWith('/')) throw new Error(`absolute path: ${rel}`);
  if (/^[A-Za-z]:/.test(posix)) throw new Error(`drive path: ${rel}`);
  if (posix.split('/').includes('..')) throw new Error(`path escapes root: ${rel}`);

  return posix;
}

/* ------------------------------------------------------------------------- *
 * Environment, HTTP server and exec jobs
 * ------------------------------------------------------------------------- */

const MAX_BODY_BYTES = 32 * 1024 * 1024;
const MAX_READ_BYTES = 4 * 1024 * 1024;

/** Suffix of the resumable partial file and its append-only coverage journal. */
export const PART_SUFFIX = '.rpart';
export const JOURNAL_SUFFIX = '.rpart.journal';
export const MAX_CHUNK_BYTES = 16 * 1024 * 1024;
/** Decompressed ceiling for one content-addressed upload batch. */
const MAX_BATCH_PLAIN_BYTES = 64 * 1024 * 1024;
/** Gzip can exceed its input by a few bytes; bound the archive before reading it. */
const MAX_BATCH_ARCHIVE_BYTES = MAX_BATCH_PLAIN_BYTES + 1024 * 1024;
/** Agent-owned scratch space for content-addressed upload batches. */
export const UPLOAD_CACHE_DIR = path.join(os.tmpdir(), 'remoteos-upload');
const MAX_WAIT_MS = 25_000;
const JOB_ID = /^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/;
const TUNNEL_TYPES = new Set(['gradio', 'ngrok', 'cloudflare']);

/** Slot on the request holding the decrypted body, so route helpers reuse it. */
const PLAINTEXT = Symbol('remoteos.plaintext');

class HttpError extends Error {
  constructor(status, code, message) {
    super(message);
    this.status = status;
    this.code = code;
  }
}

class JobNotFoundError extends Error {
  constructor() {
    super('job not found');
    this.code = 'job_not_found';
  }
}

function die(message) {
  throw new HttpError(400, 'bad_request', message);
}

/** Read the agent's workflow environment, rejecting an unusable contract. */
export function readAgentEnv(env = process.env) {
  const required = (name) => {
    const value = env[name];
    if (value === undefined || value === '') throw new Error(`${name} is required`);
    return value;
  };

  const tunnelType = required('TUNNEL_TYPE');
  if (!TUNNEL_TYPES.has(tunnelType)) throw new Error(`unsupported TUNNEL_TYPE: ${tunnelType}`);

  const rawPort = env.AGENT_PORT ?? '8080';
  const port = Number(rawPort);
  if (!Number.isInteger(port) || port < 1 || port > 65535) throw new Error(`invalid AGENT_PORT: ${rawPort}`);

  const rawTimeout = env.TIMEOUT_MINUTES ?? '360';
  const timeoutMinutes = Number(rawTimeout);
  if (!Number.isFinite(timeoutMinutes) || timeoutMinutes <= 0) {
    throw new Error(`invalid TIMEOUT_MINUTES: ${rawTimeout}`);
  }

  const osType = env.OS_TYPE || 'linux';
  return {
    sessionId: required('SESSION_ID'),
    channelPsk: required('CHANNEL_PSK'),
    port,
    tunnelType,
    tunnelBin: required('TUNNEL_BIN'),
    tunnelToken: env.TUNNEL_TOKEN || undefined,
    tunnelUrl: env.TUNNEL_URL || undefined,
    repository: required('GITHUB_REPOSITORY'),
    timeoutMinutes,
    osType,
    osLabel: env.OS_LABEL || osType,
  };
}

/**
 * Build a child environment that keeps the channel pre-shared key out of every
 * spawned process. The workflow masks the value, but a child does not need it
 * and must never inherit it.
 */
export function childEnv(extra) {
  const env = extra ? { ...process.env, ...extra } : { ...process.env };
  delete env.CHANNEL_PSK;
  return env;
}

function shellSpec(command, shell) {
  if (process.platform === 'win32') {
    const name = (shell || 'cmd').toLowerCase();
    if (name === 'cmd' || name === 'cmd.exe') {
      return { file: process.env.ComSpec || 'cmd.exe', args: ['/d', '/s', '/c', command], verbatim: true };
    }
    if (name === 'powershell' || name === 'powershell.exe' || name === 'pwsh' || name === 'pwsh.exe') {
      const file = name === 'pwsh' || name === 'pwsh.exe' ? 'pwsh.exe' : 'powershell.exe';
      return { file, args: ['-NoProfile', '-Command', command], verbatim: false };
    }
    return { file: shell, args: ['-c', command], verbatim: false };
  }
  return { file: shell || 'bash', args: ['-c', command], verbatim: false };
}

function taskkill(pid) {
  if (!pid) return;
  const killer = spawnProcess('taskkill', ['/pid', String(pid), '/T', '/F'], { stdio: 'ignore', windowsHide: true });
  killer.on('error', () => {});
  killer.unref();
}

async function fileSize(file) {
  try {
    return (await fsp.stat(file)).size;
  } catch (err) {
    if (err && err.code === 'ENOENT') return 0;
    throw err;
  }
}

async function readFrom(file, start) {
  let handle;
  try {
    handle = await fsp.open(file, 'r');
  } catch (err) {
    if (err && err.code === 'ENOENT') return { data: Buffer.alloc(0), next: start };
    throw err;
  }
  try {
    const { size } = await handle.stat();
    if (start >= size) return { data: Buffer.alloc(0), next: start };
    // Return at most one bounded delta; the caller's cursor picks up the rest
    // on the next poll instead of allocating an arbitrarily large response.
    const length = Math.min(size - start, MAX_READ_BYTES);
    const buffer = Buffer.alloc(length);
    const { bytesRead } = await handle.read(buffer, 0, length, start);
    return { data: buffer.subarray(0, bytesRead), next: start + bytesRead };
  } finally {
    await handle.close();
  }
}

/**
 * Run client-supplied commands exactly once per `jobId`, streaming their
 * output to `<dir>/<id>.out|.err` so a reconnect can resume by byte offset.
 */
export class JobStore {
  #dir;
  #spawn;
  #jobs = new Map();

  constructor({ dir, spawn = spawnProcess }) {
    this.#dir = dir;
    this.#spawn = spawn;
  }

  start({ jobId, command, shell, cwd, env }) {
    const existing = this.#jobs.get(jobId);
    if (existing) return { jobId, pid: existing.pid, reused: true };

    if (typeof jobId !== 'string' || !JOB_ID.test(jobId)) die('invalid jobId');
    if (typeof command !== 'string' || command === '') die('command is required');
    if (cwd !== undefined && typeof cwd !== 'string') die('cwd must be a string');
    if (env !== undefined && (env === null || typeof env !== 'object' || Array.isArray(env))) {
      die('env must be an object');
    }

    mkdirSync(this.#dir, { recursive: true });
    const outPath = path.join(this.#dir, `${jobId}.out`);
    const errPath = path.join(this.#dir, `${jobId}.err`);
    const spec = shellSpec(command, shell);
    const startedAt = new Date().toISOString();

    const fdOut = openSync(outPath, 'w');
    let fdErr;
    let child;
    try {
      fdErr = openSync(errPath, 'w');
      child = this.#spawn(spec.file, spec.args, {
        cwd: cwd || os.homedir(),
        env: childEnv(env),
        stdio: ['ignore', fdOut, fdErr],
        detached: process.platform !== 'win32',
        windowsHide: true,
        windowsVerbatimArguments: spec.verbatim || undefined,
      });
    } finally {
      closeSync(fdOut);
      if (fdErr !== undefined) closeSync(fdErr);
    }

    const job = {
      jobId,
      pid: child.pid ?? 0,
      startedAt,
      outPath,
      errPath,
      exitCode: null,
      done: false,
      cancelled: false,
      child,
    };
    this.#jobs.set(jobId, job);

    const finish = (code) => {
      if (job.done) return;
      job.exitCode = job.cancelled ? 130 : (code ?? null);
      job.done = true;
    };
    child.once('error', () => finish(127));
    child.once('close', (code) => finish(code));

    return { jobId, pid: job.pid, reused: false };
  }

  async read(jobId, { stdout = 0, stderr = 0, waitMs = 0 } = {}) {
    const job = this.#jobs.get(jobId);
    if (!job) throw new JobNotFoundError();

    const wait = Math.min(Math.max(Number(waitMs) || 0, 0), MAX_WAIT_MS);
    const deadline = Date.now() + wait;
    for (;;) {
      if (job.done) break;
      const [outSize, errSize] = await Promise.all([fileSize(job.outPath), fileSize(job.errPath)]);
      if (outSize > stdout || errSize > stderr) break;
      const left = deadline - Date.now();
      if (left <= 0) break;
      await sleep(Math.min(50, left));
    }

    const [out, err] = await Promise.all([
      readFrom(job.outPath, stdout),
      readFrom(job.errPath, stderr),
    ]);
    return {
      stdout: out.data.toString('base64'),
      stderr: err.data.toString('base64'),
      nextStdout: out.next,
      nextStderr: err.next,
      exitCode: job.exitCode,
      done: job.done,
      startedAt: job.startedAt,
    };
  }

  signal(jobId, signal) {
    const job = this.#jobs.get(jobId);
    // A failed async spawn has no pid; `process.kill(-0, sig)` would target the
    // agent's own process group, so never signal without a real pid.
    if (!job || job.done || !job.pid) return false;

    if (process.platform === 'win32') {
      taskkill(job.pid);
      return true;
    }
    try {
      process.kill(-job.pid, signal);
      return true;
    } catch {
      return false;
    }
  }

  cancel(jobId) {
    const job = this.#jobs.get(jobId);
    if (!job || job.done || !job.pid) return false;
    job.cancelled = true;
    return this.signal(jobId, 'SIGTERM');
  }

  async close() {
    const running = [...this.#jobs.values()].filter((job) => !job.done);
    for (const job of running) this.cancel(job.jobId);

    const deadline = Date.now() + 3000;
    while (running.some((job) => !job.done) && Date.now() < deadline) await sleep(25);

    for (const job of running.filter((j) => !j.done)) {
      if (!job.pid) continue;
      if (process.platform === 'win32') taskkill(job.pid);
      else {
        try {
          process.kill(-job.pid, 'SIGKILL');
        } catch {
          // already gone
        }
      }
    }

    const killDeadline = Date.now() + 1000;
    while (running.some((job) => !job.done) && Date.now() < killDeadline) await sleep(25);
  }
}

function sendJson(res, status, body) {
  if (res.writableEnded) return;
  const payload = JSON.stringify(body);
  res.writeHead(status, {
    'content-type': 'application/json; charset=utf-8',
    'content-length': Buffer.byteLength(payload),
    'cache-control': 'no-store',
  });
  res.end(payload);
}

async function readBody(req) {
  if (req[PLAINTEXT] !== undefined) {
    if (req[PLAINTEXT].length > MAX_BODY_BYTES) throw new HttpError(413, 'payload_too_large', 'request body exceeds 32 MiB');
    return req[PLAINTEXT];
  }

  const declared = req.headers['content-length'];
  if (declared !== undefined) {
    const length = Number(declared);
    if (!Number.isInteger(length) || length < 0) die('invalid content-length');
    if (length > MAX_BODY_BYTES) throw new HttpError(413, 'payload_too_large', 'request body exceeds 32 MiB');
  }

  const chunks = [];
  let total = 0;
  for await (const chunk of req) {
    total += chunk.length;
    if (total > MAX_BODY_BYTES) throw new HttpError(413, 'payload_too_large', 'request body exceeds 32 MiB');
    chunks.push(chunk);
  }
  return Buffer.concat(chunks);
}

async function readJson(req) {
  const raw = await readBody(req);
  if (raw.length === 0) return {};
  let parsed;
  try {
    parsed = JSON.parse(raw.toString('utf8'));
  } catch {
    die('invalid JSON body');
  }
  if (parsed === null || typeof parsed !== 'object' || Array.isArray(parsed)) die('JSON body must be an object');
  return parsed;
}

function cursorParam(value) {
  if (value === null || value === '') return 0;
  const cursor = Number(value);
  if (!Number.isInteger(cursor) || cursor < 0) die('invalid byte cursor');
  return cursor;
}

/* ------------------------------------------------------------------------- *
 * Resumable file transfer
 * ------------------------------------------------------------------------- */

function checkAbsolute(value, name) {
  if (typeof value !== 'string' || value === '') die(`${name} is required`);
  if (value.includes('\0') || !path.isAbsolute(value)) die(`${name} must be an absolute path`);
  return path.normalize(value);
}

function absoluteParam(url, name) {
  return checkAbsolute(url.searchParams.get(name), name);
}

function intParam(url, name) {
  const raw = url.searchParams.get(name);
  if (raw === null || raw === '') die(`${name} is required`);
  const value = Number(raw);
  if (!Number.isInteger(value) || value < 0) die(`invalid ${name}`);
  return value;
}

/** Optional wire encoding; only `gzip` is understood, anything else is 400. */
function encodingParam(url) {
  const raw = url.searchParams.get('encoding');
  if (raw === null || raw === '') return null;
  if (raw !== 'gzip') throw new HttpError(400, 'bad_encoding', 'unsupported encoding');
  return raw;
}

/** ENOENT and ENOTDIR both mean "nothing is at this composite path". */
function isMissingError(err) {
  return Boolean(err) && (err.code === 'ENOENT' || err.code === 'ENOTDIR');
}

async function ensureDirectory(dir) {
  try {
    await fsp.mkdir(dir, { recursive: true });
  } catch (err) {
    if (err && (err.code === 'EEXIST' || err.code === 'ENOTDIR')) {
      throw new HttpError(409, 'not_a_directory', 'a path component is not a directory');
    }
    throw err;
  }
}

async function removeIfExists(file) {
  try {
    await fsp.unlink(file);
  } catch (err) {
    if (!err || err.code !== 'ENOENT') throw err;
  }
}

/** Read one chunk, refusing anything over `MAX_CHUNK_BYTES` before it lands. */
async function readChunkBody(req) {
  if (req[PLAINTEXT] !== undefined) {
    // The sealed wire length is not the upload length; enforce the 16 MiB cap
    // on what the client actually asked us to store.
    if (req[PLAINTEXT].length > MAX_CHUNK_BYTES) throw new HttpError(413, 'payload_too_large', 'chunk exceeds 16 MiB');
    return req[PLAINTEXT];
  }

  const declared = req.headers['content-length'];
  if (declared !== undefined) {
    const length = Number(declared);
    if (!Number.isInteger(length) || length < 0) die('invalid content-length');
    if (length > MAX_CHUNK_BYTES) throw new HttpError(413, 'payload_too_large', 'chunk exceeds 16 MiB');
  }

  const chunks = [];
  let total = 0;
  for await (const chunk of req) {
    total += chunk.length;
    if (total > MAX_CHUNK_BYTES) throw new HttpError(413, 'payload_too_large', 'chunk exceeds 16 MiB');
    chunks.push(chunk);
  }
  return Buffer.concat(chunks);
}

/** Inflate a gzip PUT body, mapping over-cap and bad input to HTTP errors. */
function decodeRangeBody(body, encoding) {
  if (encoding !== 'gzip') return body;
  try {
    return gunzipSync(body, { maxOutputLength: MAX_CHUNK_BYTES });
  } catch (err) {
    if (err && err.code === 'ERR_BUFFER_TOO_LARGE') {
      throw new HttpError(413, 'payload_too_large', 'chunk exceeds 16 MiB');
    }
    throw new HttpError(400, 'bad_encoding', 'invalid gzip body');
  }
}

/** Split a batch entry path into safe components, rejecting escapes and NULs. */
function batchRelative(rel) {
  if (typeof rel !== 'string' || rel === '') throw new HttpError(400, 'bad_path', 'empty path');
  if (rel.includes('\0')) throw new HttpError(400, 'bad_path', 'path contains NUL');
  if (rel.includes('\\')) throw new HttpError(400, 'bad_path', 'path contains a backslash');
  if (rel.startsWith('/')) throw new HttpError(400, 'bad_path', 'absolute path');
  const parts = rel.split('/');
  if (parts.some((part) => part === '' || part === '.' || part === '..')) {
    throw new HttpError(400, 'bad_path', 'path escapes root');
  }
  return parts;
}

/** Inflate a batch archive, mapping over-cap and bad input to HTTP errors. */
function decodeBatch(body, encoding) {
  if (encoding !== 'gzip') return body;
  try {
    return gunzipSync(body, { maxOutputLength: MAX_BATCH_PLAIN_BYTES });
  } catch (err) {
    if (err && err.code === 'ERR_BUFFER_TOO_LARGE') {
      throw new HttpError(413, 'payload_too_large', 'batch exceeds 64 MiB');
    }
    throw new HttpError(400, 'bad_batch', 'invalid gzip batch');
  }
}

/** Coverage comes from the journal only, and only while `.rpart` exists. */
async function readCoverage(target) {
  try {
    await fsp.access(target + PART_SUFFIX);
  } catch {
    return [];
  }

  let text = '';
  try {
    text = await fsp.readFile(target + JOURNAL_SUFFIX, 'utf8');
  } catch (err) {
    if (!isMissingError(err)) throw err;
  }
  return parseJournal(text);
}

async function collectTree(root, dir, out) {
  const entries = await fsp.readdir(dir, { withFileTypes: true });
  for (const entry of entries) {
    if (entry.isSymbolicLink()) continue;
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      await collectTree(root, full, out);
      continue;
    }
    if (!entry.isFile()) continue;
    const { size } = await fsp.stat(full);
    out.push({ relative: normalizeRelative(path.relative(root, full)), size });
  }
  return out;
}

async function readFileRange(file, start, end) {
  const length = end - start + 1;
  const handle = await fsp.open(file, 'r');
  try {
    const buffer = Buffer.alloc(length);
    let filled = 0;
    while (filled < length) {
      const { bytesRead } = await handle.read(buffer, filled, length - filled, start + filled);
      if (bytesRead <= 0) break;
      filled += bytesRead;
    }
    return buffer.subarray(0, filled);
  } finally {
    await handle.close();
  }
}

/**
 * Read the requested bytes into a Buffer instead of streaming them: the whole
 * response is sealed at once, so it must be materialized before it is written.
 */
async function serveFile(req, url) {
  const file = absoluteParam(url, 'path');
  let stats;
  try {
    stats = await fsp.stat(file);
  } catch (err) {
    if (isMissingError(err)) throw new HttpError(404, 'not_found', 'file not found');
    throw err;
  }
  if (!stats.isFile()) die('path is not a file');

  let range;
  try {
    range = parseByteRange(req.headers.range, stats.size);
  } catch {
    throw new HttpError(416, 'range_not_satisfiable', 'requested range is not satisfiable');
  }

  // A whole-file response must fit the body cap; larger files are fetched in
  // bounded ranges by the client.
  if (!range && stats.size > MAX_BODY_BYTES) {
    throw new HttpError(413, 'payload_too_large', 'range required for large files');
  }

  const headers = { 'accept-ranges': 'bytes', 'content-type': 'application/octet-stream' };
  let status;
  let body;
  if (range) {
    headers['content-range'] = `bytes ${range.start}-${range.end}/${stats.size}`;
    status = 206;
    body = await readFileRange(file, range.start, range.end);
  } else {
    status = 200;
    body = await fsp.readFile(file);
  }
  // Compress after slicing so `content-range` keeps describing plaintext and
  // the response advertises no `content-encoding`.
  if (encodingParam(url) === 'gzip') body = gzipSync(body);
  return { status, headers, body };
}

const MEMO_LIMIT = 128;
const MEMO_BODY_LIMIT = 1024 * 1024;
const HANDSHAKE_WINDOW_MS = 60_000;

/** A route result: status, headers and the plaintext body to seal. */
function json(status, body) {
  return {
    status,
    headers: { 'content-type': 'application/json; charset=utf-8' },
    body: Buffer.from(JSON.stringify(body)),
  };
}

function empty(status) {
  return { status, headers: {}, body: Buffer.alloc(0) };
}

function errorResult(err) {
  if (err instanceof HttpError) {
    return json(err.status, { error: { code: err.code, message: err.message } });
  }
  return json(500, { error: { code: 'internal_error', message: 'internal error' } });
}

function writeRaw(res, status, headers, body) {
  if (res.writableEnded) return;
  res.writeHead(status, headers);
  res.end(body);
}

/**
 * Mint, track and expire sealed channels. A session is born at `/v1/hello`,
 * refreshed by traffic, optionally pinned by a terminal, and swept when idle.
 */
function createChannelRegistry({ psk, ttlMs = 600_000, maxHandshakes = 60, now = Date.now }) {
  if (!Buffer.isBuffer(psk) || psk.length !== 32) throw new Error('psk must be 32 bytes');

  const sessions = new Map();
  let handshakes = [];

  const pruneHandshakes = (current) => {
    handshakes = handshakes.filter((at) => current - at < HANDSHAKE_WINDOW_MS);
  };

  const handshake = (msg) => {
    const current = now();
    pruneHandshakes(current);
    if (handshakes.length >= maxHandshakes) {
      throw new HttpError(429, 'too_many_handshakes', 'too many handshakes');
    }
    // Count the attempt before doing any DH work: a bad PSK fails inside recv,
    // and that unauthenticated path is exactly what the limiter must throttle.
    handshakes.push(current);
    const responder = newHandshake(psk, false);
    responder.recv(msg);
    // send() completes the handshake; channelFromHandshake rejects incomplete state.
    const reply = responder.send();
    const sid = randomBytes(12).toString('hex');
    const channel = channelFromHandshake(responder, sid);
    sessions.set(sid, { channel, lastUsed: current, pinned: 0, memo: new Map() });
    return { sid, msg: reply };
  };

  const get = (sid) => {
    const entry = sessions.get(sid);
    if (!entry) return undefined;
    if (entry.pinned === 0 && now() - entry.lastUsed > ttlMs) {
      sessions.delete(sid);
      return undefined;
    }
    return entry;
  };

  const touch = (sid) => {
    const entry = sessions.get(sid);
    if (entry) entry.lastUsed = now();
  };

  const pin = (sid) => {
    const entry = sessions.get(sid);
    if (!entry) return () => {};
    entry.pinned += 1;
    let released = false;
    return () => {
      if (released) return;
      released = true;
      entry.pinned = Math.max(0, entry.pinned - 1);
    };
  };

  const sweep = () => {
    const current = now();
    pruneHandshakes(current);
    for (const [sid, entry] of sessions) {
      if (entry.pinned === 0 && current - entry.lastUsed > ttlMs) sessions.delete(sid);
    }
  };

  const memoGet = (sid, key) => {
    const entry = sessions.get(sid);
    return entry ? entry.memo.get(key) : undefined;
  };

  const memoSet = (sid, key, value) => {
    const entry = sessions.get(sid);
    if (!entry) return;
    // A long-poll burst can carry a multi-megabyte body; caching it would pin
    // memory for no benefit.
    if (value.body.length > MEMO_BODY_LIMIT) return;
    if (!entry.memo.has(key) && entry.memo.size >= MEMO_LIMIT) {
      entry.memo.delete(entry.memo.keys().next().value);
    }
    entry.memo.set(key, value);
  };

  const timer = setInterval(sweep, 60_000);
  timer.unref?.();
  const stop = () => clearInterval(timer);

  return { handshake, get, touch, pin, sweep, memoGet, memoSet, stop };
}

/**
 * Build the loopback HTTP API. The returned server is not listening yet; the
 * caller owns `listen`. Every route except `GET /v1/health`, `POST /v1/hello`
 * and a plain `HEAD` requires a sealed channel frame.
 */
export function createAgentServer(options) {
  const {
    channelPsk,
    sessionId,
    rootDir = process.cwd(),
    jobsDir = path.join(rootDir, 'jobs'),
    onShutdown = () => {},
  } = options;

  if (!Buffer.isBuffer(channelPsk) || channelPsk.length !== 32) {
    throw new Error('channelPsk is required');
  }

  const jobs = new JobStore({ dir: jobsDir });
  const channels = createChannelRegistry({ psk: channelPsk });

  const handleHello = async (req, res) => {
    try {
      const body = await readJson(req);
      if (typeof body.msg !== 'string' || body.msg === '') die('msg is required');
      const { sid, msg } = channels.handshake(Buffer.from(body.msg, 'base64'));
      return sendJson(res, 200, { sid, msg: msg.toString('base64') });
    } catch (err) {
      // Only the rate limit is worth telling the caller apart from a bad key.
      if (err instanceof HttpError && err.status === 429) {
        return sendJson(res, 429, { error: { code: err.code, message: err.message } });
      }
      return sendJson(res, 401, { error: { code: 'handshake_failed', message: 'handshake failed' } });
    }
  };

  const sendSealed = (res, entry, route, n, result, memoKey) => {
    if (res.writableEnded) return;
    const sealed = entry.channel.sealResponse({ ...route, rn: n, body: result.body });
    const headers = { ...result.headers };
    headers['content-type'] = 'application/octet-stream';
    headers['content-length'] = sealed.sealed.length;
    headers['cache-control'] = 'no-store';
    headers['x-remoteos-seq'] = String(sealed.n);
    headers['x-remoteos-req'] = String(n);
    // Bulk range reads are re-read, and a replay repeats the same counter and
    // ciphertext so the client can authenticate it without running the work twice.
    if (memoKey !== null && !(route.method === 'GET' && route.path === '/v1/files')) {
      channels.memoSet(entry.channel.sid, memoKey, { status: result.status, headers, body: sealed.sealed });
    }
    res.writeHead(result.status, headers);
    res.end(sealed.sealed);
    result.after?.();
  };

  const dispatch = async (req, url, method, pathname) => {
    const parts = pathname.split('/').filter(Boolean);

    if (method === 'POST' && pathname === '/v1/exec') {
      const body = await readJson(req);
      const result = jobs.start({
        jobId: body.jobId,
        command: body.command,
        shell: body.shell,
        cwd: body.cwd,
        env: body.env,
      });
      return json(200, result);
    }

    if (method === 'GET' && pathname === '/v1/stat') {
      const target = absoluteParam(url, 'path');
      let stats;
      try {
        stats = await fsp.stat(target);
      } catch (err) {
        if (isMissingError(err)) return json(200, { type: 'missing' });
        throw err;
      }
      if (stats.isDirectory()) return json(200, { type: 'dir' });
      return json(200, { type: 'file', size: stats.size });
    }

    if (method === 'GET' && pathname === '/v1/tree') {
      const root = absoluteParam(url, 'path');
      let stats;
      try {
        stats = await fsp.stat(root);
      } catch (err) {
        if (isMissingError(err)) throw new HttpError(404, 'not_found', 'tree root not found');
        throw err;
      }
      if (!stats.isDirectory()) die('path is not a directory');
      const entries = await collectTree(root, root, []);
      entries.sort((a, b) => (a.relative < b.relative ? -1 : a.relative > b.relative ? 1 : 0));
      return json(200, entries);
    }

    if (method === 'POST' && pathname === '/v1/mkdir') {
      const body = await readJson(req);
      const target = checkAbsolute(body.path, 'path');
      await ensureDirectory(path.dirname(target));
      try {
        await fsp.mkdir(target);
      } catch (err) {
        if (err && err.code === 'EEXIST') {
          if ((await fsp.stat(target)).isDirectory()) return empty(200);
          throw new HttpError(409, 'not_a_directory', 'path is a file');
        }
        throw err;
      }
      return empty(200);
    }

    if (method === 'GET' && pathname === '/v1/caps') {
      await ensureDirectory(UPLOAD_CACHE_DIR);
      return json(200, { gzip: true, batch: true, uploadCache: UPLOAD_CACHE_DIR });
    }

    if (method === 'GET') {
      if (pathname === '/v1/files') return serveFile(req, url);

      if (pathname === '/v1/files/status') {
        const target = absoluteParam(url, 'path');
        const size = intParam(url, 'size');
        const covered = await readCoverage(target);
        const received = mergeRanges(covered)
          .map(([start, end]) => [Math.max(0, start), Math.min(size, end)])
          .filter(([start, end]) => end > start);
        return json(200, { received, missing: missingRanges(covered, size) });
      }
    }

    if (method === 'PUT' && pathname === '/v1/files') {
      const target = absoluteParam(url, 'path');
      const offset = intParam(url, 'offset');
      const size = intParam(url, 'size');
      const encoding = encodingParam(url);
      const body = decodeRangeBody(await readChunkBody(req), encoding);
      if (body.length !== size) {
        throw new HttpError(400, 'size_mismatch', `body is ${body.length} bytes, expected ${size}`);
      }

      await ensureDirectory(path.dirname(target));
      const part = target + PART_SUFFIX;
      // Create without truncating, then write at an explicit offset: opening
      // with `a+` would make the kernel ignore that offset on POSIX.
      await (await fsp.open(part, 'a')).close();
      const handle = await fsp.open(part, 'r+');
      try {
        // A single write may be short (ENOSPC, EINTR); only journal the bytes
        // that actually reached the file, and fail the PUT if none progress.
        let written = 0;
        while (written < body.length) {
          const { bytesWritten } = await handle.write(body, written, body.length - written, offset + written);
          if (bytesWritten <= 0) throw new HttpError(500, 'write_failed', 'short write to partial file');
          written += bytesWritten;
        }
        await handle.sync();
      } finally {
        await handle.close();
      }
      await fsp.appendFile(target + JOURNAL_SUFFIX, journalLine(offset, offset + body.length));
      return empty(200);
    }

    if (method === 'POST' && pathname === '/v1/files/batch') {
      const reqBody = await readJson(req);
      const archive = checkAbsolute(reqBody.archive, 'archive');
      const root = checkAbsolute(reqBody.root, 'root');
      const encoding = reqBody.encoding === 'raw' ? 'raw' : reqBody.encoding === 'gzip' ? 'gzip' : null;
      if (encoding === null) throw new HttpError(400, 'bad_encoding', 'encoding must be gzip or raw');

      const marker = archive.endsWith('.bin') ? `${archive.slice(0, -4)}.done.json` : `${archive}.done.json`;
      // A marker records the destination it completed. A retry can then skip the
      // unpack, but the same content delivered to another root (or to a root
      // whose files were removed) must still be unpacked. A missing or torn
      // marker is a miss, never a reason to report success.
      const readMarker = async () => {
        let text;
        try {
          text = await fsp.readFile(marker, 'utf8');
        } catch (err) {
          if (isMissingError(err)) return null;
          throw err;
        }
        let parsed;
        try {
          parsed = JSON.parse(text);
        } catch {
          return null;
        }
        if (!parsed || parsed.v !== 2 || typeof parsed.root !== 'string'
          || !Array.isArray(parsed.entries) || !Number.isInteger(parsed.bytes) || parsed.bytes < 0) {
          return null;
        }
        const markerEntries = [];
        let total = 0;
        for (const entry of parsed.entries) {
          if (!Array.isArray(entry) || entry.length !== 2) return null;
          let parts;
          try {
            parts = batchRelative(entry[0]);
          } catch {
            return null;
          }
          const size = entry[1];
          if (!Number.isInteger(size) || size < 0) return null;
          total += size;
          markerEntries.push({ parts, size });
        }
        if (total !== parsed.bytes) return null;
        return { root: path.normalize(parsed.root), entries: markerEntries, bytes: parsed.bytes };
      };

      // Answer from the marker only while the destination still holds exactly
      // the recorded files; otherwise the caller has to unpack the archive.
      const markerAnswer = async (done) => {
        if (done === null || done.root !== root) return null;
        for (const entry of done.entries) {
          let stats;
          try {
            stats = await fsp.stat(path.join(root, ...entry.parts));
          } catch (err) {
            if (isMissingError(err)) return null;
            throw err;
          }
          if (!stats.isFile() || stats.size !== entry.size) return null;
        }
        return { files: done.entries.length, bytes: done.bytes };
      };

      const done = await readMarker();
      const answered = await markerAnswer(done);
      if (answered !== null) {
        await removeIfExists(archive);
        return json(200, answered);
      }

      let archiveBytes;
      try {
        const stats = await fsp.stat(archive);
        if (!stats.isFile()) throw new HttpError(404, 'not_found', 'batch archive not found');
        if (stats.size > MAX_BATCH_ARCHIVE_BYTES) {
          throw new HttpError(413, 'payload_too_large', 'batch archive exceeds 65 MiB');
        }
        archiveBytes = await fsp.readFile(archive);
      } catch (err) {
        if (!isMissingError(err)) throw err;
        const raced = await markerAnswer(await readMarker());
        if (raced !== null) return json(200, raced);
        if (done !== null) {
          throw new HttpError(409, 'batch_stale', 'batch archive is gone and the destination no longer matches');
        }
        throw new HttpError(404, 'not_found', 'batch archive not found');
      }

      const plain = decodeBatch(archiveBytes, encoding);
      if (plain.length < 4) throw new HttpError(400, 'bad_batch', 'missing manifest length');
      const manifestLength = plain.readUInt32BE(0);
      if (manifestLength > plain.length - 4) throw new HttpError(400, 'bad_batch', 'manifest length exceeds body');
      let manifest;
      try {
        manifest = JSON.parse(plain.subarray(4, 4 + manifestLength).toString('utf8'));
      } catch {
        throw new HttpError(400, 'bad_batch', 'invalid manifest JSON');
      }
      if (!manifest || manifest.v !== 1 || !Array.isArray(manifest.files)) {
        throw new HttpError(400, 'bad_batch', 'invalid manifest');
      }

      // Validate every entry before touching the tree: a bad name must leave the
      // destination exactly as it was.
      const seen = new Set();
      const entries = [];
      let total = 0;
      for (const file of manifest.files) {
        const parts = batchRelative(file?.path);
        if (seen.has(file.path)) throw new HttpError(400, 'bad_path', 'duplicate path');
        seen.add(file.path);
        if (!Number.isInteger(file.size) || file.size < 0) {
          throw new HttpError(400, 'bad_batch', 'invalid file size');
        }
        total += file.size;
        entries.push({ parts, path: file.path, size: file.size });
      }
      if (4 + manifestLength + total !== plain.length) {
        throw new HttpError(400, 'bad_batch', 'container length does not match the manifest');
      }

      let offset = 4 + manifestLength;
      let files = 0;
      let bytes = 0;
      try {
        for (const entry of entries) {
          const target = path.join(root, ...entry.parts);
          await ensureDirectory(path.dirname(target));
          await fsp.writeFile(target, plain.subarray(offset, offset + entry.size));
          offset += entry.size;
          files += 1;
          bytes += entry.size;
        }
      } catch {
        throw new HttpError(500, 'write_failed', 'could not write batch entry');
      }

      await fsp.writeFile(marker, JSON.stringify({
        v: 2,
        root,
        entries: entries.map((entry) => [entry.path, entry.size]),
        bytes,
      }));
      await removeIfExists(archive);
      return json(200, { files, bytes });
    }

    if (method === 'POST' && pathname === '/v1/files/complete') {
      const body = await readJson(req);
      const target = checkAbsolute(body.path, 'path');
      const { size } = body;
      if (!Number.isInteger(size) || size < 0) die('invalid size');
      if (body.mode !== undefined && (!Number.isInteger(body.mode) || body.mode < 0)) die('invalid mode');

      const part = target + PART_SUFFIX;
      const journal = target + JOURNAL_SUFFIX;

      let partStats = null;
      try {
        partStats = await fsp.stat(part);
      } catch (err) {
        if (!isMissingError(err)) throw err;
      }
      let destStats = null;
      try {
        destStats = await fsp.stat(target);
      } catch (err) {
        if (!isMissingError(err)) throw err;
      }

      // A retried complete after the rename already landed is a no-op, as long
      // as the destination really is the size the client declared.
      if (!partStats && destStats && destStats.isFile() && destStats.size === size) {
        // Drop a journal left behind by a crash between rename and unlink.
        await removeIfExists(journal);
        return empty(200);
      }

      if (size === 0) {
        await ensureDirectory(path.dirname(target));
        await fsp.writeFile(target, Buffer.alloc(0));
        await removeIfExists(part);
        await removeIfExists(journal);
        return empty(200);
      }

      if (!partStats) {
        return json(409, { error: { code: 'incomplete', missing: missingRanges([], size) } });
      }

      let text = '';
      try {
        text = await fsp.readFile(journal, 'utf8');
      } catch (err) {
        if (!isMissingError(err)) throw err;
      }
      const missing = missingRanges(parseJournal(text), size);
      if (missing.length > 0) {
        // Leave `.rpart` and the journal alone so the upload can resume.
        return json(409, { error: { code: 'incomplete', missing } });
      }
      if (partStats.size !== size) {
        // Journal coverage without matching bytes means the partial is stale;
        // never rename it over the destination.
        return json(409, {
          error: { code: 'size_mismatch', message: `.rpart is ${partStats.size} bytes, expected ${size}` },
        });
      }

      await ensureDirectory(path.dirname(target));
      const handle = await fsp.open(part, 'r+');
      try {
        await handle.sync();
      } finally {
        await handle.close();
      }
      if (body.mode !== undefined) await fsp.chmod(part, body.mode);
      await fsp.rename(part, target);
      await removeIfExists(journal);
      return empty(200);
    }

    if (method === 'DELETE' && pathname === '/v1/files') {
      const target = absoluteParam(url, 'path');
      req.resume();
      let stats = null;
      try {
        stats = await fsp.stat(target);
      } catch (err) {
        if (!isMissingError(err)) throw err;
      }
      if (stats) {
        if (!stats.isFile()) die('path is not a file');
        await fsp.unlink(target);
      }
      // An explicit delete discards the whole upload session, not just the
      // destination, so a later upload cannot inherit stale coverage.
      await removeIfExists(target + PART_SUFFIX);
      await removeIfExists(target + JOURNAL_SUFFIX);
      return empty(200);
    }

    if (method === 'POST' && pathname === '/v1/copy') {
      const body = await readJson(req);
      const src = checkAbsolute(body.src, 'src');
      const dest = checkAbsolute(body.dest, 'dest');
      try {
        await fsp.stat(src);
      } catch (err) {
        if (isMissingError(err)) throw new HttpError(404, 'not_found', 'source not found');
        throw err;
      }
      await ensureDirectory(path.dirname(dest));
      await fsp.cp(src, dest, { recursive: true, force: true });
      return empty(200);
    }

    if (parts[0] === 'v1' && parts[1] === 'jobs' && parts[2] !== undefined) {
      let jobId;
      try {
        jobId = decodeURIComponent(parts[2]);
      } catch {
        die('invalid job id');
      }

      if (method === 'GET' && parts.length === 3) {
        const waitParam = url.searchParams.get('wait');
        let waitMs = 0;
        if (waitParam !== null && waitParam !== '') {
          const seconds = Number(waitParam);
          if (!Number.isFinite(seconds) || seconds < 0) die('invalid wait');
          waitMs = seconds * 1000;
        }
        try {
          const job = await jobs.read(jobId, {
            stdout: cursorParam(url.searchParams.get('stdout')),
            stderr: cursorParam(url.searchParams.get('stderr')),
            waitMs,
          });
          return json(200, job);
        } catch (err) {
          if (err && err.code === 'job_not_found') {
            return json(404, { error: { code: 'job_not_found', message: 'job not found' } });
          }
          throw err;
        }
      }

      if (method === 'POST' && parts.length === 4 && parts[3] === 'signal') {
        const body = await readJson(req);
        if (typeof body.signal !== 'string' || body.signal === '') die('signal is required');
        if (!jobs.signal(jobId, body.signal.toUpperCase())) {
          return json(404, { error: { code: 'job_not_found', message: 'job not found' } });
        }
        return json(200, { ok: true });
      }

      if (method === 'POST' && parts.length === 4 && parts[3] === 'cancel') {
        await readBody(req);
        if (!jobs.cancel(jobId)) {
          return json(404, { error: { code: 'job_not_found', message: 'job not found' } });
        }
        return json(200, { ok: true });
      }
    }

    if (method === 'POST' && pathname === '/v1/shutdown') {
      await readBody(req);
      return {
        ...json(200, { ok: true }),
        after: () => setImmediate(() => {
          Promise.resolve()
            .then(onShutdown)
            .catch(() => {});
        }),
      };
    }

    throw new HttpError(404, 'not_found', 'not found');
  };

  const handle = async (req, res) => {
    const url = new URL(req.url || '/', 'http://localhost');
    const method = req.method || 'GET';
    const pathname = url.pathname;

    if (method === 'GET' && pathname === '/v1/health') {
      // Public by design: only the session id (already in the endpoint
      // document) is exposed; everything else stays behind the channel.
      return sendJson(res, 200, { ok: true, session: sessionId });
    }

    // HEAD cannot carry a sealed body (Node strips it), so it is answered plain
    // and never used by the client.
    if (method === 'HEAD') {
      req.resume();
      return sendJson(res, 405, { error: { code: 'head_not_supported', message: 'HEAD is not supported' } });
    }

    if (method === 'POST' && pathname === '/v1/hello') return handleHello(req, res);

    const sid = req.headers['x-remoteos-channel'];
    const entry = typeof sid === 'string' ? channels.get(sid) : undefined;
    if (!entry) {
      req.resume();
      return sendJson(res, 401, { error: { code: 'channel_unknown' } });
    }

    const n = Number(req.headers['x-remoteos-seq']);
    if (!Number.isSafeInteger(n) || n < 1) {
      req.resume();
      return sendJson(res, 400, { error: { code: 'bad_seq' } });
    }

    const route = { method, path: pathname, query: url.searchParams, range: req.headers.range ?? null };
    const memoKey = JSON.stringify([sid, n, method, pathname, canonicalQuery(url.searchParams), route.range]);

    // Decrypt first, memo second. Decrypting first means a relay cannot reuse a
    // counter with different ciphertext and still get the cached answer: the
    // replay check rejects it before the memo is consulted. An identical retry
    // decrypts again and then hits the memo, so the operation still runs once.
    const tag = req.headers['x-remoteos-auth'];
    if (typeof tag === 'string'
        && ((req.headers['content-length'] && req.headers['content-length'] !== '0')
          || req.headers['transfer-encoding'])) {
      req.resume();
      return sendJson(res, 400, { error: { code: 'bad_request' } });
    }
    let sealedRequest;
    try {
      if (typeof tag === 'string') {
        req.resume();
        sealedRequest = Buffer.from(tag, 'base64url');
      } else {
        sealedRequest = await readBody(req);
      }
    } catch (err) {
      return sendSealed(res, entry, route, n, errorResult(err), null);
    }

    let plaintext;
    try {
      plaintext = entry.channel.openRequest({ ...route, n, sealed: sealedRequest });
    } catch {
      return sendJson(res, 401, { error: { code: 'channel_rejected' } });
    }
    channels.touch(sid);

    const memo = channels.memoGet(sid, memoKey);
    if (memo) return writeRaw(res, memo.status, memo.headers, memo.body);

    req[PLAINTEXT] = plaintext;

    let result;
    try {
      result = await dispatch(req, url, method, pathname);
    } catch (err) {
      result = errorResult(err);
    }
    return sendSealed(res, entry, route, n, result, memoKey);
  };

  const server = createServer((req, res) => {
    handle(req, res).catch((err) => {
      const status = err instanceof HttpError ? err.status : 500;
      const code = err instanceof HttpError ? err.code : 'internal_error';
      const message = err instanceof HttpError ? err.message : 'internal error';
      if (res.headersSent) {
        res.destroy();
        return;
      }
      sendJson(res, status, { error: { code, message } });
      // The request body was rejected unread; drain it without buffering so the
      // response is not lost to a TCP reset.
      if (status === 413) req.resume();
    });
  });

  server.keepAliveTimeout = 65_000;
  server.headersTimeout = 70_000;
  server.requestTimeout = 300_000;

  const close = async () => {
    channels.stop();
    await new Promise((resolve) => {
      server.close(() => resolve());
      if (typeof server.closeAllConnections === 'function') server.closeAllConnections();
    });
    await jobs.close();
  };

  return { server, jobs, channels, close };
}


/* ------------------------------------------------------------------------- *
 * Tunnel supervision and endpoint publishing
 * ------------------------------------------------------------------------- */

const GRADIO_TUNNEL_ENDPOINT = 'https://api.gradio.app/v3/tunnel-request';
// frpc is started with --sd random, so the server assigns the subdomain and
// only the log knows it. Give the log a generous window, then fail instead of
// publishing a guessed URL that cannot work.
const GRADIO_LOG_GRACE_MS = 30_000;
const NGROK_TUNNEL_API = 'http://127.0.0.1:4040/api/tunnels';
const NGROK_POLL_MS = 500;
const NGROK_TIMEOUT_MS = 60_000;
const PUBLISH_ATTEMPTS = 5;
const DEFAULT_RESTART_LIMIT = 5;
// Keep only enough log tail to match a URL split across writes.
const MAX_LOG_CHARS = 64 * 1024;

const TUNNEL_URL_PATTERNS = {
  gradio: /https:\/\/[a-z0-9]+\.gradio\.live/,
  cloudflare: /https:\/\/[a-z0-9-]+\.trycloudflare\.com/,
};

/** Pull the public URL out of the stream where `provider` actually prints it. */
export function parseTunnelLog(provider, text) {
  const pattern = TUNNEL_URL_PATTERNS[provider];
  if (!pattern || typeof text !== 'string') return null;
  const match = pattern.exec(text);
  return match ? match[0] : null;
}

/** First ngrok tunnel with an HTTPS public URL, or null when there is none. */
export function pickNgrokUrl(json) {
  if (!json || typeof json !== 'object' || !Array.isArray(json.tunnels)) return null;
  for (const tunnel of json.tunnels) {
    if (tunnel && typeof tunnel.public_url === 'string' && tunnel.public_url.startsWith('https://')) {
      return tunnel.public_url;
    }
  }
  return null;
}

/**
 * The document the control plane polls to find the session's tunnel. It never
 * carries a credential: the URL is public, and the session's channel key is
 * what authenticates and seals every request over it.
 */
export function buildEndpointDocument({ sessionId, provider, generation, url, osLabel, startedAt = new Date() }) {
  return {
    v: 2,
    channel: 'noise-psk-v1',
    session: sessionId,
    provider,
    generation,
    url,
    os: osLabel,
    startedAt: startedAt.toISOString(),
  };
}

/**
 * Publish `_endpoint/<session>.json` through the GitHub Contents API. The
 * token only ever lives in the Authorization header; the body holds the JSON
 * document and, when replacing an existing file, its current blob sha.
 */
export function createGitHubPublisher({ token, repository, sessionId, fetchImpl = fetch, branch = 'main' }) {
  const endpointUrl = `https://api.github.com/repos/${repository}/contents/_endpoint/${sessionId}.json`;
  const baseHeaders = {
    authorization: `Bearer ${token}`,
    accept: 'application/vnd.github+json',
    'content-type': 'application/json',
    'user-agent': 'remoteos-agent',
    'x-github-api-version': '2022-11-28',
  };
  const request = (url, init = {}) => fetchImpl(url, {
    ...init,
    headers: { ...baseHeaders, ...(init.headers || {}) },
  });

  const readSha = async () => {
    const res = await request(`${endpointUrl}?ref=${encodeURIComponent(branch)}`, { method: 'GET' });
    if (res.status === 404) return null;
    if (!res.ok) throw new Error(`GitHub endpoint read failed (${res.status})`);
    const body = await res.json();
    return body && typeof body.sha === 'string' ? body.sha : null;
  };

  const publish = async (doc) => {
    const content = Buffer.from(JSON.stringify(doc), 'utf8').toString('base64');
    let sha = await readSha();

    for (let attempt = 0; attempt < PUBLISH_ATTEMPTS; attempt += 1) {
      const payload = { message: `Update endpoint ${sessionId}`, content, branch };
      if (sha) payload.sha = sha;

      const res = await request(endpointUrl, { method: 'PUT', body: JSON.stringify(payload) });
      if (res.ok) return;

      if (res.status === 409) {
        // Another session committed to the same branch; re-read and retry.
        sha = await readSha();
        continue;
      }
      if (res.status >= 500) continue;

      throw new Error(`GitHub endpoint write failed (${res.status})`);
    }

    throw new Error(`GitHub endpoint write failed after ${PUBLISH_ATTEMPTS} attempts`);
  };

  const remove = async () => {
    const sha = await readSha();
    if (!sha) return;
    const res = await request(endpointUrl, {
      method: 'DELETE',
      body: JSON.stringify({ message: `Remove endpoint ${sessionId}`, sha, branch }),
    });
    if (res.ok || res.status === 404) return;
    throw new Error(`GitHub endpoint delete failed (${res.status})`);
  };

  return { publish, remove };
}

/**
 * Keep a tunnel client alive and publish every URL it reports. A child that
 * exits is respawned; the endpoint generation only advances when a replacement
 * actually produces a URL, so a restart that cannot connect does not make the
 * published document look newer than the tunnel behind it.
 */
export class TunnelSupervisor {
  #provider;
  #port;
  #bin;
  #token;
  #fixedUrl;
  #workDir;
  #spawn;
  #fetchImpl;
  #sleep;
  #publish;
  #unpublish;
  #restartLimit;
  #onUrl;

  #startPromise = null;
  #resolveReady = null;
  #rejectReady = null;
  #stopped = false;
  #generation = 0;
  #url = undefined;
  #child = null;
  #childExit = null;
  #failedAttempts = 0;

  constructor(options) {
    const {
      provider,
      port,
      bin,
      token,
      fixedUrl,
      workDir,
      spawn = spawnProcess,
      fetchImpl = fetch,
      sleep: sleepImpl = sleep,
      publish,
      unpublish,
      restartLimit = DEFAULT_RESTART_LIMIT,
      onUrl,
    } = options;

    this.#provider = provider;
    this.#port = port;
    this.#bin = bin;
    // The Gradio tunnel token is also the public subdomain, so it must exist
    // before the child starts and stay stable across restarts. 32 lowercase
    // hex chars are a valid DNS label and match the parser's `[a-z0-9]+`.
    this.#token = provider === 'gradio' ? (token || randomBytes(16).toString('hex')) : token;
    this.#fixedUrl = fixedUrl;
    this.#workDir = workDir;
    this.#spawn = spawn;
    this.#fetchImpl = fetchImpl;
    this.#sleep = sleepImpl;
    this.#publish = publish;
    this.#unpublish = unpublish;
    this.#restartLimit = restartLimit;
    this.#onUrl = onUrl;
  }

  get url() {
    return this.#url;
  }

  get generation() {
    return this.#generation;
  }

  start() {
    if (this.#startPromise) return this.#startPromise;
    this.#startPromise = new Promise((resolve, reject) => {
      this.#resolveReady = resolve;
      this.#rejectReady = reject;
      this.#supervise().catch((err) => {
        this.#stopped = true;
        this.#rejectReady?.(err);
      });
    });
    return this.#startPromise;
  }

  stop() {
    if (this.#stopped) return;
    this.#stopped = true;
    this.#killChild();
    // A caller still waiting for the first URL must not hang forever.
    this.#rejectReady?.(new Error('tunnel stopped'));
  }

  async #supervise() {
    // The child is spawned with cwd = workDir, which does not exist on a fresh
    // runner. Only the gradio path used to create it, so cloudflared and ngrok
    // died with ENOENT before printing a URL.
    mkdirSync(this.#workDir, { recursive: true });
    while (!this.#stopped) {
      let url;
      try {
        url = await this.#attempt();
      } catch (err) {
        if (this.#stopped) return;
        this.#failedAttempts += 1;
        if (this.#failedAttempts >= this.#restartLimit) {
          await this.#fail(new Error(`tunnel failed after ${this.#restartLimit} restarts`));
          return;
        }
        continue;
      }

      // stop() may have run while the child was starting; never publish a
      // tunnel the caller already tore down.
      if (this.#stopped) {
        this.#killChild();
        return;
      }

      this.#failedAttempts = 0;
      this.#generation += 1;
      this.#url = url;

      try {
        this.#onUrl?.(url, this.#generation);
        await this.#publish(url, this.#generation);
      } catch (err) {
        await this.#fail(err);
        return;
      }

      this.#resolveReady?.(url);

      // The child already reported a URL, so wait for it to die before
      // bringing up the next generation.
      await this.#childExit;
    }
  }

  async #attempt() {
    this.#child = null;
    // `#launch` attaches the error/exit listeners in the same tick as the
    // spawn, so a spawn failure is handled even if `stop()` runs before this
    // await resumes.
    const { child, exit } = await this.#spawnChild();
    this.#child = child;
    this.#childExit = exit;

    // stop() can only tear down a child it can see; this one was assigned
    // after that check, so reap it here instead of publishing it.
    if (this.#stopped) {
      this.#killChild();
      throw new Error('tunnel stopped');
    }

    // ngrok logs every proxied request to stdout; without draining, its
    // logger eventually blocks on a full pipe and traffic stalls.
    if (this.#provider === 'ngrok') {
      child.stdout?.resume();
      child.stderr?.resume();
    }

    let url;
    if (this.#provider === 'ngrok') url = await this.#untilUrl(this.#pollNgrok(exit), exit);
    else if (this.#provider === 'gradio') url = await this.#untilUrl(this.#readGradioUrl(child), exit);
    else url = await this.#untilUrl(this.#readTunnelUrl(child), exit);

    return url;
  }

  async #untilUrl(urlPromise, exit) {
    const url = await Promise.race([
      urlPromise,
      exit.then((result) => {
        if (result.error) throw result.error;
        throw new Error(`tunnel exited before reporting a url (code ${result.code ?? result.signal})`);
      }),
    ]);
    if (!url) throw new Error('tunnel did not report a url');
    return url;
  }

  #readTunnelUrl(child) {
    return new Promise((resolve) => {
      let buffer = '';
      const finish = (url) => {
        cleanup();
        resolve(url);
      };
      const onData = (chunk) => {
        buffer += chunk.toString('utf8');
        if (buffer.length > MAX_LOG_CHARS) buffer = buffer.slice(-8192);
        const url = parseTunnelLog(this.#provider, buffer);
        if (url) finish(url);
      };
      const cleanup = () => {
        child.stdout?.off('data', onData);
        child.stderr?.off('data', onData);
        child.off?.('exit', cleanup);
      };
      child.stdout?.on('data', onData);
      child.stderr?.on('data', onData);
      child.once?.('exit', cleanup);
    });
  }

  #readGradioUrl(child) {
    return new Promise((resolve) => {
      let buffer = '';
      let settled = false;
      const finish = (url) => {
        if (settled) return;
        settled = true;
        cleanup();
        resolve(url);
      };
      const onData = (chunk) => {
        buffer += chunk.toString('utf8');
        if (buffer.length > MAX_LOG_CHARS) buffer = buffer.slice(-8192);
        const url = parseTunnelLog('gradio', buffer);
        if (url) finish(url);
      };
      const onExit = () => {
        settled = true;
        cleanup();
      };
      const timer = setTimeout(() => finish(null), GRADIO_LOG_GRACE_MS);
      timer.unref?.();
      const cleanup = () => {
        clearTimeout(timer);
        child.stdout?.off('data', onData);
        child.stderr?.off('data', onData);
        child.off?.('exit', onExit);
      };
      child.stdout?.on('data', onData);
      child.stderr?.on('data', onData);
      child.once?.('exit', onExit);
    });
  }

  async #pollNgrok(exit) {
    let exited = false;
    exit.then(() => { exited = true; });

    const deadline = Date.now() + NGROK_TIMEOUT_MS;
    while (!exited && !this.#stopped) {
      try {
        const res = await this.#fetchImpl(NGROK_TUNNEL_API);
        if (res.ok) {
          const url = pickNgrokUrl(await res.json());
          if (url) return url;
        }
      } catch {
        // The local ngrok API is not listening yet.
      }
      if (Date.now() >= deadline) break;
      await this.#sleep(NGROK_POLL_MS);
    }

    if (exited) throw new Error('tunnel exited before reporting a url');
    if (this.#stopped) throw new Error('tunnel stopped');
    if (this.#fixedUrl) return this.#fixedUrl;
    throw new Error('ngrok did not report a public url');
  }

  #spawnChild() {
    if (this.#provider === 'gradio') return this.#spawnGradio();

    let args;
    if (this.#provider === 'ngrok') {
      args = ['http', String(this.#port), '--log', 'stdout', '--log-format', 'json'];
      if (this.#token) args.push('--authtoken', this.#token);
      if (this.#fixedUrl) args.push('--url', this.#fixedUrl);
    } else {
      args = ['tunnel', '--url', `http://127.0.0.1:${this.#port}`, '--no-autoupdate'];
    }
    return this.#launch(args);
  }

  /**
   * Spawn synchronously and attach failure listeners in the same tick. A
   * missing binary emits 'error' on the next tick and never emits 'exit', so
   * there must be no async gap between `spawn` and `once('error')`.
   */
  #launch(args) {
    const child = this.#spawn(this.#bin, args, this.#spawnOptions());
    const exit = new Promise((resolve) => {
      const finish = (result) => {
        child.off?.('error', onError);
        child.off?.('exit', onExit);
        resolve(result);
      };
      const onError = (error) => finish({ error });
      const onExit = (code, signal) => finish({ code, signal });
      child.once('error', onError);
      child.once('exit', onExit);
    });
    return { child, exit };
  }

  async #spawnGradio() {
    // The tunnel-request endpoint only answers GET; a POST returns 405.
    const res = await this.#fetchImpl(GRADIO_TUNNEL_ENDPOINT);
    if (!res.ok) throw new Error(`gradio tunnel request failed (${res.status})`);

    const payload = await res.json();
    const tunnel = Array.isArray(payload) ? payload[0] : payload;
    if (!tunnel || typeof tunnel.host !== 'string' || tunnel.port === undefined) {
      throw new Error('gradio tunnel request returned no tunnel');
    }

    const caFile = path.join(this.#workDir, 'root_ca.pem');
    await fsp.mkdir(this.#workDir, { recursive: true });
    await fsp.writeFile(caFile, tunnel.root_ca ?? '');

    const args = [
      'http',
      // frpc requires a proxy name; gradio needs no account, so mint one.
      '-n', this.#token || randomBytes(24).toString('base64url'),
      '-l', String(this.#port),
      '-i', '127.0.0.1',
      '--uc',
      '--sd', 'random',
      '--ue',
      '--server_addr', `${tunnel.host}:${tunnel.port}`,
      '--tls_enable',
      '--tls_trusted_ca_file', caFile,
      '--disable_log_color',
    ];
    return this.#launch(args);
  }

  #spawnOptions() {
    // The tunnel child never needs the channel PSK; keep it out of its env.
    return { cwd: this.#workDir, stdio: ['ignore', 'pipe', 'pipe'], windowsHide: true, env: childEnv() };
  }

  async #fail(err) {
    this.#stopped = true;
    this.#killChild();
    try {
      await this.#unpublish();
    } catch {
      // Unpublishing is best effort; report the tunnel failure itself.
    }
    this.#rejectReady?.(err);
  }

  #killChild() {
    const child = this.#child;
    this.#child = null;
    if (!child || typeof child.kill !== 'function') return;
    try {
      child.kill();
    } catch {
      // The child is already gone.
    }
  }
}

/* ------------------------------------------------------------------------- *
 * Interactive terminal hub
 * ------------------------------------------------------------------------- */

const DEFAULT_PTY_DIR = path.join(os.tmpdir(), 'remoteos-pty');
const DEFAULT_MAX_BUFFER_BYTES = 256 * 1024;
const DEFAULT_FINISHED_TTL_MS = 5 * 60_000;
const DEFAULT_COLS = 80;
const DEFAULT_ROWS = 24;
const TERM_INPUT = 0x00;
const TERM_OUTPUT = 0x01;
const TERM_RESIZE = 0x02;
const TERM_EXIT = 0x03;
const TERM_ATTACH = 0x04;

const ptyModuleCache = new Map();

/**
 * Install the optional terminal dependencies into a throwaway deps dir. The
 * agent itself stays zero-dependency; only a session that opens a terminal
 * pays for `@lydell/node-pty` and `ws`, and only once per directory.
 */
export function ensurePtyModules({ dir, run }) {
  const key = path.resolve(dir);
  const cached = ptyModuleCache.get(key);
  if (cached) return cached;

  const install = run || ((cmd, args) => new Promise((resolve, reject) => {
    const options = { cwd: key, stdio: 'ignore', windowsHide: true };
    // Node refuses to spawn `.cmd`/`.bat` without a shell on Windows
    // (CVE-2024-27980 hardening), and npm.cmd is exactly that.
    if (process.platform === 'win32') options.shell = true;
    const child = spawnProcess(cmd, args, options);
    child.once('error', reject);
    child.once('exit', (code) => {
      if (code === 0) resolve();
      else reject(new Error(`npm install failed (code ${code})`));
    });
  }));

  const pending = (async () => {
    await fsp.mkdir(key, { recursive: true });
    await fsp.writeFile(path.join(key, 'package.json'), JSON.stringify({ type: 'module' }));
    const npm = process.platform === 'win32' ? 'npm.cmd' : 'npm';
    await install(npm, ['install', '--no-save', '@lydell/node-pty', 'ws']);
    // `index.js` need not exist; createRequire only uses its directory to
    // resolve the freshly installed packages.
    const require = createRequire(path.join(key, 'index.js'));
    return require('@lydell/node-pty');
  })();

  ptyModuleCache.set(key, pending);
  // Do not cache a failed install forever: a retry should be able to succeed.
  pending.catch(() => ptyModuleCache.delete(key));
  return pending;
}

function termFrame(type, payload) {
  return Buffer.concat([Buffer.from([type]), Buffer.from(payload)]);
}

/**
 * Decode the first plaintext terminal frame: `[0x04][JSON]`. The payload only
 * selects an existing PTY or seeds a new one; it cannot carry a credential.
 */
export function parseAttachFrame(plaintext) {
  if (plaintext.length < 2 || plaintext[0] !== TERM_ATTACH) {
    throw new Error('first terminal frame must be attach');
  }
  const value = JSON.parse(plaintext.subarray(1).toString('utf8'));
  if (!value || typeof value !== 'object') throw new Error('invalid attach frame');
  return {
    termId: typeof value.termId === 'string' && value.termId !== '' ? value.termId : undefined,
    command: typeof value.command === 'string' ? value.command : undefined,
    cols: Number.isInteger(value.cols) ? value.cols : undefined,
    rows: Number.isInteger(value.rows) ? value.rows : undefined,
    resume: value.resume === true,
  };
}

/**
 * Present a sealed WebSocket to the terminal hub. Outgoing frames are sealed
 * as `s2c`; incoming frames are opened and pushed by the upgrade handler, which
 * owns the raw socket's `message` listener so nothing is delivered twice.
 */
export function sealTerminalSocket(socket, wsChannel) {
  const queued = [];
  let messageHandler;
  const wrapped = {
    send: (plaintext) => socket.send(wsChannel.seal('s2c', Buffer.from(plaintext))),
    on(event, handler) {
      if (event === 'message') {
        messageHandler = handler;
        for (const frame of queued.splice(0)) handler(frame);
      } else {
        socket.on(event, handler);
      }
      return wrapped;
    },
    off(event, handler) {
      if (event === 'message') {
        if (messageHandler === handler) messageHandler = undefined;
      } else {
        socket.off?.(event, handler);
      }
      return wrapped;
    },
    removeListener(event, handler) { return wrapped.off(event, handler); },
    close: (...args) => socket.close(...args),
    destroy: (...args) => socket.destroy?.(...args),
    get readyState() { return socket.readyState; },
    // Called by the upgrade handler for every opened incoming frame.
    push(frame) {
      let plaintext;
      try { plaintext = wsChannel.open('c2s', Buffer.from(frame)); }
      catch { try { socket.close(1008, 'channel rejected'); } catch {} return; }
      if (messageHandler) messageHandler(plaintext);
      else queued.push(plaintext);
    },
  };
  return wrapped;
}

/**
 * Route terminal WebSockets to one PTY per `termId`. The hub keeps a bounded
 * ring buffer so a reconnecting socket can replay what it missed, and keeps a
 * finished id around briefly so a late reconnect still learns the exit code.
 */
export function createTerminalHub(options = {}) {
  const {
    loadPty,
    depsDir = DEFAULT_PTY_DIR,
    maxBufferBytes = DEFAULT_MAX_BUFFER_BYTES,
    finishedTtlMs = DEFAULT_FINISHED_TTL_MS,
    now = Date.now,
  } = options;

  const dir = path.resolve(depsDir);
  const sessions = new Map();
  // A spawn is not in `sessions` until the lazy module load finishes, which can
  // take seconds on the first `npm install`. Remember in-flight ids so a second
  // attach (or a resume) waits for that PTY instead of spawning a duplicate.
  const pendingSpawns = new Map();
  const load = loadPty || (() => ensurePtyModules({ dir }));
  let ptyModulePromise = null;
  let closed = false;

  const getPtyModule = () => {
    if (!ptyModulePromise) {
      ptyModulePromise = Promise.resolve().then(load);
      ptyModulePromise.catch(() => { ptyModulePromise = null; });
    }
    return ptyModulePromise;
  };

  const send = (socket, frame) => {
    if (!socket || typeof socket.send !== 'function') return;
    try {
      socket.send(frame);
    } catch {
      // The socket is already gone; the close handler removes it.
    }
  };

  const sendOutput = (socket, chunk) => send(socket, Buffer.concat([Buffer.from([TERM_OUTPUT]), chunk]));
  const sendExit = (socket, exitCode) => send(socket, termFrame(TERM_EXIT, JSON.stringify({ exitCode })));

  const append = (session, chunk) => {
    const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
    session.buffered += buf.length;
    session.chunks.push(buf);
    while (session.buffered > maxBufferBytes && session.chunks.length > 0) {
      const excess = session.buffered - maxBufferBytes;
      const first = session.chunks[0];
      if (first.length <= excess) {
        session.chunks.shift();
        session.buffered -= first.length;
      } else {
        session.chunks[0] = first.subarray(excess);
        session.buffered -= excess;
      }
    }
  };

  const replayBuffer = (session) => Buffer.concat(session.chunks);

  const subscribe = (session, socket) => {
    const onMessage = (data) => {
      if (session.finished) return;
      const buf = Buffer.isBuffer(data) ? data : Buffer.from(data);
      if (buf.length === 0) return;
      const type = buf[0];
      const payload = buf.subarray(1);
      if (type === TERM_INPUT) {
        try {
          session.pty.write(payload);
        } catch {
          // A dying PTY rejects writes; its exit frame follows.
        }
      } else if (type === TERM_RESIZE) {
        try {
          const size = JSON.parse(payload.toString('utf8'));
          if (Number.isInteger(size.cols) && Number.isInteger(size.rows)) {
            session.pty.resize(size.cols, size.rows);
          }
        } catch {
          // Ignore malformed resize frames rather than dropping the socket.
        }
      }
    };
    const onClose = () => session.sockets.delete(socket);

    socket.on?.('message', onMessage);
    socket.on?.('close', onClose);
    socket.on?.('error', onClose);
    session.sockets.add(socket);
  };

  const spawnSession = async (termId, opts, socket) => {
    const ptyModule = await getPtyModule();
    if (closed) throw new Error('terminal hub is closed');

    const cols = Number.isInteger(opts.cols) && opts.cols > 0 ? opts.cols : DEFAULT_COLS;
    const rows = Number.isInteger(opts.rows) && opts.rows > 0 ? opts.rows : DEFAULT_ROWS;
    // A command line must be parsed by a shell. Passing it as the executable
    // makes `execvp("echo hello")` fail with ENOENT; with no command, open the
    // platform shell directly so an interactive session still works.
    const defaultShell = process.platform === 'win32' ? 'powershell.exe' : 'bash';
    const spec = opts.command
      ? shellSpec(opts.command, opts.shell)
      : { file: opts.shell || defaultShell, args: [] };
    const pty = ptyModule.spawn(spec.file, spec.args, {
      name: 'xterm-256color',
      cols,
      rows,
      env: childEnv(opts.env),
      cwd: opts.cwd || os.homedir(),
    });

    const session = {
      termId,
      pty,
      chunks: [],
      buffered: 0,
      sockets: new Set(),
      finished: false,
      exitCode: null,
      finishedAt: 0,
      timer: null,
    };
    sessions.set(termId, session);

    pty.onData((chunk) => {
      if (session.finished) return;
      const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
      append(session, buf);
      for (const socket of session.sockets) sendOutput(socket, buf);
    });

    pty.onExit(({ exitCode }) => {
      if (session.finished) return;
      session.finished = true;
      session.exitCode = exitCode ?? -1;
      session.finishedAt = now();
      for (const socket of session.sockets) {
        sendExit(socket, session.exitCode);
        try {
          socket.close();
        } catch {
          // Already closed.
        }
      }
      session.sockets.clear();
      session.timer = setTimeout(() => {
        if (sessions.get(termId) === session) sessions.delete(termId);
      }, finishedTtlMs);
      session.timer.unref?.();
    });

    subscribe(session, socket);
  };

  const attachToSession = (session, socket) => {
    const replay = replayBuffer(session);
    if (replay.length > 0) sendOutput(socket, replay);
    if (session.finished) {
      sendExit(socket, session.exitCode ?? -1);
      try {
        socket.close();
      } catch {
        // Already closed.
      }
      return;
    }
    subscribe(session, socket);
  };

  const attach = async (socket, opts = {}) => {
    if (closed) throw new Error('terminal hub is closed');

    const termId = typeof opts.termId === 'string' && opts.termId !== ''
      ? opts.termId
      : randomBytes(8).toString('hex');

    let session = sessions.get(termId);
    if (session && session.finished && now() - session.finishedAt >= finishedTtlMs) {
      if (session.timer) clearTimeout(session.timer);
      sessions.delete(termId);
      session = undefined;
    }

    if (session) {
      attachToSession(session, socket);
      return;
    }

    const inflight = pendingSpawns.get(termId);
    if (inflight) {
      // `resume` during the first spawn is still a resume of a PTY that is
      // about to exist; waiting here avoids a false `{exitCode:-1}`.
      await inflight;
      const spawned = sessions.get(termId);
      if (spawned) {
        attachToSession(spawned, socket);
        return;
      }
      if (closed) throw new Error('terminal hub is closed');
    }

    // `resume` means "reconnect to a PTY I already own". Never spawn a fresh
    // shell for it: the client would silently lose its session.
    if (opts.resume) {
      sendExit(socket, -1);
      try {
        socket.close();
      } catch {
        // Already closed.
      }
      return;
    }

    const spawnPromise = spawnSession(termId, opts, socket);
    pendingSpawns.set(termId, spawnPromise);
    try {
      await spawnPromise;
    } finally {
      if (pendingSpawns.get(termId) === spawnPromise) pendingSpawns.delete(termId);
    }
  };

  const close = () => {
    if (closed) return;
    closed = true;
    for (const session of sessions.values()) {
      if (session.timer) clearTimeout(session.timer);
      if (!session.finished) {
        session.finished = true;
        try {
          session.pty.kill();
        } catch {
          // Already gone.
        }
      }
      for (const socket of session.sockets) {
        try {
          socket.close();
        } catch {
          // Already closed.
        }
      }
      session.sockets.clear();
    }
    sessions.clear();
    pendingSpawns.clear();
  };

  return { attach, close };
}

/** Fire the watchdog early enough that the job is not killed mid-cleanup. */
export function computeWatchdogMs(timeoutMinutes) {
  return Math.max(60_000, timeoutMinutes * 60_000 - 120_000);
}

/* ------------------------------------------------------------------------- *
 * Entrypoint
 * ------------------------------------------------------------------------- */

function rejectUpgrade(socket, status, message, code) {
  const body = code === undefined ? '' : JSON.stringify({ error: { code } });
  const headers = code === undefined
    ? 'Connection: close\r\nContent-Length: 0\r\n'
    : `Connection: close\r\nContent-Type: application/json; charset=utf-8\r\nContent-Length: ${Buffer.byteLength(body)}\r\n`;
  try {
    socket.end(`HTTP/1.1 ${status} ${message}\r\n${headers}\r\n${body}`);
  } catch {
    // The peer may already be gone.
    try {
      socket.destroy();
    } catch {
      // Already destroyed.
    }
  }
}

/**
 * Route a terminal upgrade into the channel registry. The request carries only
 * the session id and the WebSocket id: the PSK never appears in the URL, the
 * headers or a log. `handleUpgrade` owns the raw socket from here on.
 */
export function handleTerminalUpgrade({ req, socket, head, channels, hub, getWebSocketServer, reject = rejectUpgrade }) {
  let url;
  try {
    url = new URL(req.url || '/', 'http://localhost');
  } catch {
    return reject(socket, 400, 'Bad Request');
  }
  if (url.pathname !== '/v1/term') return reject(socket, 404, 'Not Found');
  const sid = req.headers['x-remoteos-channel'];
  const wsid = req.headers['x-remoteos-wsid'];
  const entry = typeof sid === 'string' ? channels.get(sid) : undefined;
  if (!entry || typeof wsid !== 'string' || !/^[0-9a-f]{16}$/.test(wsid)) {
    return reject(socket, 401, 'Unauthorized', 'channel_unknown');
  }
  const wsChannel = entry.channel.wsChannel(wsid);
  getWebSocketServer()
    .then((wss) => wss.handleUpgrade(req, socket, head, (ws) => {
      const unpin = channels.pin(sid);
      const sealed = sealTerminalSocket(ws, wsChannel);
      let attached = false;
      const timer = setTimeout(() => { try { ws.close(1008, 'attach timeout'); } catch {} }, 10_000);
      timer.unref?.();
      ws.on('message', (data) => {
        try {
          if (!attached) {
            const plaintext = wsChannel.open('c2s', Buffer.from(data));
            clearTimeout(timer);
            const opts = parseAttachFrame(plaintext);
            attached = true;
            hub.attach(sealed, opts).catch((err) => {
              console.error(`terminal attach failed: ${err?.message ?? err}`);
              try { ws.close(1011, 'attach failed'); } catch {}
            });
            return;
          }
          sealed.push(data);
        } catch {
          try { ws.close(1008, 'channel rejected'); } catch {}
        }
      });
      ws.on('close', () => {
        clearTimeout(timer);
        unpin();
        entry.channel.forgetWs(wsid);
      });
    }))
    .catch((err) => {
      console.error(`terminal unavailable: ${err?.message ?? err}`);
      reject(socket, 500, 'Internal Server Error');
    });
}

/**
 * Wire the whole runner-side agent: HTTP API, tunnel supervisor, published
 * endpoint, terminal WebSocket and the lifecycle watchdog. `main()` stays
 * importable so unit tests can load the helpers without starting a server.
 */
export async function main(env = process.env) {
  const config = readAgentEnv(env);
  // Nothing else in the agent needs the key in `process.env`; dropping it here
  // keeps it out of every child that does not opt into `childEnv`.
  delete process.env.CHANNEL_PSK;
  const rootDir = process.cwd();
  const startedAt = new Date();

  let supervisor;
  let serverHandle;
  let hub;
  let publisher;
  let watchdog = null;
  let closing = null;

  const shutdown = () => {
    if (closing) return closing;
    closing = (async () => {
      if (watchdog) clearTimeout(watchdog);
      try {
        await publisher.remove();
      } catch {
        // Losing the endpoint delete must not keep the process alive.
      }
      supervisor.stop();
      hub?.close();
      try {
        await serverHandle.close();
      } catch {
        // The server may already be closed.
      }
    })();
    return closing;
  };

  publisher = createGitHubPublisher({
    token: env.GITHUB_TOKEN || '',
    repository: config.repository,
    sessionId: config.sessionId,
  });

  const publish = (url, generation) => publisher.publish(buildEndpointDocument({
    sessionId: config.sessionId,
    provider: config.tunnelType,
    generation,
    url,
    osLabel: config.osLabel,
    startedAt,
  }));

  supervisor = new TunnelSupervisor({
    provider: config.tunnelType,
    port: config.port,
    bin: config.tunnelBin,
    token: config.tunnelToken,
    fixedUrl: config.tunnelUrl,
    workDir: path.join(os.tmpdir(), `remoteos-tunnel-${config.sessionId}`),
    publish,
    unpublish: () => publisher.remove(),
  });

  serverHandle = createAgentServer({
    channelPsk: decodePsk(config.channelPsk),
    sessionId: config.sessionId,
    rootDir,
    onShutdown: () => {
      shutdown().finally(() => process.exit(0));
    },
  });

  await new Promise((resolve, reject) => {
    const onError = (err) => {
      serverHandle.server.off('listening', onListening);
      reject(err);
    };
    const onListening = () => {
      serverHandle.server.off('error', onError);
      resolve();
    };
    serverHandle.server.once('error', onError);
    serverHandle.server.once('listening', onListening);
    serverHandle.server.listen(config.port, '127.0.0.1');
  });

  await supervisor.start();

  hub = createTerminalHub({ depsDir: DEFAULT_PTY_DIR });

  // `ws` is only needed once a terminal actually connects. Installing it at
  // startup would make every non-TTY session depend on npm and the network.
  let wssPromise = null;
  const getWebSocketServer = () => {
    if (!wssPromise) {
      wssPromise = (async () => {
        await ensurePtyModules({ dir: DEFAULT_PTY_DIR });
        const require = createRequire(path.join(DEFAULT_PTY_DIR, 'index.js'));
        const { WebSocketServer } = require('ws');
        return new WebSocketServer({ noServer: true });
      })();
      wssPromise.catch(() => { wssPromise = null; });
    }
    return wssPromise;
  };

  serverHandle.server.on('upgrade', (req, socket, head) =>
    handleTerminalUpgrade({ req, socket, head, channels: serverHandle.channels, hub, getWebSocketServer }));

  watchdog = setTimeout(() => {
    shutdown().finally(() => process.exit(0));
  }, computeWatchdogMs(config.timeoutMinutes));
  watchdog.unref?.();

  const stop = () => {
    shutdown().finally(() => process.exit(0));
  };
  process.once('SIGINT', stop);
  process.once('SIGTERM', stop);

  console.log(`remoteos agent listening on 127.0.0.1:${config.port} via ${config.tunnelType}`);
}

const invokedPath = process.argv[1] ? path.resolve(process.argv[1]) : '';
if (invokedPath !== '' && invokedPath === path.resolve(fileURLToPath(import.meta.url))) {
  main().catch((err) => {
    console.error(`agent failed: ${err && err.message ? err.message : err}`);
    process.exit(1);
  });
}
