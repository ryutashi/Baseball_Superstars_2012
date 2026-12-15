/* Host for Gamevil "Baseball Superstars 2012" (com.gamevil.bb2012.global, libgameDSO.so armeabi).
   Emulates bionic libc, JNI, the Java side of the Nexus2 framework (Natives / NexusFont /
   NexusSound / NexusTouch / EditText) and captures the GLES1 frame upload. */
'use strict';

const BBGame = (() => {
const ArmVM = (typeof ARMVM !== 'undefined') ? ARMVM : require('./armvm.js');

const GW = 800, GH = 480;                       // game resolution (SkeletonLauncher)
const PKG = 'com.gamevil.bb2012.global';
const FILES_DIR = '/data/data/' + PKG + '/files';

const te = new TextEncoder();
const utf8 = s => te.encode(s);
const latin1 = b => { let s = ''; for (let i = 0; i < b.length; i += 8192) s += String.fromCharCode.apply(null, b.subarray(i, i + 8192)); return s; };
let tdUtf8 = null, tdKr = null, tdU16 = null;
const decUtf8 = b => (tdUtf8 || (tdUtf8 = new TextDecoder('utf-8'))).decode(b);
const decKr = b => { try { return (tdKr || (tdKr = new TextDecoder('euc-kr'))).decode(b); } catch (e) { return latin1(b); } };
const decU16 = b => (tdU16 || (tdU16 = new TextDecoder('utf-16le'))).decode(b);
const f32 = new Float32Array(1), u32 = new Uint32Array(f32.buffer);
const fbits = x => { f32[0] = x; return u32[0] | 0; };
const bitsf = x => { u32[0] = x; return f32[0]; };
const f64 = new Float64Array(1), u32d = new Uint32Array(f64.buffer);

/* JNI signature -> param kinds */
function jsig(sig) {
  const p = sig.slice(1, sig.indexOf(')')); const out = [];
  for (let i = 0; i < p.length; i++) {
    const c = p[i];
    if (c === 'L') { i = p.indexOf(';', i); out.push('L'); }
    else if (c === '[') { while (p[i] === '[') i++; if (p[i] === 'L') i = p.indexOf(';', i); out.push('['); }
    else out.push(c);
  }
  return { params: out, ret: sig.slice(sig.indexOf(')') + 1) };
}

const _cvt = new ArrayBuffer(8), _cu32 = new Uint32Array(_cvt), _cf64 = new Float64Array(_cvt), _cf32 = new Float32Array(_cvt), _ci32 = new Int32Array(_cvt);
function d2fbits(lo, hi) { _cu32[0] = lo; _cu32[1] = hi; const d = _cf64[0]; _cf32[0] = d; return _ci32[0]; }
function BBGame(opts) {
  this.opts = opts;
  const vm = this.vm = new ArmVM({ memSize: opts.memSize || (192 << 20) });
  vm.hostCall = name => this.hostCall(name);
  vm.loadElf(opts.so);
  vm.installLibgccHLE();
  if (vm.imageEnd > (64 << 20)) throw new Error('image too large');
  this.heapBase = (vm.imageEnd + 0xffff) & ~0xffff;
  this.brk = this.heapBase; this.heapEnd = vm.stackTop - 0x200000;
  const JNI_BASE = vm.extraBase;
  this.freeLists = new Map(); this.big = []; this.locals = []; this.pinned = new Set(); this.natDepth = 0;
  // objects (JNI handles)
  this.objs = new Map(); this.nobj = 0x1000;
  this.methods = []; this.mids = new Map();
  // JNIEnv and JavaVM function tables
  this.env = JNI_BASE; this.jvm = JNI_BASE + 0x10;
  const ftab = JNI_BASE + 0x100, vtab = JNI_BASE + 0x800;
  for (let i = 0; i < 240; i++) vm.m32[(ftab >> 2) + i] = vm.stub('JNI_' + i);
  vm.m32[this.env >> 2] = ftab;
  for (let i = 0; i < 8; i++) vm.m32[(vtab >> 2) + i] = vm.stub('VM_' + i);
  vm.m32[this.jvm >> 2] = vtab;
  this.cls = this.newObj({ t: 'Class', name: 'com/gamevil/nexus2/Natives' });
  // files: android "gameSave" SharedPreferences ('pref:'+key) and stdio files ('file:'+path)
  this.store = opts.saves || {};
  this.fh = new Map(); this.nfh = 0x100;
  this.tls = new Map(); this.nkey = 0;
  this.textInputed = ''; this.numberInputed = '';
  this.events = [];                 // touch/key queue (Java EventQueue semantics)
  this.timers = [];
  this.fps = 0; this.uiStatus = -1;
  this.useCustomGesture = false; this.gestureBuilder = false; this.gestureName = null;
  this.font = new NexusFont(this, opts.createCanvas);
  this.sensor = { enabled: false, calib: true, mode: 0, a: 0, b: 0, c: 0, j: 0, k: 0, l: 0, m: 0, r: null, s: null };
  this.frameBuf = 0; this.frameFmt = null;
  this.trace = opts.trace || null;
}
const P = BBGame.prototype;

/* ---------------------------------------------------------------- memory */
/* Heap: exact-size free lists for small blocks; address-ordered best-fit list with splitting and
   coalescing for large ones (asset buffers come in many different sizes, and exact-size lists alone
   let the heap grow until "out of memory" in long sessions). Block = 16-byte header (payload size) + payload. */
const BIG = 4096;
P.malloc = function (n) {
  n = ((n >>> 0) + 15) & ~15 || 16;
  if (n <= BIG) {
    const l = this.freeLists.get(n);
    if (l && l.length) return l.pop();
  } else {
    const a = this.bigFit(n);
    if (a) return a;
  }
  const a = this.brk;
  if (a + n + 16 > this.heapEnd) return this.mallocLast(n);
  this.brk += n + 16;
  this.vm.m32[a >> 2] = n; return a + 16;
};
P.bigFit = function (n) {                       // best fit among free large blocks
  const big = this.big || (this.big = []);
  let bi = -1, bn = 0;
  for (let i = 0; i < big.length; i++) { const b = big[i]; if (b.n >= n && (bi < 0 || b.n < bn)) { bi = i; bn = b.n; if (bn === n) break; } }
  if (bi < 0) return 0;
  const b = big[bi];
  if (b.n - n >= BIG + 16) {                    // split: the rest stays free
    const rest = { a: b.a + 16 + n, n: b.n - n - 16 };
    this.vm.m32[rest.a >> 2] = rest.n;
    big[bi] = rest;
  } else { big.splice(bi, 1); n = b.n; }
  this.vm.m32[b.a >> 2] = n; this.bigBytes = (this.bigBytes || 0) - (n + 16);
  return b.a + 16;
};
P.mallocLast = function (n) {                   // heap full: any free block that is large enough
  for (const [sz, l] of this.freeLists) if (sz >= n && l.length) return l.pop();
  const big = this.big || [];
  for (let i = 0; i < big.length; i++) if (big[i].n >= n) { const b = big.splice(i, 1)[0]; this.vm.m32[b.a >> 2] = b.n; return b.a + 16; }
  throw new Error('out of memory (' + (this.brk >> 20) + ' MB)');
};
P.msize = function (a) { return this.vm.m32[(a - 16) >> 2]; };
P.free = function (a) {
  a >>>= 0; if (!a) return;
  if (a < this.heapBase || a >= this.brk) { if (this.opts.log) this.opts.log('bad free 0x' + a.toString(16) + ' ' + this.vm.backtrace(3).join(' < ')); return; }
  const n = this.msize(a);
  if (n <= BIG) { let l = this.freeLists.get(n); if (!l) this.freeLists.set(n, l = []); l.push(a); return; }
  const big = this.big || (this.big = []);
  let blk = { a: a - 16, n };
  // address-ordered insert with coalescing of free neighbours
  let lo = 0, hi = big.length;
  while (lo < hi) { const mid = (lo + hi) >> 1; if (big[mid].a < blk.a) lo = mid + 1; else hi = mid; }
  if (lo < big.length && blk.a + 16 + blk.n === big[lo].a) { blk.n += 16 + big[lo].n; big.splice(lo, 1); }
  if (lo > 0 && big[lo - 1].a + 16 + big[lo - 1].n === blk.a) { lo--; big[lo].n += 16 + blk.n; blk = big[lo]; big.splice(lo, 1); }
  if (blk.a + 16 + blk.n === this.brk) { this.brk = blk.a; return; }     // top of the heap: give it back
  this.vm.m32[blk.a >> 2] = blk.n;
  big.splice(lo, 0, blk);
};
/* JNI local references: arrays and strings handed to native code live until the native call returns
   (or DeleteLocalRef), unless made global. Arrays hold heap memory, so they are freed then. */
P.pin = function (h) { if (h) this.pinned.add(h); return h; };
P.release = function (h) {
  if (!h || this.pinned.has(h)) return;
  const o = this.objs.get(h); if (!o) return;
  if (o.t === 'array') { this.free(o.addr); this.objs.delete(h); }
  else if (o.t === 'String') this.objs.delete(h);
};
P.releaseLocals = function () {
  const l = this.locals; if (!l.length) return;
  for (let i = 0; i < l.length; i++) this.release(l[i]);
  l.length = 0;
};
P.newObj = function (o) { const h = ++this.nobj; this.objs.set(h, o); if (o.t === 'array' || o.t === 'String') this.locals.push(h); return h; };
P.newArray = function (kind, data, len) {
  const sz = { Z: 1, B: 1, C: 2, S: 2, I: 4, J: 8, F: 4, D: 8 }[kind];
  const n = len !== undefined ? len : data.length / sz;
  const a = this.malloc(n * sz || 4);
  if (data) this.vm.m8.set(data, a); else this.vm.m8.fill(0, a, a + n * sz);
  return this.newObj({ t: 'array', kind, addr: a, len: n, esz: sz });
};
P.newString = function (s) { return this.newObj({ t: 'String', s: String(s) }); };
P.str = function (h) { const o = this.objs.get(h); return o && o.t === 'String' ? o.s : ''; };
P.arrBytes = function (h) { const o = this.objs.get(h); return o ? this.vm.m8.slice(o.addr, o.addr + o.len * o.esz) : new Uint8Array(0); };

/* ---------------------------------------------------------------- host call dispatch */
P.hostCall = function (name) {
  const c0 = name.charCodeAt(0);
  if (c0 === 74 && name.startsWith('JNI_')) return this.jni(+name.slice(4));
  if (c0 === 86 && name.startsWith('VM_')) return this.jvmCall(+name.slice(3));
  if (c0 === 103 && name.charCodeAt(1) === 108) return this.gl(name);
  return this.libc(name);
};

P.jvmCall = function (i) {
  const vm = this.vm, a = vm.args(3);
  if (i === 4 || i === 6) { vm.m32[a[1] >> 2] = this.env; vm.r[0] = 0; return; }   // AttachCurrentThread / GetEnv
  vm.r[0] = 0;
};

/* ---------------------------------------------------------------- GLES 1 */
P.gl = function (n) {
  const vm = this.vm, a = vm.args(9);
  switch (n) {
    case 'glGenTextures': for (let i = 0; i < a[0]; i++) vm.m32[(a[1] >> 2) + i] = ++this.ntex || (this.ntex = 1); break;
    case 'glTexImage2D': this.texInfo = { w: a[3], h: a[4], fmt: a[6], type: a[7] }; if (a[8]) this.onTexData(a[8] >>> 0, 0, 0, a[3], a[4], a[6], a[7]); break;
    case 'glTexSubImage2D': this.onTexData(a[8] >>> 0, a[2], a[3], a[4], a[5], a[6], a[7]); break;
    case 'glViewport': this.viewport = [a[0], a[1], a[2], a[3]]; break;
    case 'glVertexPointer': this.vptr = [a[0], a[1], a[2], a[3] >>> 0]; break;
    case 'glTexCoordPointer': this.tptr = [a[0], a[1], a[2], a[3] >>> 0]; break;
    case 'glDrawArrays': this.drawn = true; break;
    default: break;   // state calls: nothing to emulate for a single full-screen textured quad
  }
  vm.r[0] = 0;
};
P.onTexData = function (ptr, x, y, w, h, fmt, type) {
  // the engine renders in software and uploads the whole RGB565 frame every NativeRender
  this.frameBuf = ptr; this.lastFrameBuf = ptr; this.frameFmt = { x, y, w, h, fmt, type };
};

/* ---------------------------------------------------------------- libc */
P.libc = function (n) {
  const vm = this.vm, r = vm.r, m8 = vm.m8, m32 = vm.m32;
  const a = vm.args(4);
  let ret = 0;
  switch (n) {
    case 'malloc': ret = this.malloc(a[0]); break;
    case 'calloc': { const k = Math.imul(a[0], a[1]) >>> 0; ret = this.malloc(k); m8.fill(0, ret, ret + k); break; }
    case 'realloc': {
      const p = a[0] >>> 0, k = a[1] >>> 0;
      if (!p) { ret = this.malloc(k); break; }
      if (!k) { this.free(p); ret = 0; break; }
      const old = this.msize(p);
      if (k <= old) { ret = p; break; }
      ret = this.malloc(k); m8.copyWithin(ret, p, p + old); this.free(p); break;
    }
    case 'free': this.free(a[0]); break;
    case 'memcpy': case 'memmove': if (a[2]) m8.copyWithin(a[0] >>> 0, a[1] >>> 0, (a[1] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case 'memset': if (a[2]) m8.fill(a[1] & 255, a[0] >>> 0, (a[0] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case '__aeabi_memcpy': case '__aeabi_memcpy4': case '__aeabi_memcpy8': case '__aeabi_memmove': case '__aeabi_memmove4': case '__memcpy_chk': case '__memmove_chk':
      if (a[2]) m8.copyWithin(a[0] >>> 0, a[1] >>> 0, (a[1] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case '__aeabi_memclr': case '__aeabi_memclr4': case '__aeabi_memclr8': if (a[1]) m8.fill(0, a[0] >>> 0, (a[0] >>> 0) + (a[1] >>> 0)); break;
    case '__aeabi_memset': case '__aeabi_memset4': case '__aeabi_memset8': if (a[1]) m8.fill(a[2] & 255, a[0] >>> 0, (a[0] >>> 0) + (a[1] >>> 0)); break;
    case '__memset_chk': if (a[2]) m8.fill(a[1] & 255, a[0] >>> 0, (a[0] >>> 0) + (a[2] >>> 0)); ret = a[0]; break;
    case 'memchr': { const p = a[0] >>> 0, c = a[1] & 255, k = a[2] >>> 0; ret = 0; for (let i = 0; i < k; i++) if (m8[p + i] === c) { ret = p + i; break; } break; }
    case '__strlen_chk': return this.libc('strlen');
    case '__strcpy_chk': return this.libc('strcpy');
    case '__strcat_chk': return this.libc('strcat');
    case '__strncat_chk': return this.libc('strncat');
    case '__strchr_chk': return this.libc('strchr');
    case 'snprintf': case 'vsnprintf': case '__vsnprintf_chk': case '__vsprintf_chk': {
      let buf = a[0] >>> 0, cap, s;
      if (n === 'snprintf') { cap = a[1] >>> 0; s = this.format(a[2] >>> 0, 3, 0); }
      else if (n === 'vsnprintf') { cap = a[1] >>> 0; s = this.format(a[2] >>> 0, 0, a[3] >>> 0); }
      else if (n === '__vsnprintf_chk') { const x = vm.args(6); cap = a[1] >>> 0; s = this.format(x[4] >>> 0, 0, x[5] >>> 0); }
      else { const x = vm.args(5); cap = 0x7fffffff; s = this.format(x[3] >>> 0, 0, x[4] >>> 0); }
      if (cap) { const k = Math.min(s.length, cap - 1); m8.set(s.subarray(0, k), buf); m8[buf + k] = 0; }
      ret = s.length; break;
    }
    case 'vasprintf': { const s = this.format(a[1] >>> 0, 0, a[2] >>> 0); const p = this.malloc(s.length + 1); m8.set(s, p); m8[p + s.length] = 0; m32[a[0] >> 2] = p; ret = s.length; break; }
    case 'fprintf': case 'vfprintf': if (this.opts.logPrintf) this.opts.log(decKr(this.format(a[1] >>> 0, 2, n === 'vfprintf' ? a[2] >>> 0 : 0))); break;
    case 'fputc': ret = a[0]; break;
    case '__android_log_print': if (this.opts.logPrintf) this.opts.log('[' + latin1(vm.cstr(a[1])) + '] ' + decKr(this.format(a[2] >>> 0, 3, 0))); break;
    case '__assert2': throw new Error('assert failed: ' + latin1(vm.cstr(a[0])) + ':' + a[1] + ' ' + latin1(vm.cstr(a[3])));
    case 'posix_memalign': { const al = a[1] >>> 0, p = this.malloc((a[2] >>> 0) + al); const q = (p + al - 1) & ~(al - 1); m32[a[0] >> 2] = q; break; }
    case 'pthread_once': if (m32[a[0] >> 2] === 0) { m32[a[0] >> 2] = 1; vm.call(a[1], []); } break;
    case 'pthread_key_delete': break;
    case 'labs': ret = Math.abs(a[0]) | 0; break;
    case 'ceilf': { const fb = new Float32Array(new Int32Array([a[0]]).buffer)[0]; ret = new Int32Array(new Float32Array([Math.ceil(fb)]).buffer)[0]; break; }
    case 'strtol': case 'strtoul': case 'strtoll': case 'strtoull': case 'strtod': {
      const s = latin1(vm.cstr(a[0]));
      const mm = n === 'strtod' ? /^\s*[-+]?(\d+\.?\d*([eE][-+]?\d+)?|\.\d+([eE][-+]?\d+)?|inf(inity)?|nan)/i.exec(s)
        : (a[2] === 16 || a[2] === 0) ? /^\s*[-+]?(0[xX][0-9a-fA-F]+|\d+)/.exec(s) : /^\s*[-+]?\d+/.exec(s);
      const txt = mm ? mm[0] : '';
      if (a[1]) m32[a[1] >> 2] = (a[0] >>> 0) + txt.length;
      if (n === 'strtod') { u32d[0] = 0; f64[0] = txt ? parseFloat(txt) : 0; r[0] = u32d[0]; r[1] = u32d[1]; return; }
      let v = 0n;
      if (txt) { const tt = txt.trim(); const neg = tt[0] === '-'; const body = tt.replace(/^[-+]/, ''); v = BigInt(/^0[xX]/.test(body) ? body : (a[2] && a[2] !== 10 && a[2] !== 16 ? parseInt(body, a[2]) : body)); if (neg) v = -v; }
      if (n === 'strtoll' || n === 'strtoull') { const b = BigInt.asUintN(64, v); r[0] = Number(b & 0xffffffffn) | 0; r[1] = Number(b >> 32n) | 0; return; }
      ret = Number(BigInt.asIntN(32, v)); break;
    }
    case 'syscall': ret = -1; this.setErrno(38); break;
    case 'dl_unwind_find_exidx': ret = vm.exidx ? vm.exidx[0] : 0; if (a[1]) m32[a[1] >> 2] = vm.exidx ? vm.exidx[1] / 8 : 0; break;
    case 'sendto': case 'recvfrom': ret = -1; break;
    case 'wcslen': { let k = 0; while (m32[(a[0] >> 2) + k]) k++; ret = k; break; }
    case 'wmemcpy': case 'wmemmove': if (a[2]) m8.copyWithin(a[0] >>> 0, a[1] >>> 0, (a[1] >>> 0) + 4 * (a[2] >>> 0)); ret = a[0]; break;
    case 'wmemset': for (let k = 0; k < (a[2] >>> 0); k++) m32[(a[0] >> 2) + k] = a[1]; ret = a[0]; break;
    case 'wmemchr': { ret = 0; for (let k = 0; k < (a[2] >>> 0); k++) if (m32[(a[0] >> 2) + k] === a[1]) { ret = (a[0] >>> 0) + 4 * k; break; } break; }
    case 'wmemcmp': { ret = 0; for (let k = 0; k < (a[2] >>> 0); k++) { const x = m32[(a[0] >> 2) + k], y = m32[(a[1] >> 2) + k]; if (x !== y) { ret = x < y ? -1 : 1; break; } } break; }
    case 'memcmp': { const n2 = a[2] >>> 0; ret = 0; for (let i = 0; i < n2; i++) { const d = m8[(a[0] >>> 0) + i] - m8[(a[1] >>> 0) + i]; if (d) { ret = d; break; } } break; }
    case 'strlen': { const p = a[0] >>> 0; let e = p; while (m8[e]) e++; ret = e - p; break; }
    case 'strcpy': { const d = a[0] >>> 0, s = a[1] >>> 0; let i = 0; for (;;) { const c = m8[s + i]; m8[d + i] = c; i++; if (!c) break; } ret = a[0]; break; }
    case 'strncpy': { const d = a[0] >>> 0, s = a[1] >>> 0, k = a[2] >>> 0; let i = 0; for (; i < k && m8[s + i]; i++) m8[d + i] = m8[s + i]; for (; i < k; i++) m8[d + i] = 0; ret = a[0]; break; }
    case 'strcat': { const d = a[0] >>> 0, s = a[1] >>> 0; let e = d; while (m8[e]) e++; let i = 0; for (;;) { const c = m8[s + i]; m8[e + i] = c; i++; if (!c) break; } ret = a[0]; break; }
    case 'strncat': { const d = a[0] >>> 0, s = a[1] >>> 0, k = a[2] >>> 0; let e = d; while (m8[e]) e++; let i = 0; for (; i < k && m8[s + i]; i++) m8[e + i] = m8[s + i]; m8[e + i] = 0; ret = a[0]; break; }
    case 'strcmp': case 'strncmp': {
      const x = a[0] >>> 0, y = a[1] >>> 0, lim = n === 'strncmp' ? a[2] >>> 0 : 0x7fffffff; ret = 0;
      for (let i = 0; i < lim; i++) { const c1 = m8[x + i], c2 = m8[y + i]; if (c1 !== c2) { ret = c1 - c2; break; } if (!c1) break; }
      break;
    }
    case 'strchr': { const p = a[0] >>> 0, c = a[1] & 255; let i = p; ret = 0; for (;;) { if (m8[i] === c) { ret = i; break; } if (!m8[i]) break; i++; } break; }
    case 'strstr': { const x = latin1(vm.cstr(a[0])), y = latin1(vm.cstr(a[1])); const i = x.indexOf(y); ret = i >= 0 ? (a[0] >>> 0) + i : 0; break; }
    case 'sprintf': case 'vsprintf': { const s = this.format(a[1] >>> 0, 2, n === 'vsprintf' ? a[2] >>> 0 : 0); m8.set(s, a[0] >>> 0); m8[(a[0] >>> 0) + s.length] = 0; ret = s.length; break; }
    case 'printf': case 'vprintf': if (this.opts.logPrintf) this.opts.log(decKr(this.format(a[0] >>> 0, 1, n === 'vprintf' ? a[1] >>> 0 : 0))); break;
    case 'puts': if (this.opts.logPrintf) this.opts.log(decKr(vm.cstr(a[0]))); break;
    case 'putchar': ret = a[0]; break;
    case 'time': ret = Math.floor(this.now() / 1000); if (a[0]) m32[a[0] >> 2] = ret; break;
    case 'gettimeofday': { const t = this.now(); m32[a[0] >> 2] = Math.floor(t / 1000); m32[(a[0] >> 2) + 1] = Math.floor((t % 1000) * 1000); break; }
    case 'localtime': {
      const d = new Date(m32[a[0] >> 2] * 1000);
      const p = this.tmbuf || (this.tmbuf = this.malloc(44));
      const jan1 = new Date(d.getFullYear(), 0, 1);
      [d.getSeconds(), d.getMinutes(), d.getHours(), d.getDate(), d.getMonth(), d.getFullYear() - 1900, d.getDay(),
        Math.floor((new Date(d.getFullYear(), d.getMonth(), d.getDate()) - jan1) / 864e5), 0, -d.getTimezoneOffset() * 60, 0]
        .forEach((v, i) => { m32[(p >> 2) + i] = v; });
      ret = p; break;
    }
    case 'ceil': { u32d[0] = a[0]; u32d[1] = a[1]; f64[0] = Math.ceil(f64[0]); r[0] = u32d[0]; r[1] = u32d[1]; return; }
    case 'fopen': {
      const path = latin1(vm.cstr(a[0])), mode = latin1(vm.cstr(a[1])), key = 'file:' + normPath(path);
      if (this.opts.logFiles) this.opts.log('fopen ' + path + ' ' + mode);
      const exists = this.store[key] !== undefined;
      if (mode[0] === 'r' && !exists) { ret = 0; this.setErrno(2); break; }
      let data = exists ? this.store[key] : new Uint8Array(0);
      if (mode[0] === 'w') data = new Uint8Array(0);
      if (mode[0] !== 'r' && (mode[0] === 'w' || !exists)) this.store[key] = data;
      const h = ++this.nfh;
      this.fh.set(h, { key, pos: mode[0] === 'a' ? data.length : 0, write: mode[0] !== 'r' || mode.includes('+'), dirty: mode[0] === 'w' || (mode[0] === 'a' && !exists), eof: false });
      ret = h; break;
    }
    case 'fread': {
      const f = this.fh.get(a[3]); if (!f) { ret = 0; break; }
      const d = this.store[f.key] || new Uint8Array(0), size = a[1] >>> 0, cnt = a[2] >>> 0, want = size * cnt;
      const chunk = d.subarray(f.pos, f.pos + want); m8.set(chunk, a[0] >>> 0); f.pos += chunk.length;
      if (chunk.length < want) f.eof = true;
      ret = size ? Math.floor(chunk.length / size) : 0; break;
    }
    case 'fwrite': {
      const f = this.fh.get(a[3]); if (!f) { ret = 0; break; }
      const size = a[1] >>> 0, cnt = a[2] >>> 0, k = size * cnt;
      let d = this.store[f.key] || new Uint8Array(0);
      if (f.pos + k > d.length) { const nd = new Uint8Array(f.pos + k); nd.set(d); d = nd; }
      d.set(m8.subarray(a[0] >>> 0, (a[0] >>> 0) + k), f.pos); f.pos += k; this.store[f.key] = d; f.dirty = true; ret = cnt; break;
    }
    case 'fseek': {
      const f = this.fh.get(a[0]); if (!f) { ret = -1; break; }
      const len = (this.store[f.key] || []).length;
      f.pos = a[2] === 0 ? a[1] : a[2] === 1 ? f.pos + a[1] : len + a[1]; f.eof = false; ret = 0; break;
    }
    case 'ftell': { const f = this.fh.get(a[0]); ret = f ? f.pos : -1; break; }
    case 'feof': { const f = this.fh.get(a[0]); ret = f && f.eof ? 1 : 0; break; }
    case 'fflush': break;
    case 'fclose': { const f = this.fh.get(a[0]); this.fh.delete(a[0]); if (f && f.dirty) this.persist(f.key); break; }
    case 'access': ret = this.store['file:' + normPath(latin1(vm.cstr(a[0])))] !== undefined ? 0 : -1; break;
    case 'stat': {
      const d = this.store['file:' + normPath(latin1(vm.cstr(a[0])))];
      if (d === undefined) { ret = -1; this.setErrno(2); break; }
      m8.fill(0, a[1] >>> 0, (a[1] >>> 0) + 104); m32[((a[1] >>> 0) + 16) >> 2] = 0x81b6; m32[((a[1] >>> 0) + 48) >> 2] = d.length; break;
    }
    case 'unlink': { const k = 'file:' + normPath(latin1(vm.cstr(a[0]))); if (this.store[k] !== undefined) { delete this.store[k]; this.persist(k); } else ret = -1; break; }
    case 'rename': {
      const x = 'file:' + normPath(latin1(vm.cstr(a[0]))), y = 'file:' + normPath(latin1(vm.cstr(a[1])));
      if (this.store[x] === undefined) { ret = -1; break; }
      this.store[y] = this.store[x]; delete this.store[x]; this.persist(x); this.persist(y); break;
    }
    case '__errno': if (!this.errnoAddr) this.errnoAddr = this.malloc(4); ret = this.errnoAddr; break;
    case 'socket': case 'connect': case 'send': case 'recv': case 'select': case 'shutdown': case 'fcntl': ret = -1; this.setErrno(101); break;
    case 'inet_addr': ret = -1; break;
    case 'close': break;
    case 'pthread_mutex_init': case 'pthread_mutex_destroy': case 'pthread_mutex_lock': case 'pthread_mutex_unlock':
    case 'pthread_cond_broadcast': case 'pthread_cond_wait': break;
    case 'pthread_key_create': m32[a[0] >> 2] = ++this.nkey; break;
    case 'pthread_getspecific': ret = this.tls.get(a[0]) || 0; break;
    case 'pthread_setspecific': this.tls.set(a[0], a[1]); break;
    case '__cxa_atexit': case '__aeabi_atexit': case '__cxa_finalize': break;
    case 'raise': case 'abort': case 'exit': case '__stack_chk_fail': case '__cxa_begin_cleanup': case '__cxa_type_match':
    case '__cxa_call_unexpected': case '__gnu_Unwind_Find_exidx':
      throw new Error(n + ' called from ' + vm.where(r[14] >>> 0) + ' < ' + vm.backtrace(4).join(' < '));
    default: throw new Error('unimplemented libc ' + n + ' (from ' + vm.where(r[14] >>> 0) + ')');
  }
  r[0] = ret;
};
P.setErrno = function (e) { if (!this.errnoAddr) this.errnoAddr = this.malloc(4); this.vm.m32[this.errnoAddr >> 2] = e; };
function normPath(p) { return p.replace(/\/+/g, '/'); }
P.persist = function (key) { if (this.opts.onSave) this.opts.onSave(key, this.store[key] === undefined ? null : this.store[key]); };
P.now = function () { return this.opts.now ? this.opts.now() : Date.now(); };

/* printf family; va = pointer to va_list (0: arguments in registers/stack starting at index argi) */
P.format = function (fmtp, argi, va) {
  const vm = this.vm, m32 = vm.m32, fmt = vm.cstr(fmtp);
  let k = argi, regs = null, vp = va;
  const next = () => { if (va) { const v = vm.rd32(vp); vp += 4; return v; } if (!regs) regs = vm.args(argi + 32); return regs[k++]; };
  const next64 = () => {
    if (va) { vp = (vp + 7) & ~7; const lo = vm.rd32(vp), hi = vm.rd32(vp + 4); vp += 8; return [lo, hi]; }
    if (!regs) regs = vm.args(argi + 32); if (k & 1) k++; const lo = regs[k], hi = regs[k + 1]; k += 2; return [lo, hi];
  };
  const out = [];
  const push = s => { if (typeof s === 'string') for (let i = 0; i < s.length; i++) out.push(s.charCodeAt(i) & 255); else for (let i = 0; i < s.length; i++) out.push(s[i]); };
  for (let i = 0; i < fmt.length; i++) {
    const c = fmt[i];
    if (c !== 37) { out.push(c); continue; }
    let j = i + 1, flags = '', width = '', prec = null, len = '';
    while ('-0 +#'.includes(String.fromCharCode(fmt[j]))) flags += String.fromCharCode(fmt[j++]);
    if (fmt[j] === 42) { width = String(next() | 0); j++; } else while (fmt[j] >= 48 && fmt[j] <= 57) width += String.fromCharCode(fmt[j++]);
    if (fmt[j] === 46) { j++; prec = ''; if (fmt[j] === 42) { prec = String(next() | 0); j++; } else while (fmt[j] >= 48 && fmt[j] <= 57) prec += String.fromCharCode(fmt[j++]); }
    while (fmt[j] === 108 || fmt[j] === 104 || fmt[j] === 76 || fmt[j] === 122 || fmt[j] === 106 || fmt[j] === 116) len += String.fromCharCode(fmt[j++]);
    const conv = String.fromCharCode(fmt[j]); i = j;
    if (conv === '%') { out.push(37); continue; }
    let s;
    if ('fFeEgG'.includes(conv)) {
      const [lo, hi] = next64(); u32d[0] = lo; u32d[1] = hi; const d = f64[0]; const p = prec === null || prec === '' ? 6 : +prec;
      if (conv === 'f' || conv === 'F') s = d.toFixed(p);
      else if (conv === 'e' || conv === 'E') { s = d.toExponential(p).replace(/e([+-])(\d)$/, 'e$10$2'); if (conv === 'E') s = s.toUpperCase(); }
      else { s = String(Number(d.toPrecision(p || 1))); }
      if (flags.includes('+') && d >= 0) s = '+' + s;
    } else if (len === 'll' || len === 'L' || len === 'j' || len === 'q') {
      const [lo, hi] = next64(); let v = (BigInt(hi) << 32n) | BigInt(lo >>> 0);
      if (conv === 'd' || conv === 'i') v = BigInt.asIntN(64, v);
      s = conv === 'x' ? v.toString(16) : conv === 'X' ? v.toString(16).toUpperCase() : v.toString();
    } else {
      const v = next();
      switch (conv) {
        case 'd': case 'i': s = String(len === 'hh' ? (v << 24 >> 24) : len === 'h' ? (v << 16 >> 16) : v | 0); if (flags.includes('+') && (v | 0) >= 0) s = '+' + s; break;
        case 'u': s = String(len === 'hh' ? v & 255 : len === 'h' ? v & 0xffff : v >>> 0); break;
        case 'x': s = (v >>> 0).toString(16); break;
        case 'X': s = (v >>> 0).toString(16).toUpperCase(); break;
        case 'o': s = (v >>> 0).toString(8); break;
        case 'c': s = [v & 255]; break;
        case 's': s = v ? vm.cstr(v) : [40, 110, 117, 108, 108, 41]; if (prec !== null && prec !== '') s = s.slice(0, +prec); break;
        case 'p': s = '0x' + (v >>> 0).toString(16); break;
        default: s = '';
      }
      if (prec !== null && prec !== '' && 'diuxXo'.includes(conv)) {
        const neg = typeof s === 'string' && s[0] === '-'; let digits = neg ? s.slice(1) : s;
        if (digits.length < +prec) digits = '0'.repeat(+prec - digits.length) + digits;
        if (+prec === 0 && digits === '0') digits = '';
        s = (neg ? '-' : '') + digits;
      }
    }
    const L = s.length, w = +width || 0;
    if (L < w) {
      const pad = w - L;
      if (flags.includes('-')) { push(s); for (let q = 0; q < pad; q++) out.push(32); continue; }
      if (flags.includes('0') && conv !== 's' && conv !== 'c' && typeof s === 'string' && prec === null) {
        const sign = (s[0] === '-' || s[0] === '+') ? s[0] : ''; s = sign + '0'.repeat(pad) + s.slice(sign.length);
      } else for (let q = 0; q < pad; q++) out.push(32);
    }
    push(s);
  }
  return Uint8Array.from(out);
};

/* ---------------------------------------------------------------- JNI */
P.jni = function (i) {
  const vm = this.vm, r = vm.r, a = vm.args(5);
  let ret = 0;
  if (i === 4) ret = 0x10006;                                                // GetVersion
  else if (i === 6) ret = this.newObj({ t: 'Class', name: latin1(vm.cstr(a[1])) });   // FindClass
  else if (i === 15 || i === 16 || i === 17 || i === 228) ret = 0;          // exceptions
  else if (i === 21) ret = this.pin(a[1]);                                  // NewGlobalRef (never freed)
  else if (i === 25) ret = a[1];                                            // NewLocalRef
  else if (i === 22 || i === 26 || i === 19) ret = 0;
  else if (i === 23) { this.release(a[1]); ret = 0; }                     // DeleteLocalRef
  else if (i === 20) ret = a[1];
  else if (i === 31) { const o = this.objs.get(a[1]); ret = this.newObj({ t: 'Class', name: o ? (o.cls || o.t) : '?' }); }
  else if (i === 33 || i === 113 || i === 94 || i === 144) {               // Get(Static)MethodID / FieldID
    const key = (i === 94 || i === 144 ? 'F|' : 'M|') + latin1(vm.cstr(a[2])) + '|' + latin1(vm.cstr(a[3]));
    if (!this.mids.has(key)) { this.methods.push(key); this.mids.set(key, this.methods.length); }
    ret = this.mids.get(key);
  } else if ((i >= 34 && i <= 63) || (i >= 114 && i <= 143)) {             // Call(Static)<T>Method[V|A]
    const base = i < 114 ? 34 : 114, variant = (i - base) % 3;
    const [, name, sig] = this.methods[a[2] - 1].split('|');
    const { params, ret: rt } = jsig(sig);
    const vals = [];
    if (variant === 0) {
      const raw = vm.args(3 + 2 * params.length + 2); let j = 3;
      // C varargs: float is promoted to double (8-byte aligned pair)
      for (const p of params) { if (p === 'J' || p === 'D' || p === 'F') { if (j & 1) j++; vals.push(p === 'F' ? d2fbits(raw[j], raw[j + 1]) : [raw[j], raw[j + 1]]); j += 2; } else vals.push(raw[j++]); }
    } else {
      let p2 = a[3] >>> 0;
      for (const p of params) {
        if (variant === 1) { if (p === 'J' || p === 'D' || p === 'F') { p2 = (p2 + 7) & ~7; vals.push(p === 'F' ? d2fbits(vm.rd32(p2), vm.rd32(p2 + 4)) : [vm.rd32(p2), vm.rd32(p2 + 4)]); p2 += 8; } else { vals.push(vm.rd32(p2)); p2 += 4; } }
        else { vals.push(p === 'J' || p === 'D' ? [vm.rd32(p2), vm.rd32(p2 + 4)] : vm.rd32(p2)); p2 += 8; }
      }
    }
    this.curThis = a[1];
    const v = this.java(name, sig, vals);
    if (rt === 'J' || rt === 'D') { const pair = Array.isArray(v) ? v : [v | 0, Math.floor((v || 0) / 4294967296)]; r[0] = pair[0]; r[1] = pair[1]; return; }
    ret = v === undefined || v === null ? 0 : (v === true ? 1 : v === false ? 0 : v);
  } else if ((i >= 95 && i <= 103) || (i >= 145 && i <= 153)) {            // Get(Static)<T>Field
    const [, name] = this.methods[a[2] - 1].split('|');
    ret = this.field(name, a[1]);
  } else if ((i >= 104 && i <= 112) || (i >= 154 && i <= 162)) ret = 0;    // Set...Field
  else if (i === 163) ret = this.newObj({ t: 'String', s: decU16(vm.m8.slice(a[1] >>> 0, (a[1] >>> 0) + 2 * a[2])) });   // NewString
  else if (i === 164) ret = this.str(a[1]).length;                          // GetStringLength
  else if (i === 165) { const s = this.str(a[1]); const p = this.malloc(2 * s.length + 2); for (let k = 0; k < s.length; k++) vm.m16[(p >> 1) + k] = s.charCodeAt(k); vm.m16[(p >> 1) + s.length] = 0; ret = p; }
  else if (i === 166 || i === 170) this.free(a[2]);
  else if (i === 167) ret = this.newObj({ t: 'String', s: decUtf8(vm.cstr(a[1])) });   // NewStringUTF (modified UTF-8)
  else if (i === 168) ret = utf8(this.str(a[1])).length;                   // GetStringUTFLength
  else if (i === 169) { const b = utf8(this.str(a[1])); const p = this.malloc(b.length + 1); vm.m8.set(b, p); vm.m8[p + b.length] = 0; if (a[2]) vm.m8[a[2] >>> 0] = 1; ret = p; }
  else if (i === 171) { const o = this.objs.get(a[1]); ret = !o ? 0 : o.t === 'oarray' ? o.items.length : o.len; }
  else if (i === 172) ret = this.newObj({ t: 'oarray', items: new Array(a[1]).fill(a[3]) });
  else if (i === 173) ret = this.objs.get(a[1]).items[a[2]] || 0;
  else if (i === 174) this.objs.get(a[1]).items[a[2]] = a[3];
  else if (i >= 175 && i <= 182) ret = this.newArray('ZBCSIJFD'[i - 175], null, a[1]);
  else if (i >= 183 && i <= 190) { if (a[2]) vm.m8[a[2] >>> 0] = 0; ret = this.objs.get(a[1]).addr; }
  else if (i >= 191 && i <= 198) ret = 0;
  else if (i >= 199 && i <= 214) {                                         // Get/Set<T>ArrayRegion
    const sz = [1, 1, 2, 2, 4, 8, 4, 8][(i - 199) & 7], o = this.objs.get(a[1]), buf = a[4] >>> 0, off = a[2] * sz, len = a[3] * sz;
    if (i <= 206) vm.m8.copyWithin(buf, o.addr + off, o.addr + off + len);
    else vm.m8.copyWithin(o.addr + off, buf, buf + len);
  }
  else if (i === 215 || i === 216) ret = 0;                                // (Un)RegisterNatives
  else if (i === 222) { if (a[2]) vm.m8[a[2] >>> 0] = 0; ret = this.objs.get(a[1]).addr; }   // GetPrimitiveArrayCritical
  else if (i === 223) ret = 0;
  else throw new Error('unimplemented JNI function #' + i + ' (from ' + vm.where(r[14] >>> 0) + ')');
  r[0] = ret;
};

P.field = function (name, obj) {
  switch (name) {
    case 'versionName': return this.newString(this.opts.versionName || '1.1.5');
    case 'versionCode': return this.opts.versionCode || 115;
    case 'GET_SIGNATURES': return 64;
    case 'signatures': {
      const sig = this.newObj({ t: 'Signature', cls: 'android/content/pm/Signature' });
      return this.newObj({ t: 'oarray', items: [sig] });
    }
    case 'myActivity': return this.newObj({ t: 'Activity', cls: 'com/gamevil/nexus2/NexusGLActivity' });
    default: if (this.opts.log) this.opts.log('field? ' + name); return 0;
  }
};

/* ---------------------------------------------------------------- the Java side */
P.java = function (name, sig, v) {
  const O = this.opts;
  if (this.trace) this.trace('java', name, v);
  if (name.startsWith('GFA_')) return this.font.call(name, v);
  switch (name) {
    // ---- assets & storage
    case 'isAssetExist': { const p = this.str(v[0]); const sz = O.assetSize(p); if (sz > 0) return sz; return this.prefOrDownload(p); }
    case 'readAssete': { const d = O.readAsset(this.str(v[0])); return d ? this.newArray('B', d) : 0; }
    case 'isDownloadFileExist': return 0;
    case 'loadFileFromStorage': return 0;
    case 'loadFile': case 'ccgxLoadDataFromFile': { const d = this.store['pref:' + this.str(v[0])]; return d !== undefined ? this.newArray('B', d) : 0; }
    case 'saveFile': case 'ccgxSaveDataToFile': {
      const key = 'pref:' + this.str(v[0]), d = this.arrBytes(v[1]);
      this.store[key] = d; this.persist(key); return d.length;
    }
    case 'isFileExist': case 'ccgxIsFileExist': { const d = this.store['pref:' + this.str(v[0])]; return d !== undefined ? d.length : 0; }
    case 'deleteFile': case 'ccgxDeleteFile': { const key = 'pref:' + this.str(v[0]); delete this.store[key]; this.persist(key); return 1; }
    case 'getAbsolueFilePath': return this.newString(FILES_DIR);
    case 'DeleteSDcardFolder': return 0;
    case 'GetFileFromHttp': return -1;
    // ---- device info
    case 'getPhoneNumber': case 'getOldPhoneNumber': return this.newArray('B', utf8(O.phoneNumber || '01012345678'));
    case 'getSimSerialNumber': return this.newArray('B', utf8('8982' + '0'.repeat(16)));
    case 'getMacAddress': return this.newArray('B', utf8('02:00:00:00:00:00'));
    case 'getDeviceID': case 'getAndroidID': return this.newArray('B', utf8(O.deviceId || '358240051111110'));
    case 'getPhoneModel': return this.newArray('B', utf8('iPhone'));
    case 'getDeviceType': return this.newArray('B', utf8('AD Default'));
    case 'getOsVersion': return this.newArray('B', utf8('4.4.2'));
    case 'getCarrierName': return this.newArray('B', utf8(''));
    case 'getLanguage': return this.newArray('B', utf8(O.language || 'en'));
    case 'getLocaleID': return O.localeId || 0;
    case 'getCompany': return O.company !== undefined ? O.company : 0;   // g3.b.X (market id); 5/7 = Google Play build
    case 'getVersion': return this.newString('1.1.5');
    case 'getFreeMemory': return [128 << 20, 0];
    case 'getMaxMemory': case 'getTotalMemory': return [256 << 20, 0];
    case 'getUsedMemory': return [32 << 20, 0];
    case 'getGLOptionLinear': return 1;
    case 'saveGLOptionLinear': return 0;
    case 'isDomestic': return 0;
    case 'isEmulator': return 0;
    // ---- network / services: not available any more (handled as "no network")
    case 'isNetAvailable': case 'netConnect': return -1;
    case 'NexusGetNetStrength': return 0;
    case 'NexusIsTryNetConnet': return 0;
    case 'getInetHostAddress': return 0;
    case 'isGamevilLiveLogined': return 0;
    case 'getGamevilLiveID': case 'getGamevilLivePW': return this.newArray('B', new Uint8Array(0));
    case 'reqestGamevilLiveLogin': case 'checkTapjoyOffer': case 'openTapjoyOffer': case 'showAwardGamevilCPIDialog': return 0;
    case 'isTapjoyReady': return 0;
    case 'isUserAcceptC2dm': return 0;
    case 'setUserAcceptC2dm': case 'setLocalPushNotification': case 'cancelLocalPushNotification': return 0;
    case 'trackEventDispatch': case 'trackPageViewDispatch': return 0;
    case 'openUrl': case 'openStoreWithProductId': case 'loadLocalUrl': return 0;
    // ---- in-app purchase: the store cannot be reached; behave like a cancelled Play dialog
    case 'requestIAP': this.pendingIAP = { idx: v[0], pid: this.str(v[1]) }; if (O.onIAP) O.onIAP(this.pendingIAP); return 0;
    // ---- UI glue
    case 'changeUIStatus': case 'OnUIStatusChange': this.uiStatus = v[0]; if (O.onUIStatus) O.onUIStatus(v[0]); return 0;
    case 'OnEvent': if (O.onEvent) O.onEvent(v[0]); return 0;
    case 'OnMessage': return 0;
    case 'showLoadingDialog': case 'hideLoadingDialog': case 'HideLoadingDialog': case 'updateDialogue': return 0;
    case 'showTitleComponent': case 'hideTitleComponent': case 'showTermsButton': case 'hideTermsButton': return 0;
    case 'openHelpHtml': if (O.onHelp) O.onHelp(v[0], v[1]); return 0;
    case 'closeHelpHtml': if (O.onHelp) O.onHelp(-1, -1); return 0;
    case 'finishApp': if (O.onExit) O.onExit(); return 0;
    case 'GWSwapBuffers': return 0;
    case 'SetSpeed': if (v[0] > 0) this.fps = v[0]; return 0;
    case 'OnAsyncTimerSet': {
      const idx = v[1], stemp = v.length > 2 ? v[2] : 0;
      this.timers = this.timers.filter(t => t.idx !== idx);
      this.timers.push({ due: this.now() + v[0], idx, stemp }); return 0;
    }
    // ---- sound
    case 'OnSoundPlay': if (O.onSound) O.onSound(v[0], v[1], !!v[2]); return 0;
    case 'OnStopSound': case 'stopAndroidSound': if (O.onSound) O.onSound(-1, 0, false); return 0;
    case 'OnVibrate': case 'vibrateAndroid': if (O.onVibrate) O.onVibrate(v[0]); return 0;
    // ---- text input (Android EditText)
    case 'getPlayerName': return this.newString(this.textInputed);
    case 'getPlayerNameByte': return this.newArray('B', utf8(this.textInputed));
    case 'getPlayerNumberByte': return this.newArray('B', utf8(this.numberInputed));
    case 'clearPlayerName': this.textInputed = ''; return 0;
    case 'clearNumber': this.numberInputed = ''; return 0;
    case 'NexusSetText': this.textInputed = this.str(v[0]); if (O.onSetText) O.onSetText(this.textInputed); return 0;
    case 'NexusSetMaxLengthTextInput': this.maxText = v[0]; return 0;
    case 'NexusSetMaxLengthNumberInput': this.maxNumber = v[0]; return 0;
    case 'NexusSetBlockText': case 'NexusSetEngInput': return 0;
    // ---- touch gestures / sensors
    case 'NexusTouchSetUseCustomeGesture': this.useCustomGesture = !!v[0]; return 0;
    case 'NexusTouchSetCheckGestureBuilder': this.gestureBuilder = !!v[0]; if (v[0] && O.log) O.log('gesture builder mode requested'); return 0;
    case 'NexusTouchGestureEnable': case 'NexusTouchSetShowGestureLine': return 0;
    case 'NexusTouchSimpleFlingEnable': this.simpleFling = !!v[0]; return 0;
    case 'NexusTouchGestureName': { const n = this.useCustomGesture ? this.gesture.name : this.gestureName; return n === null ? 0 : this.newString(n); }
    case 'NexusTouchInitGestureName': this.gestureName = null; if (this.useCustomGesture) this.gesture.name = null; return 0;
    // orientation sensor (p3.e): the game reads the integer pitch/roll and their changes
    case 'NexusSensorEnable': { const S = this.sensor; S.enabled = !!v[0]; S.calib = !!v[0]; if (O.onSensor) O.onSensor(S.enabled); return 0; }
    case 'NexusSensorOrientationType': this.sensor.mode = v[0] ? 1 : 0; return 0;
    case 'GetNexusSensorXAngle': return this.sensor.l | 0;
    case 'GetNexusSensorYAngle': return this.sensor.m | 0;
    case 'GetNexusSensorXInc': return this.sensor.j | 0;
    case 'GetNexusSensorYInc': return this.sensor.k | 0;
    case 'IsNexusSensorBottomOrientation': return this.sensor.r === 'b' ? 1 : 0;
    case 'IsNexusSensorTopOrientation': return this.sensor.r === 'a' ? 1 : 0;
    case 'IsNexusSensorLeftOrientation': return this.sensor.s === 'c' ? 1 : 0;
    case 'IsNexusSensorRightOrientation': return this.sensor.s === 'd' ? 1 : 0;
    case 'IsNexusSensorBottomAcceleration': case 'IsNexusSensorLeftAcceleration': case 'IsNexusSensorRightAcceleration':
    case 'IsNexusSensorShakeDevice': case 'IsNexusSensorTopAcceleration': return 0;   // only the orientation sensor is registered
    // ---- signature check (game code itself ignores the result in this build)
    case 'getPackageManager': return this.newObj({ t: 'PackageManager', cls: 'android/content/pm/PackageManager' });
    case 'getPackageName': return this.newString(PKG);
    case 'getPackageInfo': return this.newObj({ t: 'PackageInfo', cls: 'android/content/pm/PackageInfo' });
    case 'hashCode': return this.opts.certHash !== undefined ? this.opts.certHash : 0;
    default:
      if (O.log) O.log('unhandled Java method ' + name + sig);
      return 0;
  }
};
P.prefOrDownload = function () { return 0; };

/* ---------------------------------------------------------------- BB_CustomeGesture (port) */
function CustomGesture(host) {
  this.host = host; this.name = null; this.start = { x: 0, y: 0 }; this.moves = []; this.moveCnt = 0;
  this.dtapCnt = 0; this.dtapStart = 0; this.dtapInterval = false; this.dtap = false; this.dtapLast = { x: 0, y: 0 };
}
const fr = Math.fround;
CustomGesture.prototype.touch = function (action, x, y) {
  x = fr(x); y = fr(y);
  if (action === 0) { this.start = { x, y }; this.moveCnt = 0; this.dtapCnt++; this.dtapStart = this.host.now(); }
  else if (action === 1) { this.check({ x, y }); if (this.dtapCnt >= 2) this.dtapCnt = 0; }
  else if (action === 2) { if (this.moveCnt < 255) this.moves[this.moveCnt] = { x, y }; this.moveCnt++; }
};
CustomGesture.prototype.check = function (p) {
  const S = this.start, dx = fr(Math.abs(fr(S.x - p.x))), dy = fr(Math.abs(fr(S.y - p.y)));
  const dist = (a, b) => fr(Math.sqrt(fr(fr(fr(b.x - a.x) * fr(b.x - a.x)) + fr(fr(b.y - a.y) * fr(b.y - a.y)))));
  const angleLines = (a, b, c, d) => {
    const v0 = fr(b.x - a.x), v1 = fr(b.y - a.y), v2 = fr(d.x - c.x), v3 = fr(d.y - c.y);
    const q = fr(fr(fr(v0 * v2) + fr(v1 * v3)) / fr(fr(Math.sqrt(fr(fr(v0 * v0) + fr(v1 * v1)))) * fr(Math.sqrt(fr(fr(v2 * v2) + fr(v3 * v3))))));
    return fr(180 * Math.acos(q) / Math.PI);
  };
  const resetTap = () => { this.dtapInterval = false; this.dtap = false; this.dtapCnt = 0; };
  if (!(dx < 60 || dy > 40)) { if (S.x < p.x) this.name = 'BALL_GT_LR'; else if (S.x > p.x) this.name = 'BALL_GT_RL'; resetTap(); return; }
  if (!(dy < 60 || dx > 40)) { this.name = S.y >= p.y ? 'BALL_GT_BT' : 'BALL_GT_TB'; resetTap(); return; }
  let ok = !(this.moveCnt < 10 || this.moveCnt > 255);
  if (dist(S, p) > 100) ok = false;
  if (ok) {
    let l = S, rr = S, t = S, b = S;
    for (let i = 0; i < this.moveCnt; i++) {
      const q = this.moves[i];
      if (q.x < l.x) l = q; if (q.x > rr.x) rr = q; if (q.y < t.y) t = q; if (q.y > b.y) b = q;
    }
    const c = { x: fr(l.x + (rr.x - l.x) / 2), y: fr(t.y + (b.y - t.y) / 2) };
    const rad = fr(Math.abs(dist(c, S)));
    let prev = 0, dirSet = 0;
    const lo = fr(rad - rad * 24), hi = fr(rad + rad * 24);
    for (let i = 0; i < this.moveCnt;) {
      const q = this.moves[i];
      const d = fr(Math.abs(dist(c, q)));
      if (!(d >= lo && d <= hi)) { ok = false; break; }
      const ang = angleLines(S, c, q, c);
      if (ang <= prev || dirSet === 0 || i >= this.moveCnt - 3) {
        if (ang < prev && dirSet === 0) dirSet = 1;
        prev = ang; i++;
      } else { ok = false; break; }
    }
  }
  if (ok) { this.name = 'BALL_GT_SP'; resetTap(); return; }
  if (this.host.now() - this.dtapStart > 1000) { this.dtapInterval = false; this.dtap = false; }
  else if (dx >= 60 || dy >= 60) { this.dtapInterval = false; this.dtap = false; }
  else if (this.dtapInterval) {
    this.dtapInterval = false;
    const ex = Math.abs(this.dtapLast.x - p.x), ey = Math.abs(this.dtapLast.y - p.y);
    if (ex < 60 && ey < 60 && this.dtapCnt >= 2) this.dtap = true;
  } else { this.dtapInterval = true; this.dtapLast = { x: p.x, y: p.y }; }
  if (!this.dtap && !this.dtapInterval) { this.dtapCnt = 0; this.name = 'GESTURE_NONE'; }
  else if (this.dtap) { this.name = 'BALL_GT_ST'; this.dtapInterval = false; this.dtap = false; this.dtapCnt = 0; }
};

/* ---------------------------------------------------------------- NexusFont (Android Paint/Canvas text) */
function NexusFont(host, createCanvas) {
  this.h = host; this.createCanvas = createCanvas; this.inited = false;
  this.fonts = [null, null, null, null, null]; this.cur = -1; this.s = '';
  this.size = 12; this.color = 0xff000000 | 0; this.align = 1;
  this.rect = 0; this.msize = 0; this.ibuf = 0;
  this.family = (host.opts.fontFamily || 'sans-serif');
}
const ASC = 0.928, DESC = 0.244;                 // Roboto / Droid Sans metrics (per unit size)
NexusFont.prototype.ctxFont = function () { this.g.font = this.size + 'px ' + this.family; };
NexusFont.prototype.measure = function (s) { if (!s) return 0; this.ctxFont(); return this.g.measureText(s).width; };
NexusFont.prototype.descentI = function () { return Math.ceil(this.size * DESC); };
NexusFont.prototype.charH = function () { return Math.trunc(this.size); };
NexusFont.prototype.breakText = function (s, maxw) {
  this.ctxFont(); let w = 0;
  for (let i = 0; i < s.length; i++) { w += this.g.measureText(s[i]).width; if (w > maxw) return i; }
  return s.length;
};
NexusFont.prototype.words = function (s) {
  // java.text.BreakIterator word boundaries, approximated: letter/digit runs or single other chars
  const b = [0]; let i = 0;
  const isW = ch => /[\p{L}\p{N}_']/u.test(ch);
  while (i < s.length) { let j = i + 1; if (isW(s[i])) while (j < s.length && isW(s[j])) j++; b.push(j); i = j; }
  return b;
};
NexusFont.prototype.firstLine = function (s, maxw) {
  const n = this.breakText(s, maxw);
  if (n >= s.length) return s.length;
  const b = this.words(s); let taken = 0;
  for (let k = 1; k < b.length; k++) { if (b[k] - b[k - 1] + taken <= n) taken += b[k] - b[k - 1]; else break; }
  return taken;
};
NexusFont.prototype.lines = function (s, maxw) {
  const out = [];
  for (;;) { const n = this.firstLine(s, maxw); if (n >= s.length || n <= 0) { out.push(s); return out; } out.push(s.slice(0, n)); s = s.slice(n); }
};
NexusFont.prototype.clear = function () { this.g.clearRect(0, 0, this.w, this.hh); };
NexusFont.prototype.draw = function (x, ybase, text) {
  if (!text) return;
  this.ctxFont();
  const c = this.color >>> 0;
  this.g.fillStyle = 'rgba(' + ((c >>> 16) & 255) + ',' + ((c >>> 8) & 255) + ',' + (c & 255) + ',' + (((c >>> 24) & 255) / 255) + ')';
  this.g.textAlign = this.align === 0 ? 'center' : this.align === 2 ? 'right' : 'left';
  this.g.textBaseline = 'alphabetic';
  this.g.fillText(text, x, ybase);
};
NexusFont.prototype.floats = function (vals, handle) {
  const h = this.h;
  if (!handle) handle = h.pin(h.newArray('F', null, vals.length));
  const o = h.objs.get(handle);
  for (let i = 0; i < vals.length; i++) h.vm.m32[(o.addr >> 2) + i] = fbits(vals[i]);
  return handle;
};
NexusFont.prototype.call = function (name, v) {
  const h = this.h;
  switch (name) {
    case 'GFA_IsInitialized': return this.inited ? 1 : 0;
    case 'GFA_Init':
      if (!this.inited) {
        this.w = v[0]; this.hh = v[1]; this.bpp = v[2]; this.ckey = v[3];
        this.canvas = this.createCanvas(this.w, this.hh);
        this.g = this.canvas.getContext('2d', { willReadFrequently: true });
        this.inited = true; this.size = 12; this.color = 0xff000000 | 0; this.align = 1; this.cur = -1;
        this.ibuf = h.pin(h.newArray(this.bpp === 16 ? 'S' : 'I', null, this.w * this.hh));
        this.rect = 0; this.msize = 0;
      }
      return 1;
    case 'GFA_Release': this.inited = false; return 0;
    case 'GFA_CreateFont': {
      const fam = h.str(v[0]);
      for (let i = 0; i < 5; i++) if (this.fonts[i] === fam) return i;
      for (let i = 0; i < 5; i++) if (this.fonts[i] === null) { this.fonts[i] = fam; return i; }
      return -1;
    }
    case 'GFA_ReleaseFont': if (v[0] >= 0 && v[0] < 5) this.fonts[v[0]] = null; if (this.cur === v[0]) this.cur = -1; return 0;
    case 'GFA_SetFont': { const i = v[0] | 0; if (i !== this.cur) { if (i >= 0 && i < 5 && this.fonts[i] !== null) this.cur = i; return this.cur; } return i; }
    case 'GFA_GetCurrentFont': return this.cur;
    case 'GFA_SetTextSize': this.size = bitsf(v[0]); return 0;
    case 'GFA_GetTextSize': return fbits(this.size);
    case 'GFA_SetColor': this.color = v[0] | 0; return 0;
    case 'GFA_GetColor': return this.color;
    case 'GFA_SetAntiAlias': case 'GFA_SetLocale': return 0;
    case 'GFA_SetTextAlign': this.align = v[0] === 0 ? 0 : v[0] === 2 ? 2 : 1; return 0;
    case 'GFA_CharHeight': return this.charH();
    case 'GFA_CharWidth': return Math.trunc(this.measure('酉�'));
    case 'GFA_GetAscent': return -Math.ceil(-this.size * ASC);
    case 'GFA_GetDescent': return Math.ceil(this.size * DESC);
    case 'GFA_SetString': { const t = h.str(v[0]), n = v[1] | 0; this.s = n > 0 && n < t.length ? t.slice(0, n) : t; return 0; }
    case 'GFA_SetStringFromKSC5601': this.s = decKr(h.arrBytes(v[0])); return 0;
    case 'GFA_SetStringFromUnicode': this.s = decU16(h.arrBytes(v[0])); return 0;
    case 'GFA_GetStringLength': return this.s.length;
    case 'GFA_GetTextWidth': return fbits(this.measure(h.str(v[0]).slice(0, v[1])));
    case 'GFA_DrawFont': {
      this.clear(); const ch = this.charH();
      this.draw(0, ch - this.descentI() + 1, this.s);
      this.rect = this.floats([0, 0, this.measure(this.s), ch + 1], this.rect); return this.rect;
    }
    case 'GFA_DrawText': {
      const x = bitsf(v[0]), y = bitsf(v[1]), maxw = bitsf(v[3]);
      this.clear(); const ch = this.charH(); let yy = y + ch, mw = 0;
      for (const ln of this.lines(this.s, maxw)) { this.draw(x, yy, ln); mw = Math.max(mw, this.measure(ln)); yy += ch; }
      yy -= ch;
      this.rect = this.floats([x, y, mw, yy - y + this.descentI()], this.rect); return this.rect;
    }
    case 'GFA_MeasureText': {
      const maxw = bitsf(v[1]), ch = this.charH(), ls = this.lines(this.s, maxw);
      let mw = 0; for (const l of ls) mw = Math.max(mw, this.measure(l));
      this.msize = this.floats([mw, ch * ls.length + this.descentI()], this.msize); return this.msize;
    }
    case 'GFA_GetWordwrapPositionEx': {
      const maxw = bitsf(v[0]); let t = this.s; const out = []; let tot = 0;
      while (t.length) { const n = this.breakText(t, maxw); if (n <= 0 || n >= t.length) break; t = t.slice(n); tot += n; out.push(tot); }
      const o = v[1] ? h.objs.get(v[1]) : null;
      if (o) for (let i = 0; i < Math.min(out.length, o.len); i++) h.vm.m32[(o.addr >> 2) + i] = out[i];
      return out.length;
    }
    case 'GFA_GetWordwrapPosition': {
      const maxw = bitsf(v[1]), t = this.s;
      if (this.breakText(t, maxw) >= t.length) return -1;
      const b = this.words(t); let cnt = 0; const want = v[0] | 0;
      for (let k = 1; k < b.length; k++) if (b[k] - b[k - 1] !== 1) { if (want !== -1 && cnt === want) return b[k]; cnt++; }
      return cnt;
    }
    case 'GFA_GetPixels32': case 'GFA_GetPixels16': {
      const o = h.objs.get(this.ibuf), px = this.g.getImageData(0, 0, this.w, this.hh).data, n = this.w * this.hh;
      if (this.bpp === 16) {
        const ck = this.ckey, br = (ck >>> 16) & 255, bg = (ck >>> 8) & 255, bb = ck & 255, m16 = h.vm.m16, base = o.addr >> 1;
        for (let i = 0; i < n; i++) {
          const al = px[4 * i + 3], R = (px[4 * i] * al + br * (255 - al)) / 255 | 0, G = (px[4 * i + 1] * al + bg * (255 - al)) / 255 | 0, B = (px[4 * i + 2] * al + bb * (255 - al)) / 255 | 0;
          m16[base + i] = (R >> 3) << 11 | (G >> 2) << 5 | (B >> 3);
        }
      } else {
        const m32 = h.vm.m32, base = o.addr >> 2;
        for (let i = 0; i < n; i++) {
          const al = px[4 * i + 3];
          // Bitmap.copyPixelsToBuffer on ARGB_8888: premultiplied RGBA bytes
          m32[base + i] = al === 0 ? 0 : (al << 24) | (((px[4 * i + 2] * al + 127) / 255 | 0) << 16) | (((px[4 * i + 1] * al + 127) / 255 | 0) << 8) | ((px[4 * i] * al + 127) / 255 | 0);
        }
      }
      return this.ibuf;
    }
    default: if (h.opts.log) h.opts.log('unhandled font call ' + name); return 0;
  }
};

/* ---------------------------------------------------------------- lifecycle */
const N = 'Java_com_gamevil_nexus2_Natives_';
P.nat = function (n, ...args) {
  this.natDepth++;
  try { return this.vm.call(this.vm.sym[N + n], [this.env, this.cls, ...args]); }
  finally { if (--this.natDepth === 0) this.releaseLocals(); }
};
P.boot = function (displayW, displayH) {
  const vm = this.vm;
  this.gesture = new CustomGesture(this);
  for (const f of vm.initArray) vm.call(f, []);
  vm.call(vm.sym.JNI_OnLoad, [this.jvm, 0]);
  this.nat('NativeResumeClet');                       // Activity.onResume comes before the surface exists
  this.nat('InitializeJNIGlobalRef');
  this.nat('NativeInitWithBufferSize', GW, GH);       // surfaceCreated
  this.nat('NativeInitDeviceInfo', GW, GH);           // surfaceChanged
  this.nat('NativeResize', displayW || GW, displayH || GH);
  this.booted = true;
};
/* one iteration of NexusGLThread: deliver one queued event, render */
P.frame = function () {
  const t = this.now();
  if (this.timers.length) {
    const due = this.timers.filter(x => x.due <= t);
    if (due.length) { this.timers = this.timers.filter(x => x.due > t); for (const d of due) this.nat('NativeAsyncTimerCallBackTimeStemp', d.idx, d.stemp); }
  }
  if (this.events.length) { const e = this.events.shift(); this.clet(e[0], e[1], e[2], e[3]); }
  this.frameBuf = 0; this.drawn = false;
  this.nat('NativeRender');
  return this.frameBuf;
};
/* input from the page (coordinates in game space 800x480) */
P.touch = function (action, x, y) {          // action: 0 down, 1 up, 2 move (MotionEvent)
  x = Math.max(0, Math.min(GW - 1, x)); y = Math.max(0, Math.min(GH - 1, y));
  if (this.useCustomGesture && !this.gestureBuilder) this.gesture.touch(action, x, y);
  const type = action === 0 ? 23 : action === 1 ? 24 : 25;
  this.enqueue(type, x | 0, y | 0, 0);
};
P.key = function (down, code) { this.enqueue(down ? 2 : 3, code, 0, 0); };
/* Orientation sample in Android TYPE_ORIENTATION terms (degrees): azimuth, pitch (-180..180), roll (-90..90).
   Port of p3.e.i() with E()/G(): only applied while the game has the sensor enabled. */
P.orientation = function (az, pitch, roll) {
  const S = this.sensor;
  if (!S.enabled) return;
  S.r = null; S.s = null;
  if (S.calib) { S.a = az; S.b = pitch; S.c = roll; S.j = 0; S.k = 0; S.calib = false; }
  S.l = Math.trunc(pitch); S.m = Math.trunc(roll);
  const G = pitch, H = roll;
  if (S.mode === 0) {
    if (G <= -40 || G >= 0) { if (G < -52 && G > -90) { S.r = 'b'; S.k++; } } else { S.r = 'a'; S.k--; }
    if (H > 3) { S.s = 'c'; S.j--; } else if (H < -3) { S.s = 'd'; S.j++; }
  } else {
    const hi = S.b + 6, lo = S.b - 6;
    if (G <= hi || G >= hi + 45) { if (G < lo && G > lo - 45) { S.r = 'b'; S.k++; } } else { S.r = 'a'; S.k--; }
    if (H > 3) S.s = G <= -90 ? 'd' : 'c'; else if (H < -3) S.s = G <= -90 ? 'c' : 'd';
    if (S.s === 'c') S.j--; else if (S.s === 'd') S.j++;
  }
};
P.back = function () { this.key(true, -16); this.key(false, -16); };
P.enqueue = function (t, a, b, c) {
  // EventQueue(30, clip): drop to queue length like Java (moves are thinned there too)
  if (t === 25) { this.moveCnt = (this.moveCnt || 0) + 1; if (this.moveCnt < (this.moveClip || 1)) return; this.moveCnt = 0; }
  if (this.events.length >= 29) this.events.length = 0;
  this.events.push([t, a, b, c]);
};
/* Natives.handleCletEvent is (int, int, int, int) in old builds and (int, long, long, long) in 1.3.x */
P.clet = function (t, a, b, c) {
  if (this.opts.longEvents) this.nat('handleCletEvent', t, 0, a, a < 0 ? -1 : 0, b, b < 0 ? -1 : 0, c, c < 0 ? -1 : 0);
  else this.nat('handleCletEvent', t, a, b, c);
};
P.textDone = function (text) { this.textInputed = text; this.clet(2, 50, 0, 0); };
P.numberDone = function (text) { this.numberInputed = text; this.clet(2, 51, 0, 0); };
P.pause = function () { this.nat('NativePauseClet'); };
P.resume = function () { this.nat('NativeResumeClet'); };
/* RGB565 frame (800x480) as Uint16Array view, or null */
P.frameView = function () {
  // last uploaded frame (the game skips the upload when nothing changed)
  if (!this.lastFrameBuf || !this.frameFmt) return null;
  const f = this.frameFmt;
  return { w: f.w, h: f.h, fmt: f.fmt, type: f.type, data: this.lastFrameBuf, fresh: !!this.frameBuf };
};

BBGame.GW = GW; BBGame.GH = GH;
return BBGame;
})();

if (typeof module !== 'undefined') module.exports = BBGame;
