/* Second batch of JS replacements (HLE) for libgameDSO.so (Baseball Superstars 2012 1.3.2), aimed at the
   menu / transition / loading stalls measured on 2026-12-15:
   - DrawOP_BLEND16_16(dst, src, w, h, dstPitch, srcPitch, level, colorKey): the screen-transition fade
   Every port follows the compiled ARM code. With opts.verify each call is also run through the original code
   and the whole memory (outside the stack) is compared. */
'use strict';

function installPerfHLE(vm, opts = {}) {
  const m8 = vm.m8, r = vm.r;
  const u16 = a => m8[a] | (m8[a + 1] << 8);
  const u32 = a => (m8[a] | (m8[a + 1] << 8) | (m8[a + 2] << 16) | (m8[a + 3] << 24)) >>> 0;
  const S = n => vm.sym[n];
  const lit = (at, imm) => u32(((at + 4) & ~3) + imm);
  const stats = { verified: {}, mismatches: {}, calls: {} };
  const fns = {};

  // ---------------- DrawOP_BLEND16_16 ----------------
  const fBl = S('_Z17DrawOP_BLEND16_16PtS_iiiiii');
  if (fBl !== undefined) {
    const b = fBl & ~1;
    const MASKS = (lit(b + 0x36, 0x1a8) + b + 0x38 + 4) >>> 0;   // ldr r0,[pc,#0x1a8]; add r0,pc
    const SHIFTS = (lit(b + 0x42, 0x1a0) + b + 0x44 + 4) >>> 0;  // ldr r0,[pc,#0x1a0]; add r0,pc
    fns._Z17DrawOP_BLEND16_16PtS_iiiiii = () => {
      const sp = r[13] >>> 0;
      let dst = r[0] >>> 0, src = r[1] >>> 0;
      const w = r[2] | 0; let h = r[3] | 0;
      const dPitch = u32(sp) | 0, sPitch = u32(sp + 4) | 0, level = u32(sp + 8) | 0, key = u32(sp + 12) >>> 0;
      if (level === 0 || level >= 16) return;
      if (level < 0) throw new Error('DrawOP_BLEND16_16: negative level');
      const l = level - 1;
      if (w < 0 || h < 0) throw new Error('DrawOP_BLEND16_16: negative size');
      if (l === 7) {
        for (; h > 0; h--) {
          let p = dst, q = src;
          for (let i = 0; i < w; i++, p += 2, q += 2) {
            const s = m8[q] | (m8[q + 1] << 8);
            if (s === key) continue;
            const d = m8[p] | (m8[p + 1] << 8);
            const v = ((d & 0xf7de) >>> 1) + ((s & 0xf7de) >>> 1);
            m8[p] = v; m8[p + 1] = v >> 8;
          }
          src = (src + 2 * sPitch) >>> 0; dst = (dst + 2 * dPitch) >>> 0;
        }
        return;
      }
      const mt = MASKS + 16 * l, st = SHIFTS + 8 * l;
      const M = [], SH = [];
      for (let k = 0; k < 8; k++) { M.push(u16(mt + 2 * k)); const s = (m8[st + k] << 24 >> 24) & 255; SH.push(s); }
      const sh = (v, s) => (s >= 32 ? 0 : v >>> s);
      const [m0, m1, m2, m3, m4, m5, m6, m7] = M, [s0, s1, s2, s3, s4, s5, s6, s7] = SH;
      for (; h > 0; h--) {
        let p = dst, q = src;
        for (let i = 0; i < w; i++, p += 2, q += 2) {
          const s = m8[q] | (m8[q + 1] << 8);
          if (s === key) continue;
          const d = m8[p] | (m8[p + 1] << 8);
          const v = sh(m0 & d, s0) + sh(m1 & d, s1) + sh(m2 & d, s2) + sh(m3 & d, s3)
                  + sh(m4 & s, s4) + sh(m5 & s, s5) + sh(m6 & s, s6) + sh(m7 & s, s7);
          m8[p] = v; m8[p + 1] = v >> 8;
        }
        src = (src + 2 * sPitch) >>> 0; dst = (dst + 2 * dPitch) >>> 0;
      }
    };
  }

  // ---------------- CGxFACharCache::findChar / addChar (glyph cache lookups used by every text measure) --------
  // findChar(str, len): key = this->CharToCharUnit(str, len, this->encoding@0x3c) (virtual @0x28), then
  // std::map<uint64, CharUnitInfo*> (pointer @0x38) .find(key). libc++ tree: map+4 = end node (left = root),
  // node: left@0 right@4 parent@8, key (u64) @0x10, value @0x18.  addChar(str, len): findChar (virtual @0x40),
  // and only when missing the original code (which renders the glyph through Java and inserts it).
  const fFind = S('_ZN14CGxFACharCache8findCharEPKci'), fAdd = S('_ZN14CGxFACharCache7addCharEPKci');
  const fC2U = S('_ZN14CGxFACharCache14CharToCharUnitEPKcii');
  if (fFind !== undefined && fAdd !== undefined && fC2U !== undefined) {
    const leadsize = c => (c <= 0x7f ? 1 : (c >> 5) === 6 ? 2 : (c >> 4) === 0xe ? 3 : (c >> 3) === 0x1e ? 4 : 0);
    let kLo = 0, kHi = 0;
    const charKey = (str, len, enc) => {          // CharToCharUnit; returns false if it can't be done in JS
      if (len <= 0) { let n = 0; while (m8[str + n] !== 0) { n++; if (n > 1 << 20) return false; } }
      kLo = 0; kHi = 0;
      if (enc === 0) { kLo = m8[str] >= 0x80 ? u16(str) : m8[str]; }
      else if (enc === 1) { kLo = u16(str); kHi = enc; }
      else if (enc === 2) {
        const n = leadsize(m8[str]); let v = 0, z = false;
        for (let i = 0; i < 4; i++) { if (i < n && !z) { const c = m8[str + i]; if (c === 0) z = true; else v |= c << (8 * i); } }
        if (n > 4) return false;
        kLo = v >>> 0; kHi = enc;
      }
      return true;
    };
    const lookup = (self) => {                    // map find with kLo/kHi; returns value or 0
      const map = u32(self + 0x38), end = (map + 4) >>> 0;
      let n = u32(end), cand = end, guard = 0;
      while (n) {
        if (++guard > 4096) throw new Error('findChar: tree loop');
        const lo = u32(n + 0x10), hi = u32(n + 0x14);
        if (hi < kHi || (hi === kHi && lo < kLo)) n = u32(n + 4);
        else { cand = n; n = u32(n); }
      }
      if (cand === end) return 0;
      const lo = u32(cand + 0x10), hi = u32(cand + 0x14);
      if (kHi < hi || (kHi === hi && kLo < lo)) return 0;
      return u32(cand + 0x18);
    };
    const C2U = fC2U & ~1, FIND = fFind & ~1, ADD = fAdd & ~1;
    const callOrig = (addr, args) => {
      vm.hleAt[addr >> 1] = 0;
      try { return vm.call(addr | 1, args); } finally { vm.hleAt[addr >> 1] = 1; }
    };
    const find = (self, str, len) => {
      const vt = u32(self);
      if ((u32(vt + 0x28) & ~1) !== C2U || !charKey(str, len, u32(self + 0x3c) | 0)) return null;
      return lookup(self);
    };
    fns._ZN14CGxFACharCache8findCharEPKci = () => {
      const self = r[0] >>> 0, str = r[1] >>> 0, len = r[2] | 0;
      const v = find(self, str, len);
      r[0] = v === null ? callOrig(FIND, [self, str, len]) : v;
    };
    fns._ZN14CGxFACharCache7addCharEPKci = () => {
      const self = r[0] >>> 0, str = r[1] >>> 0, len = r[2] | 0;
      const vt = u32(self);
      if ((u32(vt + 0x40) & ~1) === FIND) { const v = find(self, str, len); if (v) { r[0] = v; return; } }
      r[0] = callOrig(ADD, [self, str, len]);
    };
  }

  // ---------------- helpers for calling original code ----------------
  const callO = (name, args) => vm.call(S(name), args);
  const callSelf = (addr, args) => {               // the original body of a function we replaced
    vm.hleAt[addr >> 1] = 0;
    try { return vm.call(addr | 1, args); } finally { vm.hleAt[addr >> 1] = 1; }
  };
  const gotVal = (at, imm) => u32(u32((lit(at, imm) + at + 2 + 4) >>> 0));   // ldr rX,[pc,#imm] @at; add rX,pc @at+2; ldr [rX]; ldr [rX]
  const gotPtr = (at, imm) => u32((lit(at, imm) + at + 2 + 4) >>> 0);        // ... ldr [rX] (one load)

  // ---------------- CEmitter::DrawLine(x0, y0, x1, y1): alpha-blended grey line (rain / weather particles) ------
  const fLine = S('_ZN8CEmitter8DrawLineEiiii');
  if (fLine !== undefined && S('GcxGetMainScreenBuffer') !== undefined) {
    fns._ZN8CEmitter8DrawLineEiiii = () => {
      const self = r[0] >>> 0;
      let x0 = r[1] | 0, y0 = r[2] | 0, x1 = r[3] | 0, y1 = u32(r[13] >>> 0) | 0;
      const sb = callO('GcxGetMainScreenBuffer', []) >>> 0;
      const fb = callO('_ZNK16CGcxScreenBuffer17GetFrameBufferPtrEv', [sb]) >>> 0;
      const sb2 = callO('GcxGetMainScreenBuffer', []) >>> 0;
      const W = callO('_ZNK16CGcxScreenBuffer13GetFrameWidthEv', [sb2]) | 0;
      const sb3 = callO('GcxGetMainScreenBuffer', []) >>> 0;
      const H = callO('_ZNK16CGcxScreenBuffer14GetFrameHeightEv', [sb3]) | 0;
      const col = callO('MC_grpGetPixelFromRGB', [0xc7, 0xc7, 0xc7]) & 0xffff;
      const alpha = m8[self + 0xe] >>> 3, a2 = 32 - alpha;
      const cT = ((Math.imul((col >>> 5) & 0x3f, alpha) & 0xf81f07e0) | ((Math.imul(col & ~0x7e0, alpha) >>> 5) & 0x07e0f81f)) >>> 0;
      const plot = (x, y) => {
        if (x < 0 || x >= W || y < 0 || y >= H) return;
        const a = (fb + 2 * x + 2 * Math.imul(y, W)) >>> 0;
        const d = m8[a] | (m8[a + 1] << 8), D = (d | (d << 16)) >>> 0;
        const dT = ((Math.imul((D & 0xf81f07e0) >>> 5, a2) & 0xf81f07e0) | ((Math.imul(D & 0x07e0f81f, a2) >>> 5) & 0x07e0f81f)) >>> 0;
        const v = (cT + dT) & 0xffff;
        m8[a] = v; m8[a + 1] = v >> 8;
      };
      const adx = (x1 - x0) | 0, ady = (y1 - y0) | 0;
      const dxa = adx > -1 ? adx : (x0 - x1) | 0, dya = ady > -1 ? ady : (y0 - y1) | 0;
      if (dxa > dya) {
        if (0 > x1) { let t = x0; x0 = x1; x1 = t; t = y0; y0 = y1; y1 = t; }   // (sic: compares 0, not x0)
        const sy = y1 > y0 ? 1 : -1;
        const ddx = (x1 - x0) | 0, t = (y1 - y0) | 0, ddy = t > -1 ? t : (y0 - y1) | 0;
        let err = (2 * ddy - ddx) | 0; const i1 = (2 * ddy) | 0, i2 = (2 * (ddy - ddx)) | 0;
        let x = x0, y = y0;
        plot(x, y);
        while (x < x1) { x = (x + 1) | 0; if (err >= 1) { y = (y + sy) | 0; err = (err + i2) | 0; } else err = (err + i1) | 0; plot(x, y); }
      } else {
        if (y0 > y1) { let t = x0; x0 = x1; x1 = t; t = y0; y0 = y1; y1 = t; }
        const sx = x1 > x0 ? 1 : -1;
        const t = (x1 - x0) | 0, ddx = t > -1 ? t : (x0 - x1) | 0, ddy = (y1 - y0) | 0;
        let err = (2 * ddx - ddy) | 0; const i1 = (2 * ddx) | 0, i2 = (2 * (ddx - ddy)) | 0;
        let x = x0, y = y0;
        plot(x, y);
        while (y < y1) { y = (y + 1) | 0; if (err >= 1) { x = (x + sx) | 0; err = (err + i2) | 0; } else err = (err + i1) | 0; plot(x, y); }
      }
      const g = callO('_ZN12CGsSingletonI11CGsGraphicsE10GetInstPtrEv', []) >>> 0;
      callO('_ZN11CGsGraphics8EndAlphaEv', [g]);
    };
  }

  // ---------------- Gcx_MM_Alloc(size): the game's own block allocator --------------------------------
  // The cost is the walk over the block-header lists; the block carving itself (NewPtrSmall / NewPtrMiddle /
  // CreateBlockHeader / FindWorstFitPtr) still runs as original code.
  const fAlloc = S('_Z12Gcx_MM_Allocj');
  if (fAlloc !== undefined) {
    const A = fAlloc & ~1;
    const ok = A === 0x160f58;                                   // the literal offsets below are for 1.3.2
    if (ok) {
      const fSmall = S('_Z11NewPtrSmalliP13_gxTSBlockHdr'), fMid = S('_Z12NewPtrMiddleiP13_gxTSBlockHdr');
      const fCreate = S('_Z17CreateBlockHeaderjj'), fWorst = S('_Z15FindWorstFitPtrii');
      fns._Z12Gcx_MM_Allocj = () => {
        allocSeq++;
        const sz = ((r[0] + 3) & ~3) >>> 0;
        if (!gotVal(0x160f74, 0x218) || !gotVal(0x160f80, 0x210)) { r[0] = 0; return; }
        if (sz <= 3) { r[0] = 0; return; }
        const T = gotPtr(0x160fb4, 0x1e0);
        let cls = 0, csz = 0;
        for (let i = 0; i <= 12; i++) {
          const e = (T + 12 * i) >>> 0;
          if (u32(e) >= sz) continue;
          if (u32(e + 4) < sz) continue;
          cls = i; const z = u32(e + 8); csz = z ? z : sz; break;
        }
        if (!cls || !csz) { r[0] = 0; return; }
        const walk = (headAt, headImm, lowAt, lowImm, need, fn) => {
          let p = gotVal(headAt, headImm);
          for (let guard = 0; ; guard++) {
            if (guard > 1e7) throw new Error('Gcx_MM_Alloc: list loop');
            if (p < gotVal(lowAt, lowImm)) return 0;
            const h = u32(p + 0x10);
            if (cls === (h >>> 28) && (h & 0x0fffffff) >>> 0 >= ((sz + need) >>> 0)) {
              const v = vm.call(fn, [sz, p]) >>> 0;
              if (v) return v;
            }
            p = u32(p + 8);
            if (!p) return 0;
          }
        };
        if (cls - 1 >>> 0 < 3) { const v = walk(0x16104a, 0x15c, 0x161058, 0x150, 4, fSmall); if (v) { r[0] = v; return; } }
        else if (cls - 4 >>> 0 < 7) { const v = walk(0x1610b0, 0xfc, 0x1610be, 0xf4, 8, fMid); if (v) { r[0] = v; return; } }
        const h = vm.call(fCreate, [cls, csz]) >>> 0;
        if (!h) { r[0] = vm.call(fWorst, [cls, sz]); return; }
        if (cls - 1 >>> 0 < 3) r[0] = vm.call(fSmall, [sz, h]);
        else if (cls - 4 >>> 0 < 7) r[0] = vm.call(fMid, [sz, h]);
        else if (cls - 11 >>> 0 < 2) {
          const hv = u32(h + 0x10), nv = ((hv & 0xf0000000) | (((hv - sz) >>> 0) & 0x0fffffff)) >>> 0;
          m8[h + 0x10] = nv; m8[h + 0x11] = nv >> 8; m8[h + 0x12] = nv >> 16; m8[h + 0x13] = nv >>> 24;
          r[0] = u32(h);
        } else r[0] = 0;
      };
    }
  }

  // ---------------- Gcx_MM_Free(ptr): find the block header that holds ptr (list walk), then the original ------
  const fFree = S('_Z11Gcx_MM_FreePv');
  if (fFree !== undefined && (fFree & ~1) === 0x1611b8) {
    const fDS = S('_Z11DelPtrSmallPvP13_gxTSBlockHdr'), fDM = S('_Z12DelPtrMiddlePvP13_gxTSBlockHdr'), fDB = S('_Z18DestroyBlockHeaderP13_gxTSBlockHdr');
    fns._Z11Gcx_MM_FreePv = () => {
      const ptr = r[0] >>> 0;
      if (!gotVal(0x1611c4, 0xb4) || !gotVal(0x1611d0, 0xac)) return;
      let p = gotVal(0x1611de, 0xa4);
      for (let guard = 0; ; guard++) {
        if (guard > 1e7) throw new Error('Gcx_MM_Free: list loop');
        if (p < gotVal(0x1611ec, 0x98)) return;
        const start = u32(p), end = (start + u32(p + 0xc)) >>> 0;
        if (ptr >= start && ptr < end) {
          const cls = u32(p + 0x10) >>> 28;
          if (cls - 1 >>> 0 < 3) vm.call(fDS, [ptr, p]);
          else if (cls - 4 >>> 0 < 7) vm.call(fDM, [ptr, p]);
          else if (cls - 11 >>> 0 < 2) vm.call(fDB, [p]);
          return;
        }
        p = u32(p + 8);
        if (!p) return;
      }
    };
  }

  // ---------------- CGxFACharCache::measureString(str, len, maxW, int* w, int* h): memoised ----------------
  // The result depends on the string, the arguments and the glyph metrics in the cache. Any call that can change
  // the font or empty the cache bumps 'gen'; a cached result is only used while gen is unchanged, and only results
  // of runs that allocated nothing are kept (so a replay changes no memory except the two outputs).
  const fMeas = S('_ZN14CGxFACharCache13measureStringEPKciiPiS2_');
  let gen = 0, allocSeq = 0;
  stats.memo = { hit: 0, miss: 0, kept: 0, gen: 0 };
  if (fMeas !== undefined && (fMeas & ~1) === 0x15c4f4 && fns._Z12Gcx_MM_Allocj) {
    const MEAS = fMeas & ~1;
    const guardVal = () => gotVal(0x15c796, 0x24);            // what the original leaves in r0
    const fScrCX = S('GxFont_GetScreenCX');
    const memo = new Map();
    const SENT = 0x7ead1e57;
    const wr32 = (a, v) => { m8[a] = v; m8[a + 1] = v >> 8; m8[a + 2] = v >> 16; m8[a + 3] = v >>> 24; };
    fns._ZN14CGxFACharCache13measureStringEPKciiPiS2_ = () => {
      const self = r[0] >>> 0, str = r[1] >>> 0, len = r[2] | 0, maxW = r[3] | 0;
      const sp = r[13] >>> 0, pW = u32(sp), pH = u32(sp + 4);
      let n = 0; while (m8[str + n] !== 0 && n < 4096) n++;
      let key = null;
      if (n < 4096 && len !== 0) {
        let t = '';
        for (let i = 0; i < n; i++) t += String.fromCharCode(m8[str + i]);
        const scx = maxW <= 0 && fScrCX !== undefined ? vm.call(fScrCX, []) | 0 : 0;
        key = self + ',' + len + ',' + maxW + ',' + scx + ',' + (pW ? 1 : 0) + (pH ? 1 : 0) + ',' + u32(self + 0x3c) + ',' + u32(self) + ':' + t;
        const e = memo.get(key);
        if (e && e.gen === gen && opts.memoVerify) {
          const a0 = allocSeq;
          const r0 = callSelf(MEAS, [self, str, len, maxW, pW, pH]) >>> 0;
          const bad = (pW && e.w !== null && u32(pW) !== e.w) || (pH && e.h !== null && u32(pH) !== e.h) || r0 !== e.r0 || allocSeq !== a0;
          stats.memo.verified = (stats.memo.verified || 0) + 1;
          if (bad) { stats.memo.bad = (stats.memo.bad || 0) + 1; if (opts.log) opts.log('memo mismatch ' + key); }
          r[0] = r0; return;
        }
        if (e && e.gen === gen) {
          stats.memo.hit++;
          if (pW && e.w !== null) wr32(pW, e.w);
          if (pH && e.h !== null) wr32(pH, e.h);
          r[0] = e.r0; return;
        }
      }
      stats.memo.miss++;
      const g0 = gen, a0 = allocSeq;
      const oW = pW ? u32(pW) : 0, oH = pH ? u32(pH) : 0;
      if (pW) wr32(pW, SENT); if (pH && pH !== pW) wr32(pH, SENT);
      const r0 = callSelf(MEAS, [self, str, len, maxW, pW, pH]) >>> 0;
      let w = null, h = null, okW = true, okH = true;
      if (pW) { w = u32(pW); if (w === SENT) { wr32(pW, oW); w = null; okW = false; } }
      if (pH && pH !== pW) { h = u32(pH); if (h === SENT) { wr32(pH, oH); h = null; okH = false; } }
      if (pH && pH === pW) { h = u32(pH); if (h === SENT) { wr32(pH, oH); okH = false; } w = null; }
      r[0] = r0;
      if (key !== null && gen === g0 && allocSeq === a0 && okW && okH && pW !== pH && r0 === guardVal()) {
        if (memo.size > 20000) memo.clear();
        memo.set(key, { gen, w, h, r0 }); stats.memo.kept++;
      }
    };
    // calls that can change the font, the encoding or the cache contents (other than adding glyphs)
    for (const nm of ['_ZN14CGxFACharCache5clearEv', '_ZN14CGxFACharCache7setFontEPKci', '_ZN14CGxFACharCache11setFontSizeEi',
      '_ZN14CGxFACharCache7addFontEPKcii', '_ZN14CGxFACharCache11setEncodingEi', '_ZN14CGxFACharCache7RestoreEv',
      '_ZN14CGxFACharCache8SetBFontEP8CGxBFont', '_ZN14CGxFACharCache21addNewCharCacheBufferEv', '_ZN14CGxFACharCache14createInstanceEv',
      '_ZN14CGxFACharCache14deleteInstanceEv', '_ZN14CGxFACharCacheC2Ev', '_ZN14CGxFACharCacheD2Ev', '_ZN14CGxFACharCacheD0Ev',
      '_ZN14CGxFACharCache14DrawQueueCharsEb']) {
      const a = S(nm); if (a === undefined) continue;
      const A = a & ~1;
      const cheap = nm === '_ZN14CGxFACharCache8SetBFontEP8CGxBFont' || nm === '_ZN14CGxFACharCache11setEncodingEi';
      fns[nm] = () => {
        const args = vm.args(4), self = args[0] >>> 0;
        const before = cheap ? m8.slice(self, self + 0x44) : null;
        r[0] = callSelf(A, args); r[1] = vm.ret1;
        if (cheap) { let same = true; for (let i = 0; i < 0x44; i++) if (m8[self + i] !== before[i]) { same = false; break; } if (same) return; }
        gen++; stats.memo.gen++;
      };
    }
  }

  // ---------------- compiler-rt division helpers (ARM code without symbols in 1.3.2) ----------------------
  // __aeabi_idiv / uidiv / idivmod / uidivmod / ldivmod / uldivmod. A zero divisor runs the original code
  // (its result there depends on stale stack contents).
  const RT = { idiv: 0x378730, uidiv: 0x37875c, idivmod: 0x378bf0, uidivmod: 0x3791a4, ldivmod: 0x378e34, uldivmod: 0x3791c0 };
  const rtOk = u32(0x37875c) === 0xe3510001 && u32(0x378e34) === 0xe92d4040 && u32(0x3791c0) === 0xe92d4040 && u32(0x3791a4) === 0xe52de004;
  const rtFns = {};
  if (rtOk) {
    const orig = () => vm.FALL;                     // run the original code in place
    rtFns.uidiv = () => { const b = r[1] >>> 0; if (!b) return orig(); r[0] = Math.floor((r[0] >>> 0) / b); };
    rtFns.idiv = () => { const b = r[1] | 0; if (!b) return orig(); r[0] = Math.trunc((r[0] | 0) / b) | 0; };
    rtFns.uidivmod = () => { const a = r[0] >>> 0, b = r[1] >>> 0; if (!b) return orig(); r[0] = Math.floor(a / b); r[1] = a % b; };
    rtFns.idivmod = () => { const a = r[0] | 0, b = r[1] | 0; if (!b) return orig(); r[0] = Math.trunc(a / b) | 0; r[1] = (a % b) | 0; };
    const B32 = 0x100000000;
    const split = (v, signed) => { const u = BigInt.asUintN(64, v); r[0] = Number(u & 0xffffffffn); r[1] = Number(u >> 32n); };
    rtFns.uldivmod = () => {
      const nl = r[0] >>> 0, nh = r[1] >>> 0, dl = r[2] >>> 0, dh = r[3] >>> 0;
      if (!dl && !dh) return orig();
      if (!nh && !dh) { r[0] = Math.floor(nl / dl); r[1] = 0; r[2] = nl % dl; r[3] = 0; return; }
      const n = (BigInt(nh) << 32n) | BigInt(nl), d = (BigInt(dh) << 32n) | BigInt(dl);
      const q = n / d, m = n % d;
      r[0] = Number(q & 0xffffffffn); r[1] = Number(q >> 32n); r[2] = Number(m & 0xffffffffn); r[3] = Number(m >> 32n);
    };
    rtFns.ldivmod = () => {
      const nl = r[0] >>> 0, nh = r[1] | 0, dl = r[2] >>> 0, dh = r[3] | 0;
      if (!dl && !dh) return orig();
      // both values fit in 32-bit signed: plain numbers
      if ((nh === 0 && nl < 0x80000000) || (nh === -1 && nl >= 0x80000000)) {
        if ((dh === 0 && dl < 0x80000000) || (dh === -1 && dl >= 0x80000000)) {
          const a = nl | 0, b = dl | 0;
          if (!(a === -0x80000000 && b === -1)) {
            const q = Math.trunc(a / b), m = a % b;
            r[0] = q | 0; r[1] = q < 0 ? -1 : 0; r[2] = m | 0; r[3] = m < 0 ? -1 : 0; return;
          }
        }
      }
      const n = BigInt.asIntN(64, (BigInt(nh >>> 0) << 32n) | BigInt(nl)), d = BigInt.asIntN(64, (BigInt(dh >>> 0) << 32n) | BigInt(dl));
      const q = BigInt.asUintN(64, n / d), m = BigInt.asUintN(64, n % d);
      r[0] = Number(q & 0xffffffffn); r[1] = Number(q >> 32n); r[2] = Number(m & 0xffffffffn); r[3] = Number(m >> 32n);
    };
    for (const [k, f] of Object.entries(rtFns)) fns['rt:' + k] = f;
  }

  // ---------------- CLMath::Sqrt(n) = CL_NewtonRaphsonMethod(CL_SquareFn, CL_SquareDiff, n, 0xffff) - 1 ------
  // x' = x - (x*x - n) / (2x) with 32-bit wrap-around and an unsigned division (x / 0 = 0), until x is 0 or stable.
  const fSqrt = S('_ZN6CLMath4SqrtEj');
  if (fSqrt !== undefined && (fSqrt & ~1) === 0x221a24 && (gotPtr(0x221a2e, 0x18) & ~1) === (S('_Z11CL_SquareFni') & ~1)
      && (gotPtr(0x221a34, 0x14) & ~1) === (S('_Z13CL_SquareDiffi') & ~1) && u32(0x221a3e) !== 0) {
    fns._ZN6CLMath4SqrtEj = () => {
      const n = r[0] | 0;
      let prev = 0xfffe, x = 0xffff, fx = Math.imul(x, x), guard = 0;
      while (x !== 0 && x !== prev) {
        if (++guard > 1e6) throw new Error('CLMath::Sqrt does not converge for ' + n);
        prev = x;
        const d = (x << 1) >>> 0, num = (fx - n) >>> 0;
        const q = d === 0 ? 0 : Math.floor(num / d);
        x = (x - q) | 0;
        fx = Math.imul(x, x);
      }
      r[0] = (x - 1) | 0;
    };
  }

  // ---------------- CCLDefenderAIMain::UpdatePriority(): orders the 9 fielders for 6 criteria ----------------
  // D[i] = CCLDefenseStatic::GetDefender(i); for each criterion k: the game's restart-on-swap ordering by the int
  // at D + k*0x34 + 0x48 (larger first), then D[m] + k*0x34 + 0x54 = rank m.
  const fPrio = S('_ZN17CCLDefenderAIMain14UpdatePriorityEv'), fGetDef = S('_ZN16CCLDefenseStatic11GetDefenderEi');
  if (fPrio !== undefined && fGetDef !== undefined && (fPrio & ~1) === 0x1f8538) {
    const i32 = a => u32(a) | 0;
    const w32 = (a, v) => { m8[a] = v; m8[a + 1] = v >> 8; m8[a + 2] = v >> 16; m8[a + 3] = v >>> 24; };
    fns._ZN17CCLDefenderAIMain14UpdatePriorityEv = () => {
      const D = [];
      for (let i = 0; i <= 8; i++) D.push(vm.call(fGetDef, [i]) >>> 0);
      for (let k = 0; k <= 5; k++) {
        const off = k * 0x34;
        for (let i = 0; i <= 8; i++) {
          for (let j = 0; j <= 8; j++) {
            if (i === j) continue;
            if (i32((D[i] + off + 0x48) >>> 0) < i32((D[j] + off + 0x48) >>> 0)) { const t = D[i]; D[i] = D[j]; D[j] = t; j = -1; }
          }
        }
        for (let m = 0; m <= 8; m++) w32((D[m] + off + 0x54) >>> 0, m);
      }
      r[0] = gotVal(0x1f8648, 0x18);
    };
  }

  // ---------------- CGxZeroEffectPZD::DoEffect_FLIP_LR_16(zero, -, -, mpl, -, -): mirrors a 16-bit RLE image ----
  // in place, row by row, using the work buffer mpl->buf (u16 nodes: size, link, data...) and reversing the alpha
  // plane of each row. Error paths print through MC_knlPrintk like the original and return 0.
  const fFlip16 = S('_ZN16CGxZeroEffectPZD19DoEffect_FLIP_LR_16EP10CGxPZxZerot13tagEffectTypeP6CGxMPLPsS5_');
  const fGetCI = S('_ZN10CGxPZxZero14GetCompressImgEv'), fPrintk = S('MC_knlPrintk');
  if (fFlip16 !== undefined && (fFlip16 & ~1) === 0x1bf948 && fGetCI !== undefined && fPrintk !== undefined) {
    const FMT = [[0x1bfb40, 0x1b4], [0x1bfbb8, 0x140], [0x1bfc22, 0xdc], [0x1bfcaa, 0x58]].map(([at, imm]) => (lit(at, imm) + at + 2 + 4) >>> 0);
    const w16 = (a, v) => { m8[a] = v; m8[a + 1] = v >> 8; };
    const i32 = a => u32(a) | 0;
    fns._ZN16CGxZeroEffectPZD19DoEffect_FLIP_LR_16EP10CGxPZxZerot13tagEffectTypeP6CGxMPLPsS5_ = () => {
      const zero = r[0] >>> 0, M = r[3] >>> 0;
      let p = vm.call(fGetCI, [zero]) >>> 0;
      const buf = u32(M);
      let idx = 1;
      const h = u16(p);
      r[0] = 0;
      if (h !== 0xfffc && h !== 0xfff9) return;
      p = (p + 2) >>> 0;
      let alphaBase = 0, alen = 0, apos = 0;
      if (h === 0xfff9) {
        const c = vm.call(fGetCI, [zero]) >>> 0;
        alphaBase = (c + u32(c + 2)) >>> 0;
        p = (p + 8) >>> 0;
      }
      apos = alphaBase;
      let out = p;
      const fail = (k, a) => { vm.call(fPrintk, [FMT[k], a | 0, i32(M + 4)]); r[0] = 0; };
      for (let guard = 0; ; guard++) {
        if (guard > 1e8) throw new Error('DoEffect_FLIP_LR_16: runaway');
        const c = u16(p);
        if (c === 0xffff) { w16(out, c); out = (out + 2) >>> 0; break; }
        p = (p + 2) >>> 0;
        if (c === 0xfffe) {
          do {
            const e = (buf + idx * 2) >>> 0;
            const n = u16(e);
            idx = u16(e + 2);
            m8.copyWithin(out, e + 4, e + 4 + n * 2);
            out = (out + n * 2) >>> 0;
          } while (idx !== 0x7fff);
          idx = 1;
          const b2 = u32(M), len = u32(M + 4);
          m8.fill(0, b2, b2 + len);
          w16(out, c); out = (out + 2) >>> 0;
          if (alphaBase !== 0 && alen >= 1) {
            const half = alen >> 1;
            for (let i = 0; i < half; i++) {
              const a = (apos + i) >>> 0, b = (apos + alen - i - 1) >>> 0;
              const t = m8[a]; m8[a] = m8[b]; m8[b] = t;
            }
            apos = (apos + alen) >>> 0; alen = 0;
          }
          continue;
        }
        if (idx >= i32(M + 4)) { fail(0, idx + 1); return; }
        if (idx <= 0) idx = 1;
        let e = (buf + idx * 2) >>> 0;
        let n = u16(e);
        const nxt = u16(e + 2);
        let cur = idx & 0xffff;
        if (nxt === 0) cur = 0x7fff;
        else idx = (idx + n + 2) | 0;
        if (idx >= i32(M + 4)) { fail(1, idx + 1); return; }
        e = (buf + idx * 2) >>> 0;
        w16(e, 1); w16(e + 2, cur); w16(e + 4, c);
        if (c >= 0xc000) {
          n = (u16(e) + 1) & 0xffff;
          if (idx + n + 2 >= i32(M + 4)) { fail(2, idx + n + 3); return; }
          w16(e, n);
          w16(e + 6, u16(p)); p = (p + 2) >>> 0;
          alen = (alen + (c & 0x3fff)) | 0;
        } else if (c >= 0x8000) {
          let c2 = c & 0x7fff;
          n = (u16(e) + c2) & 0xffff;
          alen = (alen + c2) | 0;
          if (idx + n + 2 >= i32(M + 4)) { fail(3, idx + n + 3); return; }
          w16(e, n);
          while (c2 !== 0) { c2 = (c2 - 1) & 0xffff; w16(e + 6 + c2 * 2, u16(p)); p = (p + 2) >>> 0; }
        }
      }
      r[0] = 0;
    };
  }


  // ---------------- CGxStream memory streams (tiny but called thousands of times while player art loads) -------
  // handle p: [p+0] = base, [p+4] = position, [p+8] = size. this: [this+0] = handle, [this+4] = stream type.
  const w32 = (a, v) => { m8[a] = v; m8[a + 1] = v >>> 8; m8[a + 2] = v >>> 16; m8[a + 3] = v >>> 24; };
  const fGMB = S('_ZN9CGxStream15GetMemoryBufferEj'), fRM = S('_ZN9CGxStream7ReadMemEPvS0_j'), fSM = S('_ZN9CGxStream7SeekMemEPvli');
  if (fGMB !== undefined && (fGMB & ~1) === 0x1bd8d8 && u16(0x1bd8e4) === 0xf1b0) {
    fns._ZN9CGxStream15GetMemoryBufferEj = () => {
      const t = r[0] >>> 0, n = r[1] >>> 0;
      if (u32(t + 4) !== 0x10000000) { r[0] = 0; return; }
      const p = u32(t);
      if (p === 0) { r[0] = 0; return; }
      const pos = u32(p + 4);
      w32(p + 4, (pos + n) >>> 0);
      r[0] = (u32(p) + pos) >>> 0;
    };
  }
  if (fRM !== undefined && (fRM & ~1) === 0x1bd598 && u16(0x1bd5e4) === 0xf1bc) {
    fns._ZN9CGxStream7ReadMemEPvS0_j = () => {
      const p = r[0] >>> 0, dst = r[1] >>> 0, n = r[2] >>> 0;
      const pos = u32(p + 4);
      if (((pos + n) >>> 0) > u32(p + 8)) { r[0] = 0; return; }
      const src = (u32(p) + pos) >>> 0;
      if (n) m8.copyWithin(dst, src, src + n);
      w32(p + 4, (pos + n) >>> 0);
      r[0] = n;
    };
  }
  if (fSM !== undefined && (fSM & ~1) === 0x1bd664 && u16(0x1bd6a2) === 0xf06f) {
    fns._ZN9CGxStream7SeekMemEPvli = () => {
      const p = r[0] >>> 0, wh = r[1] | 0, off = r[2] | 0;
      const size = u32(p + 8);
      if (wh === 0 && off >= 0 && size > (off >>> 0)) { w32(p + 4, off); r[0] = 0; return; }
      if (wh === 2 && size !== 0x0fffffff && off <= -1 && size > ((-off) >>> 0)) { w32(p + 4, (size + off) >>> 0); r[0] = 0; return; }
      if (wh === 1) {
        const pos = u32(p + 4);
        if (off === 0) { r[0] = pos; return; }
        const t = (pos + off) | 0;
        if (t >= 0 && size > (t >>> 0)) { w32(p + 4, t >>> 0); r[0] = 0; return; }
      }
      r[0] = 1;
    };
  }

  // ---------------- install (optionally with whole-memory verification) ----------------
  const RET = { _ZN9CGxStream15GetMemoryBufferEj: 1, _ZN9CGxStream7ReadMemEPvS0_j: 1, _ZN9CGxStream7SeekMemEPvli: 1, _ZN16CGxZeroEffectPZD19DoEffect_FLIP_LR_16EP10CGxPZxZerot13tagEffectTypeP6CGxMPLPsS5_: 1, _Z12Gcx_MM_Allocj: 1, _ZN14CGxFACharCache8findCharEPKci: 1, _ZN14CGxFACharCache7addCharEPKci: 1 };
  const stackLo = vm.stackTop - (2 << 20);
  // REGION[name](args) -> [start, length] of the memory the function may write (others are compared fully)
  const REGION = {
    _ZN9CGxStream15GetMemoryBufferEj: a => { const p = u32(a[0] >>> 0); return [p, 12]; },
    _ZN9CGxStream7SeekMemEPvli: a => [a[0] >>> 0, 12],
    _ZN9CGxStream7ReadMemEPvS0_j: a => { const p = a[0] >>> 0, d = a[1] >>> 0, n = a[2] >>> 0; const lo = Math.min(p, d), hi = Math.max(p + 12, d + n); return hi - lo < (1 << 22) ? [lo, hi - lo] : [d, n]; },
    _ZN14CGxFACharCache8findCharEPKci: () => [0, 0],
    _ZN14CGxFACharCache7addCharEPKci: () => [0, 0],
    _Z17DrawOP_BLEND16_16PtS_iiiiii: a => { const h = a[3] | 0, w = a[2] | 0, dp = a[4] | 0; return h > 0 && w > 0 ? [a[0] >>> 0, 2 * ((h - 1) * dp + w)] : [a[0] >>> 0, 0]; },
  };
  const EXTRA = { _ZN9CGxStream7ReadMemEPvS0_j: a => [a[0] >>> 0, 12] };
  const verifyWrap = (name, addr, hle, nargs) => () => {
    const regs = r.slice(), args = vm.args(nargs);
    const reg = REGION[name] ? REGION[name](args) : null;
    let lo = 0, hi = m8.length;
    if (reg) { lo = Math.max(0, Math.min(reg[0], reg[0] + reg[1])); hi = Math.min(m8.length, Math.max(reg[0], reg[0] + reg[1])); }
    const before = m8.slice(lo, hi);
    const ex = EXTRA[name] ? EXTRA[name](args) : null, exB = ex && m8.slice(ex[0], ex[0] + ex[1]);
    hle();
    const afterH = m8.slice(lo, hi), rH = r[0], exH = ex && m8.slice(ex[0], ex[0] + ex[1]);
    m8.set(before, lo); if (ex) m8.set(exB, ex[0]); r.set(regs);
    vm.hleAt[addr >> 1] = 0;
    let rO;
    try { rO = vm.call(addr | 1, args); } finally { vm.hleAt[addr >> 1] = 1; }
    let bad = 0, first = -1;
    for (let i = lo; i < hi; i++) {
      if (!reg && i >= stackLo && i < vm.stubBase) continue;
      if (m8[i] !== afterH[i - lo]) { if (first < 0) first = i; bad++; }
    }
    if (ex) for (let i = 0; i < ex[1]; i++) if (m8[ex[0] + i] !== exH[i]) { if (first < 0) first = ex[0] + i; bad++; }
    stats.verified[name] = (stats.verified[name] || 0) + 1;
    if (bad || ((opts.checkRet || RET[name]) && (rO | 0) !== (rH | 0))) {
      stats.mismatches[name] = (stats.mismatches[name] || 0) + 1;
      if (opts.log) opts.log('sp=0x' + (regs[13] >>> 0).toString(16) + ' a=' + args.map(x => (x >>> 0).toString(16)) + ' ' + name + ' mismatch bytes=' + bad + ' first=0x' + (first >>> 0).toString(16) + ' ret ' + rO + '/' + rH);
    }
    r.set(regs); r[0] = rO;
  };
  const NARGS = { _ZN9CGxStream15GetMemoryBufferEj: 2, _ZN9CGxStream7ReadMemEPvS0_j: 3, _ZN9CGxStream7SeekMemEPvli: 3, _ZN16CGxZeroEffectPZD19DoEffect_FLIP_LR_16EP10CGxPZxZerot13tagEffectTypeP6CGxMPLPsS5_: 6, _ZN8CEmitter8DrawLineEiiii: 5, _Z12Gcx_MM_Allocj: 1, _Z17DrawOP_BLEND16_16PtS_iiiiii: 8, _ZN14CGxFACharCache8findCharEPKci: 3, _ZN14CGxFACharCache7addCharEPKci: 3 };
  for (const [name, f] of Object.entries(fns)) {
    if (opts.only && !opts.only.test(name)) continue;
    const a = name.startsWith('rt:') ? RT[name.slice(3)] : S(name); if (a === undefined) continue;
    const addr = a & ~1;
    const counted = () => { stats.calls[name] = (stats.calls[name] || 0) + 1; return f(); };
    vm.setHLE(addr, opts.verify && !name.startsWith('rt:') ? verifyWrap(name, addr, f, NARGS[name] || 8) : counted);
  }
  stats.installed = Object.keys(fns).length;
  return stats;
}

if (typeof module !== 'undefined') module.exports = { installPerfHLE };
if (typeof window !== 'undefined') window.installPerfHLE = installPerfHLE;
