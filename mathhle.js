/* JS replacements (HLE) for the heaviest non-drawing routines of libgameDSO.so (Baseball Superstars 2012 1.3.2):
   - zlib uncompress()  -> fflate (falls back to the original code on any irregularity)
   - GsSin65535 / GsCos65535 / GsArcTan / GsArcTan10000 / FastSqrt / ImageMod (game math, table-exact ports)
   - CBBGScreenMng::ScreenZoomBlur (the radial blur drawn while a game loads; ~1e9 instructions interpreted)
   Each port follows the compiled ARM code; test_math.js compares them with the original on random inputs. */
'use strict';

function installMathHLE(vm, opts = {}) {
  const m8 = vm.m8, r = vm.r;
  const FF = opts.fflate || (typeof fflate !== 'undefined' ? fflate : null);
  const u16 = a => m8[a] | (m8[a + 1] << 8);
  const u32 = a => (m8[a] | (m8[a + 1] << 8) | (m8[a + 2] << 16) | (m8[a + 3] << 24)) >>> 0;
  const S = n => vm.sym[n];
  const lit = (at, imm) => u32(((at + 4) & ~3) + imm);          // Thumb ldr rX,[pc,#imm] at 'at'
  const stats = { uncompress: 0, uncompressFallback: 0, zoomBlur: 0 };
  const idiv = (a, b) => (b === 0 ? 0 : (a / b) | 0);

  // ---- tables (pc-relative literals inside the functions) ----
  const fSin = S('_Z10GsSin65535i'), fAt = S('_Z13GsArcTan10000i');
  const SIN = fSin !== undefined ? (lit((fSin & ~1) + 0x5e, 0x18) + (fSin & ~1) + 0x60 + 4) >>> 0 : 0;   // ldr r0,[pc,#0x18] @+0x5e; add r0,pc @+0x60
  const ATAN = fAt !== undefined ? (lit((fAt & ~1) + 0x4c, 0x28) + (fAt & ~1) + 0x4e + 4) >>> 0 : 0;    // ldr r1,[pc,#0x28] @+0x4c; add r1,pc @+0x4e

  const gsSin = (a) => {
    a |= 0;
    for (let guard = 0; guard < 64; guard++) {
      if (a < 0) { a = (a + 360) | 0; continue; }
      if (a >= 181) return -gsSin(a - 180) | 0;
      if (a >= 91) { a = 180 - a; continue; }
      if (a === 90) return 0x10000;
      return u16(SIN + 2 * a);
    }
    return gsSinSlow(a);
  };
  const gsSinSlow = (a) => { while (a < 0) a = (a + 360) | 0; return gsSin(a); };
  const gsCos = (a) => gsSin((90 - a) | 0);
  const gsArcTan10000 = (v) => {
    v |= 0;
    if (v < 0) v = -v | 0;                                    // (INT_MIN would recurse forever in the original)
    let lo = 0, hi = 89, mid = -1;
    for (;;) {
      const prev = mid; mid = (lo + hi) >> 1;
      if (mid === prev) return mid;
      if (v >= (u32(ATAN + 4 * mid) | 0)) lo = mid; else hi = mid;
    }
  };
  const gsArcTan = (x, y) => {
    x |= 0; y |= 0;
    let a = 0;
    if (x === 0 && y === 0) a = 0;
    else if (x === 0) a = 90;
    else { let q = idiv(Math.imul(y, 10000), x); if (q < 0) q = -q | 0; a = gsArcTan10000(q); }
    if (y >= 0) { if (x < 0) a = 180 - a; }
    else { if (x >= 0) a = 360 - a; else a = a + 180; }
    return a | 0;
  };
  const fastSqrt = (n) => {
    n >>>= 0; let b = 0x40000000, res = 0;
    for (let i = 0; i < 16; i++) {
      const t = (b + res) >>> 0; res >>>= 1;
      if (t <= n) { n = (n - t) >>> 0; res = (res | b) >>> 0; }
      b >>>= 2;
    }
    return res >>> 0;
  };
  const imageMod = (a, m) => { a |= 0; m |= 0; let v = (a - Math.imul(idiv(a, m), m)) | 0; return v < 0 ? (v + m) | 0 : v; };

  const fns = {};
  if (SIN) {
    fns._Z10GsSin65535i = () => { r[0] = gsSin(r[0]); };
    fns._Z10GsCos65535i = () => { r[0] = gsCos(r[0]); };
  }
  if (ATAN) {
    fns._Z13GsArcTan10000i = () => { r[0] = gsArcTan10000(r[0]); };
    fns._Z8GsArcTanii = () => { r[0] = gsArcTan(r[0], r[1]); };
  }
  fns._Z8FastSqrtj = () => { r[0] = fastSqrt(r[0]); };
  fns._Z8ImageModii = () => { r[0] = imageMod(r[0], r[1]); };

  // ---- zlib uncompress(dest, destLen*, src, srcLen) ----
  const fUnc = S('_Z10uncompressPhPjS_j');
  if (FF && fUnc !== undefined) {
    fns._Z10uncompressPhPjS_j = () => {
      const dst = r[0] >>> 0, plen = r[1] >>> 0, src = r[2] >>> 0, slen = r[3] >>> 0;
      const cap = u32(plen);
      let out = null;
      try { out = FF.unzlibSync(m8.subarray(src, src + slen)); } catch (e) { out = null; }
      if (out && out.length <= cap && opts.verify) {        // compare with the game's own zlib
        const a = fUnc & ~1; vm.hleAt[a >> 1] = 0; let rr;
        try { rr = vm.call(fUnc, [dst, plen, src, slen]) | 0; } finally { vm.hleAt[a >> 1] = 1; }
        let same = rr === 0 && u32(plen) === out.length;
        for (let i = 0; same && i < out.length; i++) if (m8[dst + i] !== out[i]) same = false;
        stats.verified = (stats.verified || 0) + 1; if (!same) stats.mismatch = (stats.mismatch || 0) + 1;
        m8[plen] = cap; m8[plen + 1] = cap >> 8; m8[plen + 2] = cap >> 16; m8[plen + 3] = cap >> 24;
      }
      if (out && out.length <= cap) {
        m8.set(out, dst);
        const n = out.length; m8[plen] = n; m8[plen + 1] = n >> 8; m8[plen + 2] = n >> 16; m8[plen + 3] = n >> 24;
        r[0] = 0; stats.uncompress++; return;
      }
      stats.uncompressFallback++;                              // let the game's own zlib report the error
      const a = fUnc & ~1; vm.hleAt[a >> 1] = 0;
      try { r[0] = vm.call(fUnc, [dst, plen, src, slen]); } finally { vm.hleAt[a >> 1] = 1; }
    };
  }

  // ---- CBBGScreenMng::ScreenZoomBlur(int cx, int cy) ----
  const fZoom = S('_ZN13CBBGScreenMng14ScreenZoomBlurEii');
  const need = ['GcxGetMainScreenBuffer', '_ZNK16CGcxScreenBuffer17GetFrameBufferPtrEv', '_ZN16CGcxScreenBuffer20GetAnnunciatorHeightEv',
    '_ZNK16CGcxScreenBuffer13GetFrameWidthEv', '_ZN12CGsSingletonI11CGsGraphicsE10GetInstPtrEv', '_ZN11CGsGraphics8GetWidthEv',
    '_ZN11CGsGraphics9GetHeightEv', '_ZN13CBBGScreenMng18CreateBackupScreenERl'];
  if (SIN && ATAN && fZoom !== undefined && need.every(n => S(n) !== undefined)) {
    const zb = fZoom & ~1;
    const backupRef = (lit(zb + 0x2ac, 0x14) + zb + 0x2ae + 4) >>> 0;   // ldr r1,[pc,#0x14] @+0x2ac; add r1,pc @+0x2ae; ldr r1,[r1]
    fns._ZN13CBBGScreenMng14ScreenZoomBlurEii = () => {
      const self = r[0] >>> 0, cx = r[1] | 0, cy = r[2] | 0;
      const sb = vm.call(S('GcxGetMainScreenBuffer'), []) >>> 0;
      const fbp = vm.call(S('_ZNK16CGcxScreenBuffer17GetFrameBufferPtrEv'), [sb]) >>> 0;
      const ann = vm.call(S('_ZN16CGcxScreenBuffer20GetAnnunciatorHeightEv'), [sb]) | 0;
      const fw = vm.call(S('_ZNK16CGcxScreenBuffer13GetFrameWidthEv'), [sb]) | 0;
      const fb = (fbp + 2 * Math.imul(ann, fw)) >>> 0;
      const g = vm.call(S('_ZN12CGsSingletonI11CGsGraphicsE10GetInstPtrEv'), []) >>> 0;
      const W = vm.call(S('_ZN11CGsGraphics8GetWidthEv'), [g]) | 0;
      const H = vm.call(S('_ZN11CGsGraphics9GetHeightEv'), [g]) | 0;
      const N = Math.max(0, Math.imul(W, H));
      const tmp = new Uint16Array(N);
      const src = (fb & 1) ? null : new Uint16Array(m8.buffer, m8.byteOffset + fb, N);
      const px = i => src ? src[i] : u16(fb + 2 * i);
      let idx = 0;
      for (let y = -cy; y < H - cy; y++) {
        const y2 = Math.imul(y, y);
        for (let x = -cx; x < W - cx; x++) {
          let d = fastSqrt((Math.imul(x, x) + y2) >>> 0) | 0;
          const ang = gsArcTan(x, y), s = gsSin(ang), c = gsCos(ang);
          const n = d >> 3;
          let R = 0, G = 0, B = 0, cnt = 0;
          for (let i = 0; i < n; i++) {
            let qx = (cx + (Math.imul(d, c) >> 16)) | 0, qy = (cy + (Math.imul(d, s) >> 16)) | 0;
            if (qx < 0 || qx >= W) qx = imageMod(qx, W);
            if (qy < 0 || qy >= H) qy = imageMod(qy, H);
            cnt++;
            const v = px((Math.imul(qy, W) + qx) | 0);
            R = (R + (v & 0xf800)) | 0; G = (G + (v & 0x7e0)) | 0; B = (B + (v & 0x1f)) | 0;
            d = (d - 1) | 0;
          }
          tmp[idx] = cnt === 0 ? px(idx) : ((idiv(R, cnt) & 0xf800) + (idiv(G, cnt) & 0x7e0)) | idiv(B, cnt);
          idx++;
        }
      }
      if (N) m8.set(new Uint8Array(tmp.buffer, 0, 2 * N), fb);
      stats.zoomBlur++;
      r[0] = vm.call(S('_ZN13CBBGScreenMng18CreateBackupScreenERl'), [self, u32(backupRef)]) & 0xff;
    };
  }

  // ---- __emutls_get_address(control): single-threaded, so the address for a control block never changes ----
  const fTls = S('__emutls_get_address');
  if (fTls !== undefined) {
    const tlsCache = new Map(), ta = fTls & ~1;
    fns.__emutls_get_address = () => {
      const c = r[0] >>> 0; let v = tlsCache.get(c);
      if (v === undefined) {
        vm.hleAt[ta >> 1] = 0;
        try { v = vm.call(fTls, [c]) >>> 0; } finally { vm.hleAt[ta >> 1] = 1; }
        if (v) tlsCache.set(c, v);
      }
      r[0] = v;
    };
  }

  // ---- CGxFACharCache::DrawToFrameBuffer(CharUnitInfo*, int x, int y): alpha-blend one cached glyph ----
  const fCI = S('GxFont_GetCommonInfo');
  if (fCI !== undefined && S('_ZN14CGxFACharCache17DrawToFrameBufferEPN4gxfa12CharUnitInfoEii') !== undefined) {
    const vcall = (obj, off) => vm.call(u32(u32(obj) + off), [obj]);
    fns._ZN14CGxFACharCache17DrawToFrameBufferEPN4gxfa12CharUnitInfoEii = () => {
      const self = r[0] >>> 0, info = r[1] >>> 0; let x = r[2] | 0, y = r[3] | 0;
      const w = u32(info + 0xc) | 0, h = u32(info + 0x10) | 0; let src = u32(info + 8);
      const stride = w;
      const surf = u32(self + 0xc);
      let fb = vcall(surf, 0x10) >>> 0;
      const bpr = vcall(surf, 0x18) | 0, bpp = vcall(surf, 0x14) | 0;
      const pitch = idiv(bpr, bpp >> 3);
      const ci = vm.call(fCI, []) >>> 0;
      const cx = u32(ci + 0x38) | 0, cy = u32(ci + 0x3c) | 0, cw = u32(ci + 0x40) | 0, ch = u32(ci + 0x44) | 0;
      let offx = 0, offy = 0, dw = w, dh = h;
      if (x < cx) { offx = cx - x; dw = dw - offx; x = cx; }
      if (x + w > cx + cw) dw = cx + cw - (x + offx);
      if (y < cy) { offy = cy - y; dh = dh - offy; y = cy; }
      if (y + h > cy + ch) dh = cy + ch - (y + offy);
      if (dw < 1 || dh <= 0) { r[0] = 0; return; }
      let dst = (fb + 2 * (Math.imul(y, pitch) + x)) >>> 0;
      src = (src + Math.imul(offy, stride) + offx) >>> 0;
      const R = m8[self + 0x42] >> 3, Gc = m8[self + 0x41] >> 2, B = m8[self + 0x40] >> 3;
      for (let j = 0; j < dh; j++) {
        let p = dst, q = src;
        for (let i = 0; i < dw; i++) {
          const a = m8[q++], ia = 256 - a, d = m8[p] | (m8[p + 1] << 8);
          const v = ((((R * a + (d >>> 11) * ia) & 0x1f00) << 3) | ((((Gc * a + ((d >>> 5) & 63) * ia) >>> 3)) & ~0x1f) | ((B * a + (d & 31) * ia) >>> 8)) & 0xffff;
          m8[p] = v; m8[p + 1] = v >> 8; p += 2;
        }
        dst = (dst + 2 * pitch) >>> 0; src = (src + stride) >>> 0;
      }
      r[0] = 1;
    };
  }

  for (const [name, f] of Object.entries(fns)) { const a = S(name); if (a !== undefined) vm.setHLE(a & ~1, f); }
  stats.installed = Object.keys(fns).length;
  if (opts.pltBypass !== false && vm.enablePltBypass) stats.plt = vm.enablePltBypass();
  return stats;
}
if (typeof module !== 'undefined') module.exports = { installMathHLE };
