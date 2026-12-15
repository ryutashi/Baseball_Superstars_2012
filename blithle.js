/* JS replacements (HLE) for the hottest software blitters of libgameDSO.so (Baseball Superstars 2012, 1.3.2).
   Each is a line-for-line port of the compiled ARM code; verify mode runs the original in the
   interpreter on the same input and compares the written memory. */
'use strict';

// candidate blitters confirmed equal to the original by test_blit.js (random inputs) and in-game verification
const EXTRA = [
  '_Z22DrawOP_ADD_Compress_16PtPhS_il', '_Z30DrawOP_ADD_ClippingCompress_16PtPhS_iiiiil', '_Z25DrawOP_ADD_Compress_16_ExPtPhS_il',
  '_Z25DrawOP_ADD_Compress_16_16PtPhS_il', '_Z33DrawOP_ADD_ClippingCompress_16_16PtPhS_iiiiil', '_Z39DrawOP_ADD_ClippingCompress_16_16_AlphaPtPhS_iiiiil',
  '_Z25DrawOP_DARKEN_Compress_16PtPhS_i', '_Z33DrawOP_DARKEN_ClippingCompress_16PtPhS_iiiii', '_Z28DrawOP_DARKEN_Compress_16_ExPtPhS_i',
  '_Z28DrawOP_DARKEN_Compress_16_16PtPhS_i', '_Z36DrawOP_DARKEN_ClippingCompress_16_16PtPhS_iiiii', '_Z42DrawOP_DARKEN_ClippingCompress_16_16_AlphaPtPhS_iiiii',
  '_Z32DrawOP_FLIP_Compress_16_16_AlphaPtPhS_il', '_Z40DrawOP_FLIP_ClippingCompress_16_16_AlphaPtPhS_iiiiil',
  '_Z43DrawOP_BLEND16_ClippingCompress_16_16_AlphaPtPhS_iiiiil', '_Z29DrawOP_BLEND16_Compress_16_ExPtPhS_il',
];
function installBlitHLE(vm, opts = {}) {
  const stats = { calls: 0, verified: 0, mismatches: 0, per: {}, verify: !!opts.verify };
  const m8 = vm.m8, r = vm.r, m16 = vm.m16;
  const u16 = a => m8[a] | (m8[a + 1] << 8);
  const u32 = a => (m8[a] | (m8[a + 1] << 8) | (m8[a + 2] << 16) | (m8[a + 3] << 24)) >>> 0;
  const w16 = (a, v) => { m8[a] = v; m8[a + 1] = v >> 8; };
  const fns = {};

  // void DrawOP_COPY_ClippingCompress_16_16(u16* dst, u8* src, u16* pal, int pitch, int x0, int w, int y0, int h)
  fns._Z34DrawOP_COPY_ClippingCompress_16_16PtPhS_iiiii = () => {
    let dst = r[0] >>> 0, p = r[1] >>> 0; const pitch = r[3] | 0;
    const sp = r[13] >>> 0;
    const xmin = u32(sp) | 0, xmax = (xmin + (u32(sp + 4) | 0)) | 0;
    const ymin = u32(sp + 8) | 0, ymax = (ymin + (u32(sp + 12) | 0)) | 0;
    const h = u16(p);
    if (h !== 0xfffc && h !== 0xfff9) return;
    if (h === 0xfff9) p += 8;
    p += 2;
    let step = 0, x = 0, y = 0;
    for (;;) {
      let c = u16(p);
      if (c === 0xffff) return;
      p += 2;
      if (c === 0xfffe) {
        y = (y + 1) | 0;
        if (y >= ymax) return;
        dst = (dst + (pitch << 1)) >>> 0; x = 0; continue;
      }
      if (c < 0x8000) { dst = (dst + (c << 1)) >>> 0; x = (x + c) | 0; continue; }
      let cnt;
      if (c >= 0xc000) { cnt = c & 0x3fff; step = 0; } else { cnt = c & 0x7fff; step = 1; }
      if (cnt === 0) continue;
      if (y < ymin) {
        x = (x + cnt) | 0; dst = (dst + (cnt << 1)) >>> 0;
        p = (p + (step ? cnt << 1 : 2)) >>> 0;
        continue;
      }
      const ps = step << 1;
      while (cnt !== 0) {
        if (x >= xmin && x < xmax) {
          // inside: copy until x reaches xmax
          const n = Math.min(cnt, xmax - x);
          if (step) {
            if (!((dst | p) & 1)) m8.copyWithin(dst, p, p + (n << 1));
            else for (let i = 0; i < n; i++) { m8[dst + 2 * i] = m8[p + 2 * i]; m8[dst + 2 * i + 1] = m8[p + 2 * i + 1]; }
          } else {
            const lo = m8[p], hi = m8[p + 1];
            for (let i = 0; i < n; i++) { m8[dst + 2 * i] = lo; m8[dst + 2 * i + 1] = hi; }
          }
          dst = (dst + (n << 1)) >>> 0; p = (p + ps * n) >>> 0; cnt -= n; x = (x + n) | 0;
          if (x >= xmax) {          // rest of the run is clipped on the right
            dst = (dst + (cnt << 1)) >>> 0; p = (p + ps * cnt) >>> 0; x = (x + cnt) | 0; cnt = 0;
          }
        } else {
          x = (x + 1) | 0; dst = (dst + 2) >>> 0; p = (p + ps) >>> 0; cnt--;
        }
      }
      if (!step) p += 2;
    }
  };

  // void DrawOP_COPY_Compress_16_16_Alpha(u16* dst, u8* src, u16* pal, int pitch)
  fns._Z32DrawOP_COPY_Compress_16_16_AlphaPtPhS_i = () => {
    let dst = r[0] >>> 0, p = r[1] >>> 0; const pitch = r[3] | 0;
    const src = p;
    if (u16(p) !== 0xfff9) return;
    p += 2;
    let ap = (src + u32(src + 2)) >>> 0;
    p += 8;
    let step = 0;
    for (;;) {
      const c = u16(p);
      if (c === 0xffff) return;
      p += 2;
      if (c === 0xfffe) { dst = (dst + (pitch << 1)) >>> 0; continue; }
      if (c < 0x8000) { dst = (dst + (c << 1)) >>> 0; continue; }
      let cnt;
      if (c >= 0xc000) { cnt = c & 0x3fff; step = 0; } else { cnt = c & 0x7fff; step = 1; }
      const ps = step << 1;
      while (cnt !== 0) {
        const s = u16(p), d = u16(dst), a = m8[ap], ia = 255 - a;
        const rr = (((s >>> 11) * a + (d >>> 11) * ia) & ~0xff) << 3;
        const gg = ((((s >>> 5) & 63) * a + ((d >>> 5) & 63) * ia) >>> 3) & ~0x1f;
        const bb = ((s & 31) * a + (d & 31) * ia) >>> 8;
        w16(dst, rr | gg | bb);
        dst = (dst + 2) >>> 0; p = (p + ps) >>> 0; ap = (ap + 1) >>> 0; cnt--;
      }
      if (!step) p += 2;
    }
  };


  /* ---- generic engine for the RLE "Compress" blitters ----
     fmt  P8   : 8-bit indices + 16-bit palette (r2); optional 0xfffb header (10 bytes)
          D16  : 16-bit pixels, header 0xfffc / 0xfff9(+8), literal (0x8000) and run (0xc000) chunks
          D16A : like D16 with a per-pixel 8-bit alpha plane (header 0xfff9 required)
     op   COPY, BLEND16 (level 1..15 from a mask/shift table, 8 = average), ALPHA (per-pixel alpha),
          BLEND16A (per-pixel alpha scaled by level) */
  const lit = (at) => { const a = ((at + 4) & ~3); return a; };
  let T1 = 0, T2 = 0;
  {
    const f = vm.sym._Z29DrawOP_BLEND16_Compress_16_16PtPhS_il;
    if (f !== undefined) {
      const b = f & ~1;              // ldr r0,[pc,#0x304]; add r0,pc  at +0x2e  /  ldr r0,[pc,#0x2fc]; add r0,pc at +0x3a
      T1 = (u32(lit(b + 0x2e) + 0x304) + b + 0x2e + 2 + 4) >>> 0;
      T2 = (u32(lit(b + 0x3a) + 0x2fc) + b + 0x3a + 2 + 4) >>> 0;
    }
  }
  const blendTab = (k, d, s) => {
    const mk = (T1 + (k << 4)) >>> 0, sh = (T2 + (k << 3)) >>> 0;
    let v = 0;
    for (let i = 0; i < 4; i++) { const a = m8[sh + i]; v += a < 32 ? ((u16(mk + 2 * i) & d) >>> a) : 0; }
    for (let i = 4; i < 8; i++) { const a = m8[sh + i]; v += a < 32 ? ((u16(mk + 2 * i) & s) >>> a) : 0; }
    return v;
  };
  const alphaMix = (s, d, a) => {
    const ia = 255 - a;
    return ((((s >>> 11) * a + (d >>> 11) * ia) & ~0xff) << 3) |
           (((((s >>> 5) & 63) * a + ((d >>> 5) & 63) * ia) >>> 3) & ~0x1f) |
           (((s & 31) * a + (d & 31) * ia) >>> 8);
  };
  // one visible span of n pixels: destination d (step dx pixels), source q (step ps bytes), alpha plane at a
  const span = (op, d, q, a, n, dx, ps, pal8, pal, k, scale) => {
    const fast = (d & 1) === 0 && (pal8 ? (pal & 1) === 0 : (q & 1) === 0);
    if (!fast) {                                                     // unaligned (never seen in practice)
      for (let i = 0; i < n; i++) {
        const s = pal8 ? u16(pal + 2 * m8[q]) : u16(q);
        w16(d, pixel(op, s, u16(d), m8[a], k, scale));
        d = (d + 2 * dx) >>> 0; q += ps; a++;
      }
      return;
    }
    let di = d >>> 1; const pb = pal >>> 1;
    if (op === 'COPY') {
      if (!pal8) {
        if (ps === 0) {                                              // run of one colour
          const v = m16[q >>> 1];
          if (dx === 1) m16.fill(v, di, di + n); else m16.fill(v, di - n + 1, di + 1);
        } else if (dx === 1 && ((q >>> 1) + n <= di || di + n <= (q >>> 1))) m16.copyWithin(di, q >>> 1, (q >>> 1) + n);
        else if (dx === 1) { let qi = q >>> 1; for (let i = 0; i < n; i++) m16[di++] = m16[qi++]; }
        else { let qi = q >>> 1; for (let i = 0; i < n; i++) { m16[di] = m16[qi++]; di--; } }
      } else if (ps === 0) {
        const v = m16[pb + m8[q]];
        if (dx === 1) m16.fill(v, di, di + n); else m16.fill(v, di - n + 1, di + 1);
      } else { for (let i = 0; i < n; i++) { m16[di] = m16[pb + m8[q]]; di += dx; q += ps; } }
      return;
    }
    if (op === 'ALPHA') {
      for (let i = 0; i < n; i++) {
        const s = pal8 ? m16[pb + m8[q]] : m16[q >>> 1], dd = m16[di], al = m8[a], ia = 255 - al;
        m16[di] = ((((s >>> 11) * al + (dd >>> 11) * ia) & ~0xff) << 3) |
                  (((((s >>> 5) & 63) * al + ((dd >>> 5) & 63) * ia) >>> 3) & ~0x1f) |
                  (((s & 31) * al + (dd & 31) * ia) >>> 8);
        di += dx; q += ps; a++;
      }
      return;
    }
    if (op === 'BLEND16' && k === 7) {
      for (let i = 0; i < n; i++) {
        const s = pal8 ? m16[pb + m8[q]] : m16[q >>> 1], dd = m16[di];
        m16[di] = ((dd & 0xf7de) >>> 1) + ((s & 0xf7de) >>> 1);
        di += dx; q += ps;
      }
      return;
    }
    for (let i = 0; i < n; i++) {
      const s = pal8 ? m16[pb + m8[q]] : m16[q >>> 1];
      m16[di] = pixel(op, s, m16[di], m8[a], k, scale);
      di += dx; q += ps; a++;
    }
  };
  const pixel = (op, s, d, al, k, scale) => {
    switch (op) {
      case 'COPY': return s;
      case 'BLEND16': return k === 7 ? ((d & 0xf7de) >>> 1) + ((s & 0xf7de) >>> 1) : blendTab(k, d, s);
      case 'ALPHA': return alphaMix(s, d, al);
      case 'BLEND16A': return alphaMix(s, d, ((al * scale) >>> 8) & 0xff);
      case 'DARKENA': {
        const ia = 255 - al;
        const R = (((s >>> 11) * al + (d >>> 11) * ia) << 3) & 0xf800, dR = d & 0xf800;
        const Gc = ((((s >>> 5) & 63) * al + ((d >>> 5) & 63) * ia) >>> 3) & 0xffe0, dG = d & 0x7e0;
        const B = (((s & 31) * al + (d & 31) * ia) >>> 8) & 0xffff, dB = d & 0x1f;
        return (R < dR ? R : dR) | (Gc < dG ? Gc : dG) | (B < dB ? B : dB);
      }
      case 'ADD':
        if (scale === 255) return (Math.min(31, (s >>> 11) + (d >>> 11)) << 11) | Math.min(0x7e0, (s & 0x7e0) + (d & 0x7e0)) | Math.min(31, (s & 31) + (d & 31));
        return (Math.min(31, (((s >>> 11) * scale) >> 8) + (d >>> 11)) << 11) | (Math.min(63, ((d >>> 5) & 63) + ((((s >>> 5) & 63) * scale) >> 8)) << 5) |
               Math.min(31, (d & 31) + (((s & 31) * scale) >> 8));
      case 'DARKEN': return Math.min(s & 0xf800, d & 0xf800) | Math.min(s & 0x7e0, d & 0x7e0) | Math.min(s & 31, d & 31);
      case 'ADDA': {
        const a2 = ((al * scale) >>> 8) & 0xff;
        const R = Math.min(31, (((s >>> 11) * a2) >>> 8) + (d >>> 11));
        const Gc = Math.min(63, ((d >>> 5) & 63) + ((((s >>> 5) & 63) * a2) >>> 8));
        const B = Math.min(31, (d & 31) + (((s & 31) * a2) >>> 8));
        return (R << 11) | (Gc << 5) | B;
      }
    }
    return s;
  };
  const make = (spec) => () => {
    let dst = r[0] >>> 0, p = r[1] >>> 0; const src = p, pal = r[2] >>> 0, pitch = r[3] | 0;
    const sp = r[13] >>> 0; let si = 0;
    const sa = () => u32(sp + 4 * (si++)) | 0;
    let xmin = 0, xmax = 0, ymin = 0, ymax = 0;
    if (spec.clip) { xmin = sa(); xmax = (xmin + sa()) | 0; ymin = sa(); ymax = (ymin + sa()) | 0; }
    let k = 0, scale = 0;
    if (spec.op === 'ADDA' || spec.op === 'ADD') { const L = sa(); if (L === 0 || L >= 256) return; scale = L; }
    if (spec.op === 'BLEND16' || spec.op === 'BLEND16A') {
      const L = sa(); if (L === 0 || L >= 16) return;
      k = L - 1; scale = ((k * 255) / 15) | 0;
    }
    let dx = 1, row = pitch;
    if (spec.flip) {
      const mode = sa();
      if (mode === 0) dx = -1; else if (mode === 1) row = -pitch; else if (mode === 2) { dx = -1; row = -pitch; } else return;
    }
    let ap = 0;
    if (spec.fmt === 'P8') { if (u16(p) === 0xfffb) p += 10; }
    else if (spec.fmt === 'P8X') { const h = u16(p); if (h !== 0xfffd && h !== 0xfffa) return; p += 2; if (h === 0xfffa) p += 8; }
    else if (spec.fmt === 'D16') { const h = u16(p); if (h !== 0xfffc && h !== 0xfff9) return; if (h === 0xfff9) p += 8; p += 2; }
    else { if (u16(p) !== 0xfff9) return; ap = (src + u32(src + 2)) >>> 0; p = src + 10; }
    const op = spec.op, P8 = spec.fmt === 'P8', PX = spec.fmt === 'P8X', clip = spec.clip;
    let x = 0, y = 0, step = 0;
    for (;;) {
      const c = u16(p);
      if (c === 0xffff) return;
      p += 2;
      if (c === 0xfffe) {
        if (clip) { y++; if (y >= ymax) return; x = 0; }
        dst = (dst + 2 * row) >>> 0; continue;
      }
      if (c < 0x8000) { dst = (dst + 2 * dx * c) >>> 0; x += c; continue; }
      let cnt;
      if (P8) { cnt = c & 0x7fff; step = 1; }
      else if (c >= 0xc000) { cnt = c & 0x3fff; step = 0; } else { cnt = c & 0x7fff; step = 1; }
      if (clip) {
        if (cnt === 0) continue;
        if (y < ymin) {
          x += cnt; dst = (dst + 2 * dx * cnt) >>> 0;
          p += P8 ? cnt : PX ? (step ? cnt : 1) : (step ? 2 * cnt : 2);
          if (spec.fmt === 'D16A') ap += cnt;
          continue;
        }
      }
      const ps = P8 ? 1 : PX ? step : 2 * step;
      // visible part of this chunk: pixels i in [i0, i1) (the others only move the pointers)
      let i0 = 0, i1 = cnt;
      if (clip) { if (xmin - x > i0) i0 = xmin - x; if (xmax - x < i1) i1 = xmax - x; }
      if (i0 < i1) span(op, (dst + 2 * dx * i0) >>> 0, (p + ps * i0) >>> 0, (ap + i0) >>> 0, i1 - i0, dx, ps, P8 || PX, pal, k, scale);
      dst = (dst + 2 * dx * cnt) >>> 0; p += ps * cnt; ap += cnt; x += cnt; cnt = 0;
      if (!step) { if (PX) p += 1; else if (!P8) p += 2; }
    }
  };
  const G = (name, spec) => { fns[name] = make(spec); };
  // every DrawOP_* that the engine can express, parsed from the symbol name (enabled per name, see EXTRA below)
  const candidates = {};
  for (const name of Object.keys(vm.sym)) {
    const m = /^_Z\d+DrawOP_([A-Z0-9]+)_(Clipping)?Compress_(16_16_Alpha|16_16|16_Ex|16)PtPhS_([a-z]+)$/.exec(name);
    if (!m) continue;
    let op = m[1], flip = 0;
    if (op === 'FLIP') { op = 'COPY'; flip = 1; }
    const fmt = { '16': 'P8', '16_Ex': 'P8X', '16_16': 'D16', '16_16_Alpha': 'D16A' }[m[3]];
    const A = fmt === 'D16A';
    const map = A ? { COPY: 'ALPHA', BLEND16: 'BLEND16A', ADD: 'ADDA', DARKEN: 'DARKENA' } : { COPY: 'COPY', BLEND16: 'BLEND16', ADD: 'ADD', DARKEN: 'DARKEN' };
    if (!map[op]) continue;
    const spec = { fmt, op: map[op], clip: m[2] ? 1 : 0, flip, sig: m[4] };
    const want = 'i' + (spec.clip ? 'iiii' : '') + ((op === 'BLEND16' || op === 'ADD') ? 'l' : '') + (flip ? 'l' : '');
    if (m[4] !== want) continue;
    candidates[name] = spec;
  }
  stats.candidates = candidates;
  for (const name of (opts.all ? Object.keys(candidates) : opts.noextra ? [] : EXTRA)) if (candidates[name] && !fns[name]) G(name, candidates[name]);
  // Screen effects: fraction n/16 of a 565 colour as the game computes it (bit3:>>1, bit2:>>2, bit1:>>3, bit0:>>4)
  const frac = (v, n) => ((n & 8) ? (v & 0xf7de) >>> 1 : 0) + ((n & 4) ? (v & 0xe79c) >>> 2 : 0) + ((n & 2) ? (v & 0xc718) >>> 3 : 0) + ((n & 1) ? (v & 0x8610) >>> 4 : 0);
  const fracLut = [];
  const lutFor = (n) => { let t = fracLut[n]; if (!t) { t = fracLut[n] = new Uint16Array(65536); for (let v = 0; v < 65536; v++) t[v] = frac(v, n); } return t; };
  // apply table t (and add c) to a w x h area; 16-bit typed-array access when aligned
  const screenLoop = (t, c) => {
    let row = r[0] >>> 0; const pitch = (r[1] >> 1), w = r[2] | 0, h = r[3] | 0;
    for (let j = 0; j < h; j++) {
      if ((row & 1) === 0) { let q = row >>> 1; for (let i = 0; i < w; i++, q++) m16[q] = t[m16[q]] + c; }
      else { let q = row; for (let i = 0; i < w; i++) { w16(q, t[u16(q)] + c); q += 2; } }
      row = (row + 2 * pitch) >>> 0;
    }
  };
  const screenFill = (v) => {
    let row = r[0] >>> 0; const pitch = (r[1] >> 1), w = r[2] | 0, h = r[3] | 0;
    for (let j = 0; j < h; j++) { let q = row; for (let i = 0; i < w; i++) { w16(q, v); q += 2; } row = (row + 2 * pitch) >>> 0; }
  };
  fns._Z19Screen_FADEOUT16_16Ptiiii = () => {
    const L = u32(r[13] >>> 0) >>> 0; if (L > 15) return;
    screenLoop(lutFor(L), 0);
  };
  fns._Z20Screen_RGBBLEND16_16Ptiiiii = () => {
    const sp = r[13] >>> 0, col = u32(sp) | 0, L = u32(sp + 4) >>> 0; if (L > 15) return;
    if (L === 15) screenFill(col & 0xffff);
    else { const cf = frac(col, L + 1); screenLoop(lutFor(15 - L), cf); }
  };
  G('_Z23DrawOP_COPY_Compress_16PtPhS_i', { fmt: 'P8', op: 'COPY' });
  G('_Z31DrawOP_COPY_ClippingCompress_16PtPhS_iiiii', { fmt: 'P8', op: 'COPY', clip: 1 });
  G('_Z23DrawOP_FLIP_Compress_16PtPhS_il', { fmt: 'P8', op: 'COPY', flip: 1 });
  G('_Z31DrawOP_FLIP_ClippingCompress_16PtPhS_iiiiil', { fmt: 'P8', op: 'COPY', clip: 1, flip: 1 });
  G('_Z26DrawOP_COPY_Compress_16_16PtPhS_i', { fmt: 'D16', op: 'COPY' });
  G('_Z34DrawOP_COPY_ClippingCompress_16_16PtPhS_iiiii', { fmt: 'D16', op: 'COPY', clip: 1 });
  G('_Z26DrawOP_FLIP_Compress_16_16PtPhS_il', { fmt: 'D16', op: 'COPY', flip: 1 });
  G('_Z34DrawOP_FLIP_ClippingCompress_16_16PtPhS_iiiiil', { fmt: 'D16', op: 'COPY', clip: 1, flip: 1 });
  G('_Z32DrawOP_COPY_Compress_16_16_AlphaPtPhS_i', { fmt: 'D16A', op: 'ALPHA' });
  G('_Z29DrawOP_BLEND16_Compress_16_16PtPhS_il', { fmt: 'D16', op: 'BLEND16' });
  G('_Z37DrawOP_BLEND16_ClippingCompress_16_16PtPhS_iiiiil', { fmt: 'D16', op: 'BLEND16', clip: 1 });
  G('_Z35DrawOP_BLEND16_Compress_16_16_AlphaPtPhS_il', { fmt: 'D16A', op: 'BLEND16A' });
  G('_Z26DrawOP_COPY_Compress_16_ExPtPhS_i', { fmt: 'P8X', op: 'COPY' });
  G('_Z34DrawOP_COPY_ClippingCompress_16_ExPtPhS_iiiii', { fmt: 'P8X', op: 'COPY', clip: 1 });
  G('_Z26DrawOP_FLIP_Compress_16_ExPtPhS_il', { fmt: 'P8X', op: 'COPY', flip: 1 });
  G('_Z34DrawOP_FLIP_ClippingCompress_16_ExPtPhS_iiiiil', { fmt: 'P8X', op: 'COPY', clip: 1, flip: 1 });
  G('_Z31DrawOP_ADD_Compress_16_16_AlphaPtPhS_il', { fmt: 'D16A', op: 'ADDA' });
  G('_Z34DrawOP_DARKEN_Compress_16_16_AlphaPtPhS_i', { fmt: 'D16A', op: 'DARKENA' });
  G('_Z40DrawOP_COPY_ClippingCompress_16_16_AlphaPtPhS_iiiii', { fmt: 'D16A', op: 'ALPHA', clip: 1 });
  G('_Z26DrawOP_BLEND16_Compress_16PtPhS_il', { fmt: 'P8', op: 'BLEND16' });
  G('_Z34DrawOP_BLEND16_ClippingCompress_16PtPhS_iiiiil', { fmt: 'P8', op: 'BLEND16', clip: 1 });

  // *_Auto dispatchers: header -> function table (5 entries) or the plain _16 variant. Done in JS so the
  // chosen blitter's HLE runs without interpreting the dispatcher.
  const autos = {};
  for (const name of Object.keys(vm.sym)) {
    const m = /^_Z\d+DrawOP_(\w+?)_(Clipping)?Compress_16_AutoPtPhS_([a-z]+)$/.exec(name);
    if (!m) continue;
    const base = vm.sym[name] & ~1;
    let table = 0;
    for (let a = base; a < base + 0x60 && !table; a += 2) {
      const h = u16(a), h2 = u16(a + 2), h3 = u16(a + 4), h4 = u16(a + 6);
      if ((h & 0xf800) === 0x4800 && (h2 & 0xff78) === 0x4478 && ((h2 & 7) | ((h2 >> 4) & 8)) === ((h >> 8) & 7) && h3 === (0xf850 | ((h >> 8) & 7)) && (h4 & 0xfff0) === 0xc020) {
        table = (u32(((a + 4) & ~3) + (h & 0xff) * 4) + a + 2 + 4) >>> 0;
      }
    }
    const plain = name.replace(/^_Z\d+/, '').replace('_16_AutoPtPhS_', '_16PtPhS_');
    const plainName = '_Z' + plain.indexOf('Pt') + plain;
    const nargs = 3 + m[3].length;
    if (!table || vm.sym[plainName] === undefined) continue;
    const fallback = vm.sym[plainName];
    autos[name] = () => {
      const k = (0xfffd - u16(r[1] >>> 0)) & 0xffff;
      const t = (k <= 4 ? u32(table + 4 * k) : fallback) >>> 0;
      const hf = vm.hleAt[(t & ~1) >> 1] === 1 ? vm.hle.get(t & ~1) : null;
      if (hf) hf(); else vm.call(t, vm.args(nargs));
    };
  }
  stats.autos = Object.keys(autos).length;
  if (opts.autos !== false) Object.assign(fns, autos);
  for (const [name, f] of Object.entries(fns)) {
    const addr = vm.sym[name];
    if (addr === undefined) { console.warn('blitHLE: missing ' + name); continue; }
    const a = addr & ~1;
    vm.setHLE(a, () => {
      if (!stats.verify) { f(); return; }
      stats.calls++; stats.per[name] = (stats.per[name] || 0) + 1;
      const regs = r.slice(), args = vm.args(14);
      const lo = Math.max(0, (r[0] >>> 0) - (1 << 20)), hi = Math.min(vm.memSize, (r[0] >>> 0) + (1 << 20));
      const before = m8.slice(lo, hi);
      f();
      const mine = m8.slice(lo, hi);
      m8.set(before, lo);
      r.set(regs);
      vm.hleAt[a >> 1] = 0;
      try { vm.call(addr, args); } finally { vm.hleAt[a >> 1] = 1; }
      r.set(regs);
      stats.verified++;
      for (let i = 0; i < mine.length; i++) if (mine[i] !== m8[lo + i]) {
        stats.mismatches++;
        if (stats.mismatches < 8) console.log('MISMATCH', name, 'at 0x' + (lo + i).toString(16), 'hle', mine[i], 'orig', m8[lo + i], 'args', args.map(x => (x >>> 0).toString(16)).join(','));
        break;
      }
    });
  }
  return stats;
}
if (typeof module !== 'undefined') module.exports = { installBlitHLE };
