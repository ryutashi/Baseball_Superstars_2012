/* Java Signature.hashCode() of the first certificate in an APK's META-INF/*.RSA|DSA|EC (PKCS#7 SignedData) */
'use strict';
function certHashFromPkcs7(der) {
  const tlv = (p) => {        // returns {tag, len, hdr, start, end}
    const tag = der[p]; let len = der[p + 1], hdr = 2;
    if (len & 0x80) { const k = len & 0x7f; len = 0; for (let i = 0; i < k; i++) len = len * 256 + der[p + 2 + i]; hdr = 2 + k; }
    return { tag, len, hdr, start: p + hdr, end: p + hdr + len };
  };
  let ci = tlv(0);                       // ContentInfo SEQUENCE
  let p = ci.start;
  const oid = tlv(p); p = oid.end;       // contentType
  const ex = tlv(p);                     // [0] EXPLICIT
  const sd = tlv(ex.start);              // SignedData SEQUENCE
  p = sd.start;
  for (let i = 0; i < 3; i++) p = tlv(p).end;   // version, digestAlgorithms, encapContentInfo
  const certs = tlv(p);
  if (certs.tag !== 0xa0) throw new Error('no certificates in signature block');
  const c = tlv(certs.start);
  let h = 1;
  for (let i = certs.start; i < c.end; i++) h = (Math.imul(31, h) + ((der[i] << 24) >> 24)) | 0;
  return h;
}
if (typeof module !== 'undefined') module.exports = certHashFromPkcs7;
