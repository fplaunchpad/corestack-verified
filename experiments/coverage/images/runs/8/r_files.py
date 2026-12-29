"""Reads the numbers of an .rds or .rda file of R: a list of all vectors of doubles in it, NA as nan."""
import bz2, gzip, lzma, math, pathlib, struct
def vectors(path):
    b = pathlib.Path(path).read_bytes()
    for start, f in ((b'BZh', bz2), (b'\x1f\x8b', gzip), (b'\xfd7zX', lzma)):
        if b.startswith(start): b = f.decompress(b)
    if b[:4] in (b'RDX2', b'RDX3'): b = b[5:]
    assert b[:2] == b'X\n'; p = [2]; out = []; refs = []
    def i4(): p[0] += 4; return struct.unpack('>i', b[p[0] - 4:p[0]])[0]
    v = i4(); i4(); i4()
    if v == 3: n = i4(); p[0] += n
    def item():
        f = i4(); t = f & 255; attr, tag = f & 512, f & 1024
        if t == 254 or t in (242, 253, 251, 241): return None
        if t == 255: return refs[(f >> 8) - 1] if f >> 8 else refs[i4() - 1]
        if t == 1: s = item(); refs.append(s); return s
        if t == 2:
            if attr: item()
            name = item() if tag else None; item(); return item()
        if t == 9:
            n = i4(); s = '' if n < 0 else b[p[0]:p[0] + n].decode('latin1'); p[0] += max(n, 0); return s
        n = i4()
        if t in (10, 13): p[0] += 4 * n
        elif t == 14: out.append(list(struct.unpack(f'>{n}d', b[p[0]:p[0] + 8 * n]))); p[0] += 8 * n
        elif t in (16, 19): [item() for _ in range(n)]
        else: raise ValueError(t)
        if attr: item()
    item(); return out
