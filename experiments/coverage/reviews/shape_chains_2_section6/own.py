"""Section 6 of rule_2.md from its words alone, in exact numbers. Nothing of the folder under review was read for it but the format in its README."""
from fractions import Fraction as F
from math import isqrt, floor
from decimal import Decimal as D, getcontext
from functools import lru_cache
getcontext().prec = 60
U = 10**15
def near(v): return floor(F(v) + F(1, 2))
def pi():
    def atan_inv(n):
        t = D(1) / n; s = t; k = 1; sq = n * n
        while abs(t) > D(10)**-58: t = -t / sq; k += 2; s += t / k
        return s
    return 4 * (4 * atan_inv(5) - atan_inv(239))
PI = pi()
def sin(x):
    t = s = x; k = 1
    while abs(t) > D(10)**-58: t = -t * x * x / ((k + 1) * (k + 2)); k += 2; s += t
    return s
def dnear(v): return int((v + D('0.5')).to_integral_value(rounding='ROUND_FLOOR'))
f = 1 / D('298.257223563'); E2 = f * (2 - f); E1 = E2.sqrt()
def z(t):
    u = E1 * t; s = p = u; k = 1
    while abs(p) > D(10)**-58: p *= u * u; k += 2; s += p / k
    return (t / (1 - E2 * t * t) + s / E1) / 2
@lru_cache(None)
def K(j):
    a = D(6378137); r = PI / 180
    return dnear(D(10)**4 * (PI / 180000) * a * a * (1 - E2) * (z(sin(r * (j + 1) / 100)) - z(sin(r * j / 100))))
def scales(lat9):
    a = D(6378137000); s = sin(PI / 180 * D(lat9) / D(10)**9); w = 1 - E2 * s * s; c = (1 - s * s).sqrt()
    return dnear(PI / 180 * a * c / w.sqrt()), dnear(PI / 180 * a * (1 - E2) / (w * w.sqrt()))
def edges(ring): return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]
def in_ring(es, p):
    n = 0
    for (ax, ay), (bx, by) in es:
        if (ay > p[1]) != (by > p[1]):
            if ax + (p[1] - ay) * F(bx - ax, by - ay) > p[0]: n += 1
    return n % 2 == 1
def in_shape(sh, p): return any(sum(in_ring(r, p) for r in part) % 2 for part in sh)
def prepared(o): return [[edges(r) for r in part] for part in o]
def share(sh, P, Q):
    dx, dy = Q[0] - P[0], Q[1] - P[1]
    if dx == dy == 0: return F(0)
    cuts = {F(0), F(1)}; n = dx * dx + dy * dy
    for part in sh:
        for r in part:
            for a, b in r:
                ex, ey = b[0] - a[0], b[1] - a[1]; d = dx * ey - dy * ex; wx, wy = a[0] - P[0], a[1] - P[1]
                if d:
                    s = F(wx * ey - wy * ex, d); t = F(wx * dy - wy * dx, d)
                    if 0 < s < 1 and 0 <= t <= 1: cuts.add(s)
                elif wx * dy == wy * dx:
                    for c in (a, b):
                        s = F((c[0] - P[0]) * dx + (c[1] - P[1]) * dy, n)
                        if 0 < s < 1: cuts.add(s)
    cs = sorted(cuts)
    return sum((v - u for u, v in zip(cs, cs[1:]) if in_shape(sh, (P[0] + (u + v) / 2 * dx, P[1] + (u + v) / 2 * dy))), F(0))
def length(P, Q, kx, ky):
    q = ((Q[0] - P[0]) * kx)**2 + ((Q[1] - P[1]) * ky)**2      # times 10^30
    return (isqrt(4 * 10**6 * q // 10**30) + 1) // 2
STRIP = 10**13
def shared(sa, sb):
    """cm^2, exact: horizontal slabs between all heights where anything happens; in a slab the width is linear, so its value halfway counts."""
    es = [e for s in (sa, sb) for part in s for r in part for e in r if e[0][1] != e[1][1]]
    if not es: return F(0)
    pts = lambda s: [c for part in s for r in part for e in r for c in e]
    pa, pb = pts(sa), pts(sb)
    if not pa or not pb: return F(0)
    lo, hi = max(min(c[1] for c in pa), min(c[1] for c in pb)), min(max(c[1] for c in pa), max(c[1] for c in pb))
    if lo >= hi or max(min(c[0] for c in pa), min(c[0] for c in pb)) >= min(max(c[0] for c in pa), max(c[0] for c in pb)): return F(0)
    ys = {F(lo), F(hi)} | {F(c[1]) for c in pa + pb if lo < c[1] < hi} | {F(j * STRIP) for j in range(lo // STRIP + 1, -(-hi // STRIP))}
    es = [e for e in es if max(e[0][1], e[1][1]) > lo and min(e[0][1], e[1][1]) < hi]
    for i, (a, b) in enumerate(es):
        for c, d in es[:i]:
            if max(a[0], b[0]) < min(c[0], d[0]) or max(c[0], d[0]) < min(a[0], b[0]) or max(a[1], b[1]) < min(c[1], d[1]) or max(c[1], d[1]) < min(a[1], b[1]): continue
            ux, uy, vx, vy = b[0] - a[0], b[1] - a[1], d[0] - c[0], d[1] - c[1]; det = ux * vy - uy * vx
            if det:
                s = F((c[0] - a[0]) * vy - (c[1] - a[1]) * vx, det)
                if 0 < s < 1:
                    y = a[1] + s * uy
                    if lo < y < hi: ys.add(y)
    ys = sorted(ys); total = F(0)
    def spans(s, y):
        got = []
        for part in s:
            xs = sorted(a[0] + (y - a[1]) * F(b[0] - a[0], b[1] - a[1]) for r in part for a, b in r if (a[1] > y) != (b[1] > y))
            got += [(xs[i], xs[i + 1]) for i in range(0, len(xs), 2)]
        got.sort(); out = []
        for u, v in got:
            if out and u <= out[-1][1]: out[-1] = (out[-1][0], max(out[-1][1], v))
            else: out.append((u, v))
        return out
    for u, v in zip(ys, ys[1:]):
        y = (u + v) / 2; A, B = spans(sa, y), spans(sb, y)
        w = sum((max(F(0), min(p[1], q[1]) - max(p[0], q[0])) for p in A for q in B), F(0))
        total += K(floor(y / STRIP)) * w * (v - u)
    return total * 100000 / U / U
def clean(t):
    if t is None: return None
    s = ''.join(' ' if ord(c) in (45, 95, 9, 10, 13) else chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in t)
    s = ' '.join(w for w in s.split(' ') if w)
    return None if s in ('', 'na', 'n/a', 'no data') else s
def answer(q):
    o, lines, lakes = q
    if any(t is not None and len(t) > 1000 for t, _ in lines + lakes) or len(lines) > 10**6 or len(lakes) > 10**6: return [12]
    every = [c for s in [o] + [l for _, l in lakes] for part in s for r in part for c in r] + [c for _, l in lines for part in l for c in part]
    if any(abs(x) > 180 * U or abs(y) > 60 * U for x, y in every): return [13]
    A = X = Y = 0
    for part in o:
        for i, r in enumerate(part):
            a = x = y = 0
            for (x0, y0), (x1, y1) in edges(r): t = x0 * y1 - x1 * y0; a += t; x += (x0 + x1) * t; y += (y0 + y1) * t
            g = (a > 0) - (a < 0); g = -g if i else g; A += g * a; X += g * x; Y += g * y
    if A <= 0: return [14]
    cx, cy = near(F(X, 3 * A * 10**6)), near(F(Y, 3 * A * 10**6))
    if abs(cx) > 180 * 10**9 or abs(cy) > 60 * 10**9: return [14]
    cs = [c for part in o for r in part for c in r]
    if any(max(c[i] for c in cs) - min(c[i] for c in cs) > 2 * U for i in (0, 1)): return [14]
    kx, ky = scales(cy); sh = prepared(o); groups = {}
    for i, (t, parts) in enumerate(lines, 1):
        g = groups.setdefault(clean(t), [i, F(0)])
        for part in parts:
            for P, Q in zip(part, part[1:]): g[1] += share(sh, P, Q) * length(P, Q, kx, ky)
    order = sorted(k for k in groups if k is not None) + ([None] if None in groups else [])
    out = [0, len(order)]
    for k in order: out += [groups[k][0], near(groups[k][1] / 1000)]
    return out + [near(shared(sh, prepared(l))) for _, l in lakes] + [cx, cy, kx, ky]
def text(q):
    o, lines, lakes = q; w = [6]
    def ring(r): w.append(len(r)); [w.extend(c) for c in r]
    def rings(p): w.append(len(p)); [ring(r) for r in p]
    def shape(s): w.append(len(s)); [rings(p) for p in s]
    def name(t):
        if t is None: w.append('M')
        else: w.append(len(t)); w.extend(map(ord, t))
    shape(o); w.append(len(lines))
    for t, l in lines: name(t); rings(l)
    w.append(len(lakes))
    for t, l in lakes: name(t); shape(l)
    return ' '.join(map(str, w))
