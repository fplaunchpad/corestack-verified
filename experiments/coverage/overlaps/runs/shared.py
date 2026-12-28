"""The shared area of shapes, exactly, from rule.md sections 2 to 4.

A shape is a list of parts, a part a list of rings, a ring a list of (x, y) in degrees (Fraction, int or text).
"""
from bisect import bisect_right
from collections import defaultdict
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
import math
import numpy as np

getcontext().prec = 60
PI = D('3.14159265358979323846264338327950288419716939937510582097494459')
STRIPS = 100                                   # strips in a degree of latitude


def exact(v):
    """The number that stands in the file; a 64-bit number by its shortest text."""
    return F(repr(v)) if isinstance(v, float) else F(v)


def nearest(v):
    return math.floor(v + F(1, 2))


def sine(x):
    s = t = x; n = 1
    while abs(t) > D(10) ** -58:
        t = -t * x * x / ((n + 1) * (n + 2)); n += 2; s += t
    return s


def cell(south, north, width):
    """Area on the WGS 84 ellipsoid, in cm2, between two latitudes, over a width; all in degrees."""
    dec = lambda q: D(F(q).numerator) / D(F(q).denominator)
    a, f = D(637813700), 1 / D('298.257223563'); e2 = f * (2 - f); e = e2.sqrt()
    def z(q):
        s = sine(dec(q) * PI / 180)
        return (s / (1 - e2 * s * s) + ((1 + e * s) / (1 - e * s)).ln() / (2 * e)) / 2
    return dec(width) * PI / 180 * a * a * (1 - e2) * (z(north) - z(south))


@lru_cache(None)
def weight(j):
    """cm2 of the cell of 1/1000 degree by 1/100 degree in strip j."""
    v = cell(F(j, STRIPS), F(j + 1, STRIPS), F(1, 1000)); return int((v + D('0.5')).to_integral_value('ROUND_FLOOR'))


def edges(shape, s):
    out = []
    for p, part in enumerate(shape):
        for ring in part:
            pts = [(exact(x), exact(y)) for x, y in ring]
            for (x0, y0), (x1, y1) in zip(pts, pts[1:] + pts[:1]):
                if y0 != y1:
                    out.append((x0, y0, x1, y1, s, p) if y0 < y1 else (x1, y1, x0, y0, s, p))
    return out


def crossings(es, lo, hi):
    """Latitudes at which two edges meet."""
    if not es: return set()
    m = np.array([[float(v) for v in e[:4]] for e in es]); tol = 1e-9
    x0, x1 = np.minimum(m[:, 0], m[:, 2]) - tol, np.maximum(m[:, 0], m[:, 2]) + tol
    y0, y1 = m[:, 1] - tol, m[:, 3] + tol
    out = set()
    for i, (ax, ay, bx, by, _, _) in enumerate(es):
        j = np.nonzero((x0[i + 1:] <= x1[i]) & (x1[i + 1:] >= x0[i]) & (y0[i + 1:] <= y1[i]) & (y1[i + 1:] >= y0[i]))[0]
        for k in j:
            cx, cy, dx, dy, _, _ = es[i + 1 + k]
            den = (bx - ax) * (dy - cy) - (by - ay) * (dx - cx)
            if den == 0: continue
            t = ((cx - ax) * (dy - cy) - (cy - ay) * (dx - cx)) / den
            y = ay + t * (by - ay)
            if ay <= y <= by and cy <= y <= dy and lo < y < hi: out.add(y)
    return out


def box_of(shape):
    c = [(exact(x), exact(y)) for part in shape for ring in part for x, y in ring]
    if not c: return None
    xs, ys = zip(*c); return min(xs), min(ys), max(xs), max(ys)


def slabs(shapes, first=True):
    """Cut the plane into slabs without corners and crossings. Yields (south, north, [(x at the middle, shape, part)]).
    With `first`, only what can lie in shape 0."""
    es = [e for s, shape in enumerate(shapes) for e in edges(shape, s)]
    if not es: return
    b = box_of(shapes[0]) if first else None
    if first and b is None: return
    lo, hi = (b[1], b[3]) if first else (min(e[1] for e in es), max(e[3] for e in es))
    es = [e for e in es if e[1] < hi and e[3] > lo and (not first or min(e[0], e[2]) <= b[2])]
    ys = {lo, hi} | {y for e in es for y in (e[1], e[3]) if lo < y < hi} | crossings(es, lo, hi)
    ys |= {F(j, STRIPS) for j in range(math.floor(lo * STRIPS) + 1, math.ceil(hi * STRIPS))}
    ys = sorted(ys); start = defaultdict(list)
    for e in es: start[bisect_right(ys, max(e[1], lo)) - 1].append(e)
    act = []
    for i, (ya, yb) in enumerate(zip(ys, ys[1:])):
        act = [e for e in act if e[3] > ya] + start.get(i, []); m = (ya + yb) / 2
        yield ya, yb, sorted((x0 + (m - y0) * (x1 - x0) / (y1 - y0), s, p, (x1 - x0) / (y1 - y0)) for x0, y0, x1, y1, s, p in act)


def pieces(shapes, first=True):
    """Yields (south, north, left, right, set of shapes it is in); left and right are (x at the middle, slope)."""
    for ya, yb, row in slabs(shapes, first):
        odd = defaultdict(set)
        for (x, s, p, k), nxt in zip(row, row[1:]):
            odd[s] ^= {p}
            if nxt[0] > x:
                inside = frozenset(q for q, v in odd.items() if v)
                if inside and (not first or 0 in inside): yield ya, yb, (x, k), (nxt[0], nxt[3]), inside


def atoms(shapes, surface='steps', first=True):
    """Exact area of the points that lie in exactly these shapes, for each set of shapes. In cm2, or square degrees."""
    out = defaultdict(F)
    for ya, yb, l, r, inside in pieces(shapes, first):
        w = weight(math.floor(ya * STRIPS)) * 1000 * STRIPS if surface == 'steps' else 1
        out[inside] += (r[0] - l[0]) * (yb - ya) * w
    return dict(out)


def true_area(shapes, want=lambda s: True, first=True):
    """The same on the ellipsoid, with edges straight in degrees, by 5-point Gauss in each slab, 64-bit numbers."""
    t, g = np.polynomial.legendre.leggauss(5); a, f = 6378137.0, 1 / 298.257223563; e2 = f * (2 - f); tot = 0.
    for ya, yb, l, r, inside in pieces(shapes, first):
        if not want(inside): continue
        h = float(yb - ya) / 2; phi = np.radians(float((ya + yb) / 2) + h * t)
        d = a * a * (1 - e2) * np.cos(phi) / (1 - e2 * np.sin(phi) ** 2) ** 2 * math.radians(1) ** 2 * 1e4
        tot += h * float(np.sum(g * d * (float(r[0] - l[0]) + h * t * float(r[1] - l[1]))))
    return tot


def by_edges(a, b):
    """Second method for shapes without crossings, in square degrees: signed areas below the edges, edge against edge."""
    def signed(shape):
        out = []
        for part in shape:
            for n, ring in enumerate(part):
                p = [(exact(x), exact(y)) for x, y in ring]; q = list(zip(p, p[1:] + p[:1]))
                s = sum(u[0] * v[1] - v[0] * u[1] for u, v in q); s = (1 if s < 0 else -1) * (1 if n == 0 else -1)
                out += [((u, v, s) if u[0] < v[0] else (v, u, -s)) for u, v in q if u[0] != v[0]]
        return out
    A, B = signed(a), signed(b); base = min(y for S in (A, B) for u, v, _ in S for y in (u[1], v[1])); tot = F(0)
    for u, v, s in A:
        for p, q, r in B:
            lo, hi = max(u[0], p[0]), min(v[0], q[0])
            if lo >= hi: continue
            at = lambda m, n, x: m[1] - base + (x - m[0]) * (n[1] - m[1]) / (n[0] - m[0])
            e0, e1, f0, f1 = at(u, v, lo), at(u, v, hi), at(p, q, lo), at(p, q, hi); d0, d1 = e0 - f0, e1 - f1
            if d0 * d1 >= 0: k = (min(e0, f0) + min(e1, f1)) / 2 * (hi - lo)
            else:
                c = lo + (hi - lo) * d0 / (d0 - d1); m = at(u, v, c)
                k = (min(e0, f0) + m) / 2 * (c - lo) + (m + min(e1, f1)) / 2 * (hi - c)
            tot += s * r * k
    return tot


def of_json(g):
    return [g['coordinates']] if g['type'] == 'Polygon' else g['coordinates']


def rect(x0, y0, x1, y1):
    return [[[(x0, y0), (x1, y0), (x1, y1), (x0, y1)]]]
