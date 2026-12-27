"""Landforms from elevation, written a second time from rule.md. Sums over the whole ring, place by place, and exact numbers."""
import math
import numpy as np
from decimal import Decimal, getcontext
from fractions import Fraction
getcontext().prec = 60
NONE = -10**12
STEP = [int(Decimal(10) ** (Decimal(e) / 1000) * 10**6) for e in range(2701)]

def ring(inner, outer):
    return [(y, x) for y in range(-outer, outer + 1) for x in range(-outer, outer + 1) if inner**2 < x*x + y*y <= outer**2]

def positions(h, inner, outer):
    """Micrometres above the mean of the ring. `h` holds NONE where there is no height."""
    R, (m, n) = outer, h.shape
    known = h != NONE; big = np.zeros((m + 2*R, n + 2*R), np.int64); there = big.copy()
    big[R:R+m, R:R+n] = np.where(known, h, 0); there[R:R+m, R:R+n] = known
    total = np.zeros((m, n), np.int64); cells = total.copy()
    for y, x in ring(inner, outer):
        total += big[R+y:R+y+m, R+x:R+x+n]; cells += there[R+y:R+y+m, R+x:R+x+n]
    c = np.maximum(cells, 1)
    t = np.floor_divide(2 * 10_000 * (cells * h - total) + c, 2 * c)      # a half goes up
    return np.where(known & (cells > 0), t, NONE)

def sums(g):
    v = g[g != NONE].ravel()
    # exact although the squares do not fit in 64 bits
    hi, lo = np.divmod(np.abs(v), 2**20)
    return len(v), int(v.sum()), (int((hi*hi).sum()) << 40) + (int((hi*lo).sum()) << 21) + int((lo*lo).sum())

def relief_limit(s):
    """Thousandths of a deviation: 3 less the logarithm of one and the deviation in metres."""
    n, a, q = s; v = n*q - a*a
    for e in range(2700):                    # 1 + sqrt(v) / (100 n) <= STEP / 10^6
        if 10**12 * v <= ((STEP[e] - 10**6) * 100 * n)**2: return 3000 - e
    return 300

def places(g, s, k):
    """0 low, 1 middle, 2 high, from exact fractions."""
    n, a, q = s; v = n*q - a*a; out = np.full(g.shape, 1)
    if v == 0: return out
    values, where = np.unique(g, return_inverse=True); got = []
    for t in values.tolist():
        d = n*t - a; z2 = Fraction(d*d, v)
        got.append(0 if d < 0 and z2 >= Fraction(k + 5, 1000)**2 else 2 if d > 0 and z2 >= Fraction(k - 5, 1000)**2 else 1)
    return np.array(got)[where].reshape(g.shape)

def slope_levels(h, widths):
    """0 below 5 degrees, 1 below 6, 2 below 20, 3 from 20, 4 undecided,
    255 without the four neighbours."""
    out = np.full(h.shape, 255); m, n = h.shape
    if m < 3 or n < 3: return out
    e, w, s, u = h[1:-1, 2:], h[1:-1, :-2], h[2:, 1:-1], h[:-2, 1:-1]
    a = np.array(widths, float)[1:-1]
    degrees = np.degrees(np.arctan(np.hypot((e - w) * 5 / a[:, :1], (s - u) * 5 / a[:, 1:])))
    near = min(np.abs(degrees - d).min() for d in (5, 6, 20))
    assert near > 1e-9, 'a slope too near to a limit for floating point'
    level = (degrees >= 5).astype(int) + (degrees >= 6) + (degrees >= 20)
    ok = (e != NONE) & (w != NONE) & (s != NONE) & (u != NONE)
    out[1:-1, 1:-1] = np.where(ok, level, 255); return out

CLASS = {(0, 0): 1, (0, 1): 2, (0, 2): 3, (1, 0): 4, (2, 0): 9, (2, 1): 10, (2, 2): 11}
def classes(inside, p, q, small, large, level):
    out = np.full(inside.shape, 0)
    for (a, b), c in CLASS.items(): out[(p == a) & (q == b)] = c
    mm, mh = (p == 1) & (q == 1), (p == 1) & (q == 2)
    for l, c, d in ((0, 5, 7), (1, 6, 7), (2, 6, 8), (3, 8, 8), (4, 13, 13), (255, 14, 14)): out[mm & (level == l)] = c; out[mh & (level == l)] = d
    out[(small == NONE) | (large == NONE)] = 14
    return np.where(inside, out, 15)

def landforms(h, inside, widths, rings=(5, 10, 62, 67), clip=True, limit=None, level=None):
    h = np.where((h >= -100_000) & (h <= 1_000_000), h, NONE).astype(np.int64)
    own = np.where(inside, h, NONE); seen = own if clip else h
    small, large = (np.where(inside, positions(seen, *k), NONE) for k in (rings[:2], rings[2:]))
    if level is None: level = slope_levels(h, widths)
    k = relief_limit(sums(own)) if limit is None else limit
    s, l = sums(small), sums(large)
    return dict(classes=classes(inside, places(small, s, k), places(large, l, k), small, large, level), small=small, large=large,
                slopes=level, limit=k, sums=(*sums(own), *s, *l))
