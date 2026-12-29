"""rule_5.md as a small program in exact fractions, to check the examples and to compare with the project. It refuses nothing: the refusals are in refuse.py."""
from fractions import Fraction as F
import decimal, math
M = None
nearest = lambda v: math.floor(v + F(1, 2))
UNIT, MILLIONTHS, TENTHOUSANDTHS = (1, 0, 1), (1, 0, 10**6), (1, 0, 10**4)
SR = (275, -2_000_000, 10**7); HEAT = (341_802, 14_900_000_000, 10**8)
SLOPE = {'OLI': [103501, 100921, 101991, 114061, 104351, 105271], 'MSI': [110601, 99091, 105681, 100450, 103611, 104011]}
OFFSET = {'OLI': [-550, -80, -210, -1630, -450, 261], 'MSI': [-1390, 411, -240, -760, 411, 861]}
BLUE, GREEN, RED, NIR, SWIR1, SWIR2 = range(6)
def to_etm(sensor, band): return ('back', SLOPE[sensor][band], OFFSET[sensor][band], 10**5)
def forth(m, b, d): return ('forth', m, b, d)


def clear(tests):
    """tests: (value, mask, allowed). The reason: 0, 1, 2; and the bits of each test"""
    bits = [M if v is M else v & mask for v, mask, _ in tests]
    return (1 if M in bits else 2 if any(b not in t[2] for b, t in zip(bits, tests)) else 0), bits


def value(x, lines=(), limits=None):
    """a fraction or M, and the reason 0, 3 or 4"""
    if x is M: return M, 3
    y = F(x)
    for way, m, b, d in lines: y = (m * y + b) / d if way == 'forth' else (d * y - b) / m
    return (y, 0) if limits is None or F(limits[0], limits[2]) <= y <= F(limits[1], limits[2]) else (M, 4)


def bands_of(tests, bands, below):
    why = clear(tests)[0]
    if why: return M, why
    v = [value(*b) for b in bands]
    for r in (3, 4):
        if any(w == r for _, w in v): return M, r
    v = [y for y, _ in v]
    return (M, 5) if below == 'none' and min(v) < 0 else (v, 0)


def tanh(q, digits=60):
    """tanh of a fraction, to about `digits` digits"""
    with decimal.localcontext() as c:
        c.prec = digits + 20; x = decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator)
        if x > 200: return F(1)
        e = (2 * x).exp(); return F((e - 1) / (e + 1))


def index(kind, tests, p, q, below='none', zero='zero', a=10**6, b=1):
    v, why = bands_of(tests, (p, q), below)
    if why: return M, why
    p, q = v; s = p + q + (F(1, 2) if kind == 'soil' else 0)
    if kind == 'modified':
        n, r = p, q; S = (2 * n + 1)**2 - 8 * (n - r)
        if S < 0: return M, 7
        # the largest k with root S <= T, T = 2n + 1 - (2k - 1) b / a
        fits = lambda k: (lambda T: T >= 0 and S <= T * T)(2 * n + 1 - F((2 * k - 1) * b, a))
        lo, hi = -1, 1
        while not fits(lo): lo *= 2
        while fits(hi): hi *= 2
        while hi - lo > 1: k = (lo + hi) // 2; lo, hi = (k, hi) if fits(k) else (lo, k)
        return lo, 0
    if s == 0: return (0 if zero == 'zero' else M), 6
    d = (p - q) / s * (F(3, 2) if kind == 'soil' else 1)
    if kind == 'kernel':
        if d == 0: return 0, 0
        v = tanh(d * d) * a / b; k = nearest(v)
        assert abs(v - k + F(1, 2)) > F(1, 10**30) and abs(k + F(1, 2) - v) > F(1, 10**30); return k, 0
    return nearest(d * a / b), 0


def mixture(tests, bands, weights, c, d, below='none', a=10**6, b=1):
    v, why = bands_of(tests, bands, below)
    return (M, why) if why else (nearest((sum(w * y for w, y in zip(weights, v)) + c) / d * a / b), 0)
