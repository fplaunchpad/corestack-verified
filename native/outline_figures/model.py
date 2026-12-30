"""Sections 2 and 3 of the rule once more, in Python, written from its words and not from the Vox files. It is a second program to test against and no proof.
outline_figures(q) takes the numbers of a line, None for M, and gives the numbers of its answer."""
import decimal, functools, math
from fractions import Fraction as F
NOTHING, ARGUMENT, SIZE, RANGE, CENTRE = 2, 11, 12, 13, 14
DEGREE = 10 ** 15; STRIP = DEGREE // 100
class NoQuestion(Exception): pass
class Refused(Exception): pass
class Words:
    def __init__(self, q): self.q = q; self.i = 0
    def value(self):
        if self.i == len(self.q): raise NoQuestion
        self.i += 1; return self.q[self.i - 1]
    def number(self):
        v = self.value()
        if v is None: raise NoQuestion
        return v
    def many(self, what):
        n = self.number()
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
    def place(self):
        x = self.value(); return None if x is None else (x, self.number())
    def corner(self): return self.number(), self.number()
    def outline(self): return self.many(lambda: self.many(lambda: self.many(self.corner)))
    def end(self):
        if self.i != len(self.q): raise NoQuestion
def nearest(v): return math.floor(v + F(1, 2))
def things(o): return sum(1 + sum(1 + len(r) for r in p) for p in o)
def off(c): return not (abs(c[0]) <= 180 * DEGREE and abs(c[1]) <= 60 * DEGREE)
def far(o): return any(off(c) for p in o for r in p for c in r)
def refuse(why, when):
    if when: raise Refused(why)
def edges(r): return list(zip(r, r[1:] + r[:1]))

def middle(o):
    """The exact centre, or None: the first ring of a part counts as it is, and the others are taken away."""
    A = X = Y = 0
    for p in o:
        for i, r in enumerate(p):
            c = [(a, b, a[0] * b[1] - b[0] * a[1]) for a, b in edges(r)]; s = sum(k for *_, k in c); g = (s > 0) - (s < 0); g = -g if i else g
            A += g * s; X += g * sum((a[0] + b[0]) * k for a, b, k in c); Y += g * sum((a[1] + b[1]) * k for a, b, k in c)
    return None if A <= 0 else (F(X, 3 * A), F(Y, 3 * A))
def shown(c): return [None, None] if c is None else [nearest(v * 10 ** 9 / DEGREE) for v in c]

# {1 Section 2}
SIDES = {(0, 0): 0, (0, 1): 1, (1, 1): 2, (1, 0): 3, (1, -1): 4, (0, -1): 5, (-1, -1): 6, (-1, 0): 7, (-1, 1): 8}
def sides(single, region, places):
    c = middle([p for o in region for p in o]); out = []
    for p in places:
        if c is None: out += [None, 5]; continue
        if p is None: out += [None, 4]; continue
        d = tuple((v > m) - (v < m) for v, m in zip(p, c)); out += [0 if 0 in d and not single else SIDES[d], 0]
    return out + shown(c)

# {1 Section 3}
@functools.cache
def scales(lat):
    """kx and ky at a latitude in 10^-9 degree, by the formulas of zones section 2 with 60 digits."""
    with decimal.localcontext() as c:
        c.prec = 60; dec = decimal.Decimal; pi = dec('3.14159265358979323846264338327950288419716939937510582097494'); p = pi * dec(lat) / 180 / 10 ** 9; term = cos = dec(1)
        for k in range(1, 40): term = -term * p * p / ((2 * k - 1) * 2 * k); cos += term
        f = 1 / dec('298.257223563'); e = f * (2 - f); w = 1 - e * (1 - cos * cos); a = pi / 180 * 6378137000; up = lambda v: int((v + dec('0.5')).to_integral_value(decimal.ROUND_FLOOR))
        return up(a * cos / w.sqrt()), up(a * (1 - e) / (w * w.sqrt()))
@functools.cache
def cell(j):
    """K of strip j: the sine by its series and artanh by the logarithm."""
    with decimal.localcontext() as c:
        c.prec = 60; D = decimal.Decimal; pi = D('3.14159265358979323846264338327950288419716939937510582097494'); a = D(6378137); f = 1 / D('298.257223563'); e2 = f * (2 - f); e = e2.sqrt()
        def sine(x):
            s = t = x; k = 1
            while abs(t) > D(10) ** -55: t = -t * x * x / ((k + 1) * (k + 2)); k += 2; s += t
            return s
        def z(t): return (t / (1 - e2 * t * t) + ((1 + e * t) / (1 - e * t)).ln() / 2 / e) / 2
        s, n = (z(sine(D(k) * pi / 18000)) for k in (j, j + 1)); return int((10 ** 4 * pi / 180000 * a * a * (1 - e2) * (n - s)).quantize(D(1), decimal.ROUND_HALF_UP))
def area(o):
    """Between two heights at which no side begins, ends or crosses another, what is in is a row of trapezia: its width in the middle, times the height."""
    l = [(k, *sorted((a, b), key=lambda c: c[1])) for k, p in enumerate(o) for r in p for a, b in edges(r) if a[1] != b[1]]; cuts = {c[1] for _, a, b in l for c in (a, b)}
    if not cuts: return F(0)
    low, high = min(cuts), max(cuts)
    for i, (_, a, b) in enumerate(l):
        for _, c, d in l[i + 1:]:
            u, v = (b[0] - a[0], b[1] - a[1]), (d[0] - c[0], d[1] - c[1]); w = u[0] * v[1] - u[1] * v[0]
            if w: y = a[1] + F((c[0] - a[0]) * v[1] - (c[1] - a[1]) * v[0], w) * u[1]; max(a[1], c[1]) < y < min(b[1], d[1]) and cuts.add(y)
    cuts = sorted(cuts | {j * STRIP for j in range(low // STRIP + 1, (high - 1) // STRIP + 1)}); total = F(0)
    for s, n in zip(cuts, cuts[1:]):
        y = F(s + n) / 2; at = sorted((a[0] + (y - a[1]) * F(b[0] - a[0], b[1] - a[1]), k) for k, a, b in l if a[1] <= s and n <= b[1]); odd = set(); wide = 0
        for (x, k), (x2, _) in zip(at, at[1:]):
            odd ^= {k}
            if odd: wide += x2 - x
        total += wide * (n - s) * cell(s // STRIP)
    return total * 100_000 / DEGREE ** 2
def length(a, b, kx, ky):
    """In thousandths of a mm: the whole number nearest to the root of n / 10^24."""
    n = ((b[0] - a[0]) * kx) ** 2 + ((b[1] - a[1]) * ky) ** 2; return (math.isqrt(4 * n) + 10 ** 12) // (2 * 10 ** 12)
PI = 3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067  # 10^99 times pi, less than 1 too small
def compactness(p, a):
    """The nearest whole number to 10 P / (2 root (pi A)) for P in mm. [r] is the whole root of 100 P^2 / (10^6 pi A), and the number that is asked is [r] or one of the halves beside it."""
    def fits(k): return (2 * k - 1) ** 2 * PI * a * 10 ** 6 <= 100 * p * p * 10 ** 99
    r = math.isqrt(100 * p * p * 10 ** 99 // (PI * a * 10 ** 6)); return max((k for k in (r // 2, r // 2 + 1) if k > 0 and fits(k)), default=0)
def compact(drawn, o, stored):
    c = middle(o); refuse(CENTRE, c is None); east, north = shown(c); corners = [c for p in o for r in p for c in r]
    refuse(CENTRE, off((east * 10 ** 6, north * 10 ** 6)) or any(max(v) - min(v) > 2 * DEGREE for v in zip(*corners))); kx, ky = scales(north)
    p = sum(length(a, b, kx, ky) for part in o for r in part for a, b in edges(r)); a = nearest(area(o)) if drawn else stored
    return [*([None, 4] if a is None else [None, 5] if a == 0 else [compactness(p, a), 0]), nearest(F(p, 1000)), a, east, north, kx, ky]

def answer(q):
    w = Words(q); kind = w.number()
    if kind == 2:
        axis = w.number(); region = w.many(w.outline); places = w.many(w.place); w.end(); refuse(ARGUMENT, not 0 <= axis <= 1)
        refuse(SIZE, not 1 <= len(region) <= 10 ** 6 or len(places) > 10 ** 6 or sum(map(things, region)) > 10 ** 8); refuse(RANGE, any(map(far, region)) or any(p is not None and off(p) for p in places)); return [0, *sides(axis, region, places)]
    if kind == 3:
        drawn = w.number(); o = w.outline(); stored = w.value(); w.end(); refuse(ARGUMENT, not 0 <= drawn <= 1); refuse(SIZE, things(o) > 10 ** 8)
        refuse(RANGE, far(o) or stored is not None and not 0 <= stored <= 10 ** 14); return [0, *compact(drawn, o, stored)]
    raise NoQuestion
def outline_figures(q):
    try: return answer(q)
    except NoQuestion: return [NOTHING]
    except Refused as r: return [r.args[0]]
