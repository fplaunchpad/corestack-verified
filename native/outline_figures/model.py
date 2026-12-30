"""Sections 2, 3 and 4 of the rule once more, in Python, written from its words and not from the Vox files. It is a second program to test against and no proof.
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

# {1 Section 4}
def rim(m, n):
    """The smallest convex shape that holds the corners of the margin, against the clock."""
    l = [(nearest(F(m * (n * n - j * j), n * n + j * j)), nearest(F(2 * m * n * j, n * n + j * j))) for j in range(n)]; return hull([c for x, y in l for c in ((x, y), (-y, x), (-x, -y), (y, -x))])
def turn(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def hull(l):
    l = sorted(set(l)); out = []
    if len(l) < 3: return l
    for way in (l, l[::-1]):
        part = []
        for c in way:
            while len(part) > 1 and turn(part[-2], part[-1], c) <= 0: part.pop()
            part.append(c)
        out += part[:-1]
    return out
def box_of(l): x, y = zip(*l); return min(x), min(y), max(x), max(y)
def meet(a, b): return a[0] <= b[2] and b[0] <= a[2] and a[1] <= b[3] and b[1] <= a[3]
def pieces(m, n, o):
    if not m: return []
    d = rim(m, n); return [hull([(x + a, y + b) for x, y in d for a, b in e]) for p in o for r in p for e in edges(r)]
def in_part(p, x, y): return sum(1 for r in p for a, b in edges(r) if (a[1] <= y) != (b[1] <= y) and x < a[0] + (y - a[1]) * F(b[0] - a[0], b[1] - a[1])) % 2 == 1
def in_piece(h, x, y): return all(turn(a, b, (x, y)) >= 0 for a, b in edges(h))
def in_wide(o, wings, x, y): return any(in_part(p, x, y) for p in o) or any(in_piece(h, x, y) for h in wings)
def edge_in(o, wings, a, b):
    """The way from a to b is cut where it meets the line of an edge. Between two cuts nothing changes, so the middle speaks for all."""
    if a == b: return False
    here = box_of([a, b]); wings = [h for h in wings if meet(here, box_of(h))]; cuts = {F(0), F(1)}; u = b[0] - a[0], b[1] - a[1]
    for c, d in [e for p in o for r in p for e in edges(r)] + [e for h in wings for e in edges(h)]:
        v = d[0] - c[0], d[1] - c[1]; w = u[0] * v[1] - u[1] * v[0]
        if w: t = F((c[0] - a[0]) * v[1] - (c[1] - a[1]) * v[0], w); 0 < t < 1 and cuts.add(t)
        for s in (c, d):
            if u[1]: t = F(s[1] - a[1], u[1]); 0 < t < 1 and cuts.add(t)
    cuts = sorted(cuts); return any(in_wide(o, wings, a[0] + t * u[0], a[1] + t * u[1]) for t in ((s + e) / 2 for s, e in zip(cuts, cuts[1:])))
def shared(p, o, wings):
    """What two shapes have in common: both areas less the area of the points that are in one of them."""
    c = [c for part in p for r in part for c in r]
    if not c: return F(0)
    here = box_of(c); w = [q for q in o if any(q) and meet(here, box_of([c for r in q for c in r]))] + [[h] for h in wings if meet(here, box_of(h))]; return area(p) + area(w) - area(p + w) if w else F(0)
def named(margin, turns, order, least, top, unit, o, polygons, ridges, places):
    w = pieces(margin, turns, o); areas = [shared(p, o, w) for p in polygons]; large = [i for i, a in enumerate(areas) if a >= least]
    if order == 0: large.sort(key=lambda i: -areas[i])
    first, left = large[:top], large[top:]; cut = order == 0 and bool(first) and bool(left) and areas[first[-1]] == areas[left[0]]
    return [len(large), int(cut), len(first), *(v for i in first for v in (i + 1, nearest(areas[i]), nearest(areas[i] / unit))), *map(nearest, areas),
            *(int(any(edge_in(o, w, a, b) for part in l for a, b in zip(part, part[1:]))) for l in ridges), *(v for p in places for v in ((None, 4) if p is None else (int(in_wide(o, w, *p)), 0)))]

def answer(q):
    w = Words(q); kind = w.number()
    if kind == 2:
        axis = w.number(); region = w.many(w.outline); places = w.many(w.place); w.end(); refuse(ARGUMENT, not 0 <= axis <= 1)
        refuse(SIZE, not 1 <= len(region) <= 10 ** 6 or len(places) > 10 ** 6 or sum(map(things, region)) > 10 ** 8); refuse(RANGE, any(map(far, region)) or any(p is not None and off(p) for p in places)); return [0, *sides(axis, region, places)]
    if kind == 3:
        drawn = w.number(); o = w.outline(); stored = w.value(); w.end(); refuse(ARGUMENT, not 0 <= drawn <= 1); refuse(SIZE, things(o) > 10 ** 8)
        refuse(RANGE, far(o) or stored is not None and not 0 <= stored <= 10 ** 14); return [0, *compact(drawn, o, stored)]
    if kind == 4:
        margin, turns, order, least, top, unit = (w.number() for _ in range(6)); o = w.outline(); polygons = w.many(w.outline); ridges = w.outline(); places = w.many(w.place); w.end()
        refuse(ARGUMENT, not (0 <= margin <= 10 ** 13 and 1 <= turns <= 64 and 0 <= order <= 1 and 1 <= least <= 10 ** 17 and 0 <= top <= 10 ** 6 and 1 <= unit <= 10 ** 9))
        refuse(SIZE, max(len(polygons), len(ridges), len(places)) > 10 ** 6 or things(o) + sum(map(things, polygons)) + things(ridges) - len(ridges) > 10 ** 8)
        refuse(RANGE, any(off((x + a, y + b)) for p in o for r in p for x, y in r for a in (-margin, margin) for b in (-margin, margin)) or any(map(far, polygons)) or far(ridges) or any(p is not None and off(p) for p in places))
        return [0, *named(margin, turns, order, least, top, unit, o, polygons, ridges, places)]
    raise NoQuestion
def outline_figures(q):
    try: return answer(q)
    except NoQuestion: return [NOTHING]
    except Refused as r: return [r.args[0]]
