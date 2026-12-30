"""Sections 2, 3 and 7 of the rule once more, in Python with fractions, written from its words and not from the Vox files. It is a second program to test against
and no proof. shape_chains(q) takes the numbers of a line, None for M, and gives the numbers of its answer."""
import decimal, functools, math
from fractions import Fraction as F
NOTHING, ARGUMENT, SIZE, RANGE = 2, 11, 12, 13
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
    def many(self, what, n=None):
        n = self.number() if n is None else n
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
    def place(self):
        x = self.value(); return None if x is None else (x, self.number())
    def corner(self): return self.number(), self.number()
    def outline(self, n=None): return self.many(lambda: self.many(lambda: self.many(self.corner)), n)
    def land(self):
        n = self.value(); return None if n is None else self.outline(n)
    def shed(self): return self.number(), self.outline()
    def end(self):
        if self.i != len(self.q): raise NoQuestion
def nearest(v): return math.floor(v + F(1, 2))
def things(o): return sum(1 + sum(1 + len(r) for r in p) for p in o)
def off(c): return not (abs(c[0]) <= 180 * DEGREE and abs(c[1]) <= 60 * DEGREE)
def far(o): return any(off(c) for p in o for r in p for c in r)
def refuse(why, when):
    if when: raise Refused(why)

# {1 The area on the ground}
@functools.cache
def cell(j):
    """K of strip j, in decimals of 60 digits: the sine by its series and artanh by the logarithm."""
    with decimal.localcontext() as c:
        c.prec = 60; D = decimal.Decimal; pi = D('3.14159265358979323846264338327950288419716939937510582097494')
        a = D(6378137); f = 1 / D('298.257223563'); e2 = f * (2 - f); e = e2.sqrt()
        def sine(x):
            s = t = x; k = 1
            while abs(t) > D(10) ** -55: t = -t * x * x / ((k + 1) * (k + 2)); k += 2; s += t
            return s
        def z(t): return (t / (1 - e2 * t * t) + ((1 + e * t) / (1 - e * t)).ln() / 2 / e) / 2
        s, n = (z(sine(D(k) * pi / 18000)) for k in (j, j + 1)); return int((10 ** 4 * pi / 180000 * a * a * (1 - e2) * (n - s)).quantize(D(1), decimal.ROUND_HALF_UP))
def sides(o): return [(k, r[i], r[(i + 1) % len(r)]) for k, p in enumerate(o) for r in p for i in range(len(r))]
def area(o):
    """Between two heights at which no side begins, ends or crosses another, what is in is a row of trapezia: its width in the middle, times the height."""
    l = [(k, a, b) if a[1] < b[1] else (k, b, a) for k, a, b in sides(o) if a[1] != b[1]]; cuts = {c[1] for _, a, b in l for c in (a, b)}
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

# {1 Section 2}
def large_enough(source, least, lands, stored):
    drawn = [None if o is None else area(o) for o in lands]; column = any(d and s is not None for d, s in zip(drawn, stored)); left, out = [], []
    for i, (d, s) in enumerate(zip(drawn, stored), 1):
        if d is None: out += [1, None]; continue
        if d == 0: out += [2, None]; continue
        a = d if source == 2 else (d if s is None else s) if source == 1 else s if column else d
        if a is None: out += [3, None]; continue
        if a > least: left.append(i)
        out += [0 if a > least else 4, nearest(a)]
    return [len(left), *left, *out]

# {1 Section 3}
def inside(p, o):
    def ring(r):
        n = 0
        for i, a in enumerate(r):
            b = r[(i + 1) % len(r)]
            if (a[1] > p[1]) != (b[1] > p[1]): n += a[0] + F((p[1] - a[1]) * (b[0] - a[0]), b[1] - a[1]) > p[0]
        return n % 2
    return any(sum(map(ring, part)) % 2 for part in o)
def touches(p, o):
    def on(a, b): return (b[0] - a[0]) * (p[1] - a[1]) == (b[1] - a[1]) * (p[0] - a[0]) and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
    return inside(p, o) or any(on(a, b) for _, a, b in sides(o))
def centre(o):
    """The areas and first moments of the rings, each taken as positive; the first of a part is added and the others are taken away."""
    A = X = Y = 0
    for p in o:
        for i, r in enumerate(p):
            c = [(a, b, a[0] * b[1] - b[0] * a[1]) for a, b in zip(r, r[1:] + r[:1])]; s = sum(k for *_, k in c); g = (s > 0) - (s < 0); g = -g if i else g
            A += g * s; X += g * sum((a[0] + b[0]) * k for a, b, k in c); Y += g * sum((a[1] + b[1]) * k for a, b, k in c)
    return [None, None] if A <= 0 else [nearest(F(v * 10 ** 9, 3 * A * DEGREE)) for v in (X, Y)]
def regions(lines):
    out = {}
    for n, o in lines: out[n] = out.get(n, []) + o
    return out
def village(pick, among, lines, homes, wells):
    def found(p, r):
        if p is None: return [3, 0]
        l = [n for n, o in r.items() if (touches if pick else inside)(p, o)]; return [2, 0] if not l else [1, l[0] if pick else min(l)]
    r = regions(lines); of_homes = [found(p, r) for p in homes]; chosen = {n for s, n in of_homes if s == 1}; some = regions([(n, o) for n, o in lines if n in chosen])
    return [*(x for f in of_homes for x in f), len(chosen), *(x for n in sorted(some) for x in (n, *centre(some[n]))), *centre([p for n, o in lines if n in chosen for p in o]), *(x for p in wells for x in found(p, r if among else some))]

def answer(q):
    w = Words(q); kind = w.number()
    if kind == 2:
        source, least = w.number(), w.number(); lands = w.many(w.land); stored = w.many(w.value); w.end()
        refuse(ARGUMENT, not (0 <= source <= 2 and 0 <= least <= 10 ** 17)); some = [o for o in lands if o is not None]; refuse(SIZE, len(lands) > 10 ** 6 or len(stored) != len(lands) or sum(map(things, some)) > 10 ** 8)
        refuse(RANGE, any(map(far, some)) or any(s is not None and not 0 <= s <= 10 ** 17 for s in stored)); return [0, *large_enough(source, least, lands, stored)]
    if kind == 3:
        pick, among = w.number(), w.number(); lines = w.many(w.shed); homes, wells = w.many(w.place), w.many(w.place); w.end()
        refuse(ARGUMENT, not (0 <= pick <= 1 and 0 <= among <= 1)); refuse(SIZE, max(map(len, (lines, homes, wells))) > 10 ** 7 or sum(things(o) for _, o in lines) > 10 ** 8)
        refuse(RANGE, any(not 1 <= n <= 10 ** 9 or far(o) for n, o in lines) or any(p is not None and off(p) for p in homes + wells)); return [0, *village(pick, among, lines, homes, wells)]
    raise NoQuestion
def shape_chains(q):
    try: return answer(q)
    except NoQuestion: return [NOTHING]
    except Refused as r: return [r.args[0]]
