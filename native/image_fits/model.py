"""The rule for fits by least squares once more, in Python with fractions, written from its words and not from the Vox files. It is a second program to
test against and no proof. values(q) takes the numbers of a line, None for M, and gives those of the answer. The polynomial comes from the normal
equations here, and not from the polynomials p(k) of the rule."""
from fractions import Fraction as F
from functools import lru_cache
from statistics import median
NOTHING, DATES, SIZE, TIME, VALUE, QUALITY, LEAST, SCALE, THRESHOLD, DEGREE, RINGS, AREA = 2, *range(11, 22)
DAY = 86_400_000; G, P, BAND = 10 ** 9, 10 ** 15, 10 ** 40
class NoQuestion(Exception): pass
class Words:
    def __init__(self, q): self.q = list(q); self.i = 0
    def value(self):
        if self.i == len(self.q): raise NoQuestion
        self.i += 1; return self.q[self.i - 1]
    def number(self):
        v = self.value()
        if v is None: raise NoQuestion
        return v
    def choice(self, n):
        v = self.number()
        if not 0 <= v < n: raise NoQuestion
        return v
    def numbers(self, n): return [self.number() for _ in range(n)]
    def many(self, n, what):
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
def read(q):
    w = Words(q); kind = w.number()
    if kind == 1:
        dates = w.numbers(4); cut = w.choice(2); around = w.numbers(2); worst = w.choice(2); fit_to, least = w.numbers(2); zero = w.choice(2); scale = w.numbers(2); n, m = w.numbers(2)
        r = 1, dates, cut, around, worst, fit_to, least, zero, scale, w.many(n, lambda: (w.number(), w.value(), w.value())), w.many(m, lambda: (w.number(), w.value(), w.value()))
    elif kind == 2: threshold, degree = w.numbers(2); start = w.choice(3); r = 2, threshold, degree, start, *w.numbers(2), w.numbers(2), w.many(w.number(), w.value)
    elif kind == 3: r = 3, *w.numbers(2), w.numbers(2), w.numbers(2), w.many(w.number(), lambda: w.numbers(2))
    else: raise NoQuestion
    if w.i != len(w.q): raise NoQuestion
    return r
def nearest(v): v = F(v); return (2 * v.numerator + v.denominator) // (2 * v.denominator)
def off(low, high, *l): return any(v is not None and not low <= v <= high for v in l)
def refused(r):
    if r[0] == 1:
        _, (a, b, s, l), _, around, _, fit_to, least, _, scale, own, modis = r
        if off(0, 84_005, a, b) or off(1, 366, s, l) or off(0, 366, *around) or b < a: return DATES
        if len(range(a, b + 1, s)) > 400 or len(own) > 10_000 or len(modis) > 10_000: return SIZE
        if off(0, 10 ** 13, *(x[0] for x in own + modis)): return TIME
        if off(-BAND, BAND, *(v for x in own for v in x[1:])) or off(-G, G, *(x[1] for x in modis)): return VALUE
        if off(0, 3, fit_to, *(x[2] for x in modis)): return QUALITY
        if off(2, 400, least): return LEAST
        return SCALE if off(1, G, *scale) else 0
    if r[0] == 2:
        _, threshold, degree, _, inner, apart, scale, rings = r
        return (SIZE if off(4, 64, len(rings)) else VALUE if off(-P, P, *rings) else THRESHOLD if off(1, P, threshold) else DEGREE if off(0, 12, degree)
                else RINGS if off(0, 10 ** 6, inner) or off(1, 10 ** 6, apart) else SCALE if off(1, G, *scale) else 0)
    _, cell, least, ratio, area, pairs = r
    return SIZE if off(1, 1000, len(pairs)) else VALUE if off(-P, P, *(v for p in pairs for v in p)) else AREA if off(1, 10 ** 18, cell) else LEAST if off(2, 1000, least) else SCALE if off(1, G, *ratio, *area) else 0
def line(pairs):
    """Slope, offset and square, by the means; None when there is no line, and None for no square."""
    if len({x for x, _ in pairs}) < 2: return None
    n = len(pairs); mx = F(sum(x for x, _ in pairs)) / n; my = F(sum(y for _, y in pairs)) / n
    xx = sum((x - mx) ** 2 for x, _ in pairs); xy = sum((x - mx) * (y - my) for x, y in pairs); yy = sum((y - my) ** 2 for _, y in pairs)
    return xy / xx, my - xy / xx * mx, xy * xy / (xx * yy) if yy else None
def series(r):
    _, (a, b, s, l), cut, (before, after), worst, fit_to, least, zero, (sa, sb), own, modis = r; dates = []
    def index(p, q):
        if p is None or q is None or p < 0 or q < 0: return None
        return F(p - q, p + q) if p + q else F(0) if zero else None
    for d in range(a, b + 1, s):
        stop = min(d + l, b) if cut else d + l; mine = [v for t, p, q in own if d * DAY <= t < stop * DAY and (v := index(p, q)) is not None]
        near = [x for x in modis if (d - before) * DAY <= x[0] < (d + after) * DAY]; green = [F(v) for _, v, _ in near if v is not None]; grades = [F(g) for *_, g in near if g is not None]
        dates.append((median(mine) if mine else None, len(mine), median(green) if green else None, F(3) if not grades else max(grades) if worst else median(grades)))
    pairs = [(x, y) for y, _, x, g in dates if y is not None and x is not None and g <= fit_to]; fit = line(pairs); why = 1 if len(pairs) < least else 2 if fit is None else 0
    out = [len(pairs), why, None, None] if why else [len(pairs), 0, (fit[0] > 0) - (fit[0] < 0), None if fit[2] is None else nearest(10 ** 6 * fit[2])]
    for y, n, x, g in dates:
        if y is not None: out += [nearest(y * sa / sb), 0, 10, n]
        elif x is None: out += [None, 2, None, 0]
        elif why: out += [None, 3, None, 0]
        else: out += [nearest((fit[0] * x + fit[1]) * sa / sb), 1, 8 if g == 0 else 5 if g == 1 else 2 if g >= 2 else 10, 0]
    return out
@lru_cache(None)
def smoother(n, g):
    """The matrix that takes n rings to the values of the best polynomial of degree at most g: V (V' V)^-1 V', with the places counted from the middle."""
    v = [[F(2 * i - n + 1, n) ** k for k in range(g + 1)] for i in range(n)]
    m = [[sum(v[i][a] * v[i][b] for i in range(n)) for b in range(g + 1)] + [v[i][a] for i in range(n)] for a in range(g + 1)]
    for a in range(g + 1):
        p = next(b for b in range(a, g + 1) if m[b][a]); m[a], m[p] = m[p], m[a]; m[a] = [x / m[a][a] for x in m[a]]
        for b in range(g + 1):
            if b != a and m[b][a]: k = m[b][a]; m[b] = [x - k * y for x, y in zip(m[b], m[a])]
    return [[sum(v[i][a] * m[a][g + 1 + j] for a in range(g + 1)) for j in range(n)] for i in range(n)]
@lru_cache(None)
def pieces(n, g):
    """The weights of the rings in the slope of each piece."""
    s = smoother(n, g); out = []
    for j in range(-(-(n - 1) // 3)):
        l = range(3 * j, min(3 * j + 3, n - 1) + 1); mean = F(len(l) - 1, 2); d = sum((i - mean) ** 2 for i in range(len(l))); out.append([sum((i - mean) / d * s[p][c] for i, p in enumerate(l)) for c in range(n)])
    return out
def profile(r):
    _, threshold, degree, start, inner, apart, (a, b), rings = r
    if None in rings: return [None, 1, None, None]
    n = len(rings); m = [sum(w * v for w, v in zip(l, rings)) for l in pieces(n, min(degree, n - 1))]; score = lambda k, j: -sum(m[k:j + 1])
    flag = int(any(score(k, j) >= threshold for k in range(3) for j in range(k + 2, min(k + 5, len(m) - 1) + 1)))
    found = [(-score(k, j), k, -j) for k in ((0,), (2,), (0, 1, 2))[start] for j in range(k, len(m) - 1) if score(k, j) >= threshold]
    if not found: return [None, 2, flag, None]
    s, _, j = min(found); return [inner + 3 * apart * (1 - j), 0, flag, nearest(-s * a / b)]
def cells(r):
    _, cell, least, (ra, rb), (aa, ab), pairs = r; error = F(median([F(abs(x - y)) for x, y in pairs])); fit = line(pairs); why = 1 if len(pairs) < least else 2 if fit is None else 0; out = []
    def figure(v, a, b, why): out.extend([None, why] if why else [nearest(v * a / b), 0])
    figure(why or fit[0], ra, rb, why); figure(why or fit[1], aa, ab, why); figure(0 if why else fit[2], ra, rb, why or (3 if fit[2] is None else 0))
    middle = 0 if why else median([F(y2 - y1, x2 - x1) for x1, y1 in pairs for x2, y2 in pairs if x1 < x2]); x, y = (median([F(p[i]) for p in pairs]) for i in (0, 1))
    figure(middle, ra, rb, why); figure(y - middle * x, aa, ab, why); figure(error, aa, ab, 0); figure(10_000 * error / cell, 1, 1, 0); return out
def values(q):
    try: r = read(q)
    except NoQuestion: return [NOTHING]
    why = refused(r)
    return [why] if why else [0, *(series, profile, cells)[r[0] - 1](r)]
