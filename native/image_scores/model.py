"""The rule for the scores against past years once more, in Python with fractions, written from its words and not from the Vox files. It is a second program to
test against and no proof. values(q) takes the numbers of a line, None for M, and gives those of the answer."""
from fractions import Fraction as F
NOTHING, SIZE, WINDOW, DAY, RAIN, BAND, QUALITY, WEIGHT, LEAST, SCALE = 2, *range(11, 20)
G = 10 ** 9
class NoQuestion(Exception): pass
class Words:
    def __init__(self, q): self.q = q; self.i = 0
    def value(self):
        if self.i == len(self.q): raise NoQuestion
        self.i += 1; return self.q[self.i - 1]
    def number(self):
        v = self.value()
        if v is None: raise NoQuestion
        return v
    def choice(self, *l):
        v = self.number()
        if not 0 <= v < len(l): raise NoQuestion
        return l[v]
    def count(self):
        n = self.number()
        if not 0 <= n <= len(self.q): raise NoQuestion
        return n
    def many(self, what): return [what() for _ in range(self.count())]
    def window(self): return self.number(), self.number()
class Question: pass
def read(q):
    w = Words(q); r = Question(); r.kind = w.number()
    if r.kind in (1, 3):
        r.least = w.number(); r.less = w.choice(0, 1); r.flat = w.choice(None, 0)
        if r.kind == 3: r.short = w.choice('leave', 'none'); r.fine = w.number()
        r.a, r.b = w.number(), w.number(); r.now = w.window(); r.past = w.many(w.window); r.cells = w.many(w.number)
        r.days = w.many(lambda: (w.number(), [w.value() for _ in r.cells]))
    elif r.kind == 2:
        r.inside = w.choice('start', 'days'); r.inside = r.inside if r.inside == 'start' else w.number()
        r.third = w.choice('shortwave', 'green'); r.lo, r.hi = w.number(), w.number(); r.zero = w.choice(None, 0); r.clouds = w.choice('last', 'never', 'all'); r.figure = w.choice('largest', 'mean')
        r.past_clouds = w.choice('count', 'leave'); r.least = w.number(); r.flat = w.choice(None, 0); r.one = w.choice('other', 'none'); r.gone = w.choice('leave', 'zero', 'always'); r.round = w.choice('down', 'nearest')
        r.a, r.b = w.number(), w.number(); r.windows = w.many(w.window); r.starts = w.many(w.number); r.pixels = w.many(lambda: (w.number(), [tuple(w.value() for _ in range(4)) for _ in r.starts]))
    else: raise NoQuestion
    if w.i != len(q): raise NoQuestion
    return r
def off(low, v, high): return v is not None and not low <= v <= high
def bad_window(w): return off(0, w[0], 84_005) or off(0, w[1], 84_005) or off(1, w[1] - w[0], 366)
def bad_days(l): return any(off(0, d, 84_004) for d in l) or any(e <= d for d, e in zip(l, l[1:]))
def refused(r):
    if r.kind != 2:
        if off(1, len(r.cells), 1000) or len(r.days) > 84_005 or off(1, len(r.past), 200): return SIZE
        if any(map(bad_window, [r.now, *r.past])): return WINDOW
        if bad_days([d for d, _ in r.days]): return DAY
        if any(off(0, v, 10 ** 7) for _, l in r.days for v in l): return RAIN
        if any(off(1, w, G) for w in r.cells): return WEIGHT
        if off(2, r.least, 200): return LEAST
        return SCALE if off(1, r.a, G) or off(1, r.b, G) or r.a > 1000 * r.b or r.kind == 3 and off(1, r.fine, 10 ** 12) else 0
    if len(r.starts) > 5000 or off(1, len(r.pixels), 1000) or off(1, len(r.windows), 200) or len(r.starts) * len(r.pixels) > 10 ** 6: return SIZE
    if any(map(bad_window, r.windows)) or r.inside != 'start' and off(1, r.inside, 8): return WINDOW
    if bad_days(r.starts): return DAY
    if any(off(-32_768, v, 32_767) for v in (r.lo, r.hi, *(v for _, l in r.pixels for s in l for v in s[:3]))) or r.lo > r.hi: return BAND
    if any(off(0, s[3], 65_535) for _, l in r.pixels for s in l): return QUALITY
    if any(off(1, w, G) for w, _ in r.pixels): return WEIGHT
    if off(1, r.least, 200): return LEAST
    return SCALE if off(1, r.a, G) or off(1, r.b, G) else 0
def rain(r):
    v, why, *tail, _ = score(r, dict(r.days), r.cells, r.a, r.b); return [v, why, *tail]
def cells(r):
    """The mean of the scores of the cells: the question of each cell alone."""
    S = K = level = 0; lacks = False
    for i, c in enumerate(r.cells):
        v, _, _, _, even = score(r, {d: [l[i]] for d, l in r.days}, [1], r.fine, 1); level += c * even
        if v is None: lacks = True
        else: S += c * v; K += c
    if K == 0: return [None, 1, K, level]
    if lacks and r.short == 'none': return [None, 2, K, level]
    m = F(S * r.a, r.fine * K * r.b) + F(1, 2); return [m.numerator // m.denominator, 0, K, level]
def score(r, rains, weights, a, b):
    """The score in units of b / a, the reason, the past totals that are there, those above 0, and whether the past years are all there, enough and equal."""
    def total(w):
        days = [rains.get(d) for d in range(*w)]
        return None if any(l is None or None in l for l in days) else sum(c * v for l in days for c, v in zip(weights, l))
    x = total(r.now); every = [total(w) for w in r.past]; p = [v for v in every if v is not None]; tail = [len(p), sum(v > 0 for v in p)]; n = len(every)
    if x is None: return [None, 1, *tail, False]
    if None in every: return [None, 2, *tail, False]
    if n < r.least: return [None, 3, *tail, False]
    if len(set(p)) == 1: return [r.flat, 4 if r.flat is None else 0, *tail, True]
    m = F(sum(p), n); V = sum((v - m) ** 2 for v in p) / (n - 1 if r.less else n); D = x - m
    def fits(k): e = F((2 * k - 1) * b, 2 * a); return D >= 0 and D * D >= e * e * V if e > 0 else D >= 0 or D * D <= e * e * V
    high = 1
    while fits(high): high *= 2
    low = -1
    while not fits(low): low *= 2
    while high - low > 1: mid = (low + high) // 2; low, high = (mid, high) if fits(mid) else (low, mid)
    return [low, 0, *tail, False]
def greenness(r):
    def index(u, v):
        if u is None or v is None or not r.lo <= u <= r.hi or not r.lo <= v <= r.hi: return None
        return (None if r.zero is None else F(0)) if u + v == 0 else F(u - v, u + v)
    def clear(q): return q is not None and (d := bin(q + 2 ** 20)[::-1])[2] == '0' == d[10] and d[0] == d[1]
    def belongs(w, f): return w[0] <= f < w[1] if r.inside == 'start' else sum(w[0] <= d < w[1] for d in range(f, f + 8)) >= r.inside
    member = [[belongs(w, f) for f in r.starts] for w in r.windows]
    def condition(images):
        def value(m):
            l = [(v, c) for (v, c), b in zip(images, m) if b and v is not None]; good = [v for v, c in l if c]; every = [v for v, _ in l]
            take, cloudy = (every, False) if r.clouds == 'all' else (good, False) if good or r.clouds == 'never' else (every, bool(every))
            return (max(take) if r.figure == 'largest' else sum(take) / len(take)) if take else None, cloudy
        every = [value(m) for m in member]; season, cloudy = every[-1]; l = [v for v, c in every if v is not None and not (c and r.past_clouds == 'leave')]
        if season is None or len(l) < r.least: return None, cloudy
        if min(l) == max(l): return r.flat, cloudy
        return min(max((season - min(l)) / (max(l) - min(l)), F(0)), F(1)), cloudy
    S = K = C = W = 0
    for w, shots in r.pixels:
        one, c1 = condition([(index(near, red), clear(q)) for red, near, _, q in shots]); two, c2 = condition([(index(third, near) if r.third == 'green' else index(near, third), clear(q)) for _, near, third, q in shots])
        c = min(one, two) if one is not None and two is not None else None if r.one == 'none' else two if one is None else one; W += w
        if c is not None: S += w * c; K += w; C += w if c1 or c2 else 0
    if K == 0: return [0, 0, 0, 0] if r.gone == 'always' else [None, 1, 0, 0]
    v = F(100 * S) / (K if r.gone == 'leave' else W) * r.a / r.b + (F(1, 2) if r.round == 'nearest' else 0); return [v.numerator // v.denominator, 0, K, C]
def values(q):
    try: r = read(q)
    except NoQuestion: return [NOTHING]
    if no := refused(r): return [no]
    return [0, *({1: rain, 2: greenness, 3: cells}[r.kind](r))]
