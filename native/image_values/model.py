"""The rule for the arithmetic of one image once more, in Python with fractions, written from its words and not from the Vox files. It is a second program
to test against and no proof. values(q) takes the numbers of a line, None for M, and gives those of the answer."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import isqrt
NOTHING, SIZE, TEST, VALUE, LINE, LIMITS, WEIGHT, SCALE = 2, *range(11, 18)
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
    def choice(self, *l):
        v = self.number()
        if v not in l: raise NoQuestion
        return v
    def many(self, what):
        n = self.number()
        if not 0 <= n <= len(self.q): raise NoQuestion
        return [what() for _ in range(n)]
    def numbers(self, n): return [self.number() for _ in range(n)]
    def test(self): return self.value(), self.number(), self.many(self.number)
    def line(self): return self.choice(0, 1), *self.numbers(3)
    def band(self): return self.value(), self.many(self.line), self.numbers(3) if self.choice(0, 1) else None
def read(q):
    w = Words(q); kind = w.choice(1, 2, 3, 4)
    if kind == 1: r = 1, None, [], [], w.many(w.test), []
    elif kind == 2: s = w.numbers(2); r = 2, s, [], [], [], [(1, w.band())]
    elif kind == 3: how = [w.choice(1, 2, 3, 4), w.choice(0, 1), w.choice(0, 1)]; s = w.numbers(2); t = w.many(w.test); r = 3, s, how, [], t, [(1, w.band()), (1, w.band())]
    else: how = [w.choice(0, 1)]; s = w.numbers(2); more = w.numbers(2); t = w.many(w.test); r = 4, s, how, more, t, w.many(lambda: (w.number(), w.band()))
    if w.i != len(w.q): raise NoQuestion
    return r
def nearest(v): return (2 * v.numerator + v.denominator) // (2 * v.denominator)
def off(low, v, high): return v is not None and not low <= v <= high
def refused(r):
    kind, scale, _, more, tests, bands = r; G, T = 10 ** 9, 10 ** 12
    if len(tests) > 4 or any(not 1 <= len(a) <= 16 for _, _, a in tests) or any(len(b[1]) > 3 for _, b in bands) or (kind == 4 and not 1 <= len(bands) <= 8): return SIZE
    if any(off(0, v, 65_535) for q, m, a in tests for v in (q, m, *a)): return TEST
    if any(off(-G, b[0], G) for _, b in bands): return VALUE
    if any(off(1, m, G) or off(-T, c, T) or off(1, d, G) for _, b in bands for _, m, c, d in b[1]): return LINE
    if any(b[2] and (off(-T, b[2][0], T) or off(-T, b[2][1], T) or off(1, b[2][2], G) or b[2][0] > b[2][1]) for _, b in bands): return LIMITS
    if kind == 4 and (any(off(-G, w, G) for w, _ in bands) or off(-T, more[0], T) or off(1, more[1], G)): return WEIGHT
    if scale and any(off(1, v, G) for v in scale): return SCALE
    return 0
def clear(tests):
    parts = [None if v is None else sum(2 ** k for k in range(16) if v // 2 ** k % 2 == 1 == m // 2 ** k % 2) for v, m, _ in tests]
    return 1 if None in parts else 2 if any(p not in a for p, (_, _, a) in zip(parts, tests)) else 0, parts
def value(band):
    y, lines, limits = band
    if y is None: return None, 3
    y = F(y)
    for back, m, c, d in lines: y = (d * y - c) / m if back else (m * y + c) / d
    if limits and not F(limits[0], limits[2]) <= y <= F(limits[1], limits[2]): return None, 4
    return y, 0
def tanh_nearest(x, a, b):
    """nearest(tanh(x) * a / b) for a fraction x that is not below 0. Over 200 digits are right, and beside a half the digits are doubled."""
    if x == 0: return 0
    if x > 5000: return -((b - 2 * a) // (2 * b))                               # the largest k with k - 1/2 below a / b: tanh is below 1 by less than 10^-4000
    for digits in (250, 5000):
        with localcontext() as c:
            c.prec = digits; e = (-2 * Decimal(x.numerator) / x.denominator).exp(); v = (1 - e) / (1 + e) * a / b + Decimal('.5'); k = int(v.to_integral_value('ROUND_FLOOR')); far = min(v - k, k + 1 - v)
            if far > Decimal(10) ** (20 - digits + len(str(a))): return k
    raise ArithmeticError('not decided')
def root_nearest(p, q, a, b):
    """nearest((2 p + 1 - root(S)) / 2 * a / b): with S = n / d, root(S) = root(n d) / d. A first guess from a whole root is moved to the largest k that fits."""
    S = (2 * p + 1) ** 2 - 8 * (p - q); fits = lambda k: (t := 2 * p + 1 - F((2 * k - 1) * b, a)) >= 0 and S <= t * t
    k = nearest((2 * p + 1 - F(isqrt(S.numerator * S.denominator), S.denominator)) / 2 * a / b); step = 1
    while fits(k): k += step; step *= 2
    low = k - step
    while not fits(low): step *= 2; low = k - step
    while k - low > 1: mid = (k + low) // 2; low, k = (mid, k) if fits(mid) else (low, mid)
    return low
def values(q):
    try: r = read(q)
    except NoQuestion: return [NOTHING]
    if no := refused(r): return [no]
    kind, scale, how, more, tests, bands = r; reason, parts = clear(tests)
    if kind == 1: return [0, reason, *parts]
    if reason: return [0, None, reason]
    got = [value(b) for _, b in bands]; a, b = scale; v = [y for y, _ in got]
    for no in (3, 4):
        if any(n == no for _, n in got): return [0, None, no]
    if kind == 2: return [0, nearest(v[0] * a / b), 0]
    if how[-1 if kind == 4 else 1] == 0 and min(v) < 0: return [0, None, 5]
    if kind == 4: return [0, nearest((sum(w * y for (w, _), y in zip(bands, v)) + more[0]) / more[1] * a / b), 0]
    p, q = v
    if how[0] == 3: return [0, None, 7] if (2 * p + 1) ** 2 < 8 * (p - q) else [0, root_nearest(p, q, a, b), 0]
    under = p + q + (F(1, 2) if how[0] == 2 else 0)
    if under == 0: return [0, 0 if how[2] else None, 6]
    if how[0] == 4: return [0, tanh_nearest(((p - q) / under) ** 2, a, b), 0]
    return [0, nearest((p - q) / under * (F(3, 2) if how[0] == 2 else 1) * a / b), 0]
