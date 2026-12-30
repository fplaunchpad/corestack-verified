"""The rule a third time, for the tests: section 2 of rule_7.md with `gamma`, and section 5 of rule_10.md. It is no proof. A line is a list of whole numbers and None for
M. Numbers of 50 digits stand for ln, the gamma distribution, by the series of Stirling, and the normal distribution. Shapes below 1/25 and above 10,001 have reason 5,
as in the program: the rule allows reason 5 below 1 and above 10,000."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb, floor
getcontext().prec = 50
SIZE, WINDOW, DAY, RAIN, WEIGHT, LEAST, SCALE = 11, 12, 13, 14, 17, 18, 19
SMALL = D('1e-45')
def dec(q): return D(q.numerator) / D(q.denominator)
def nearest(v): return floor(v + F(1, 2))
@lru_cache(None)
def bernoulli(n): return F(1) if n == 0 else -sum(comb(n + 1, i) * bernoulli(i) for i in range(n)) / (n + 1)
PI = D('3.14159265358979323846264338327950288419716939937510582097494')
def ln_gamma(a):
    """ln of the gamma function, by the series of Stirling at a + 60."""
    x = a + 60; below = D(1)
    for i in range(60): below *= a + i
    return (x - D('0.5')) * x.ln() - x + (2 * PI).ln() / 2 + sum(dec(bernoulli(2 * i)) / (2 * i * (2 * i - 1) * x ** (2 * i - 1)) for i in range(1, 20)) - below.ln()
def shape(wet):
    m = dec(F(sum(wet), len(wet))); g = m.ln() - sum(D(p).ln() for p in wet) / len(wet)
    return (1 + (1 + 4 * g / 3).sqrt()) / (4 * g)
def gamma_share(a, y):
    """The part of the gamma distribution of the shape a below y."""
    if y > a and y - a - a * (y / a).ln() > 110: return D(1)
    total, term, n = D(0), D(1), 0
    while term > SMALL * total: total += term; n += 1; term *= y / (a + n)
    return total * (a * y.ln() - y - ln_gamma(a + 1)).exp()
@lru_cache(100_000)
def normal(e):
    """N(e) for a fraction e, by the series e + e^3 / 3 + e^5 / 15 + ... of the integral from 0 to e over the curve."""
    if abs(e) > 8: return D(int(e > 0))
    x = dec(abs(e)); total, term, n = D(0), x, 1
    while term > SMALL: total += term; n += 2; term *= x * x / n
    half = total * (-x * x / 2).exp() / (2 * PI).sqrt(); return D('0.5') + (half if e > 0 else -half)
def height(x, past):
    """H, or None for a shape that the program leaves out."""
    wet = [p for p in past if p > 0]; q = F(len(past) - len(wet), len(past)); share = D(0)
    if x > 0:
        a = shape(wet)
        if not D('0.04') <= a <= 10_001: return None
        share = gamma_share(a, a * dec(F(x * len(wet), sum(wet))))
    return min(max(dec(q) + dec(1 - q) * share, D('0.000001')), D('0.999999'))
nearest_edge = [D(1)]  # how near H came to an edge
def index(h, a, b):
    low, high = -5 * a // b - 2, 5 * a // b + 3   # the edge of low is below H, and that of high is above
    while high - low > 1:
        k = (low + high) // 2; e = normal(F((2 * k - 1) * b, 2 * a)); nearest_edge[0] = min(nearest_edge[0], abs(e - h))
        if e <= h: low = k
        else: high = k
    return low
def total(w, weights, days):
    """The total of a window, or None."""
    s = 0
    for d in range(*w):
        if d not in days or None in days[d]: return None
        s += sum(v * u for v, u in zip(weights, days[d]))
    return s
def score(now, past, least, weights, days, a, b):
    x = total(now, weights, days); p = [total(w, weights, days) for w in past]; known = [v for v in p if v is not None]; wet = [v for v in known if v > 0]; numbers = [len(known), len(wet)]
    for why, holds in ((1, x is None), (2, None in p), (3, len(wet) < least), (4, len(set(wet)) == 1)):
        if holds: return [None, why, *numbers]
    h = height(x, p); return [None, 5, *numbers] if h is None else [index(h, a, b), 0, *numbers]
def refused(least, a, b, windows, weights, days, fine=1):
    out = lambda low, v, high: not low <= v <= high
    if out(1, len(weights), 1000) or len(days) > 84_005 or out(1, len(windows) - 1, 200): return SIZE
    if any(out(0, d, 84_005) or out(0, e, 84_005) or out(1, e - d, 366) for d, e in windows): return WINDOW
    numbers = [d for d, *_ in days]
    if any(out(0, d, 84_004) for d in numbers) or any(d >= e for d, e in zip(numbers, numbers[1:])): return DAY
    if any(v is not None and out(0, v, 10 ** 7) for _, *l in days for v in l): return RAIN
    if any(out(1, w, 10 ** 9) for w in weights): return WEIGHT
    if out(2, least, 200): return LEAST
    return SCALE if out(1, a, 10 ** 9) or out(1, b, 10 ** 9) or a > 1000 * b or out(1, fine, 1000) else 0
def parts(l):
    """The windows, the weights and the days behind the arguments, or None."""
    def cut(n, size):
        nonlocal l
        if n is None or n < 0 or len(l) < n * size: raise ValueError
        front, l = l[:n * size], l[n * size:]; return [front[i * size:(i + 1) * size] for i in range(n)]
    try:
        now = cut(1, 2); windows = now + cut(*cut(1, 1)[0], 2); weights = [w for w, in cut(*cut(1, 1)[0], 1)]; days = cut(*cut(1, 1)[0], len(weights) + 1)
    except ValueError: return None
    return None if l or any(None in w for w in windows) or None in weights or any(d is None for d, *_ in days) else (windows, weights, days)
def rain_scores(q):
    """The answer to a line."""
    kind, *q = q or [None]
    if kind not in (4, 5) or len(q) < 5 or None in q[:5]: return [2]
    least, *_, a, b = q[:5]; flags = q[1:3] if kind == 4 else q[1:2]; fine = 1 if kind == 4 else q[2]; read = parts(q[5:])
    if any(f not in (0, 1) for f in flags) or read is None: return [2]
    windows, weights, days = read; no = refused(least, a, b, *read, fine)
    if no: return [no]
    now, *past = windows; table = {d: l for d, *l in days}
    if kind == 4: return [0, *score(now, past, least, weights, table, a, b)]
    cells = [score(now, past, least, [1], {d: [l[i]] for d, l in table.items()}, fine, 1)[:2] for i in range(len(weights))]
    known = [(w, t) for w, (t, why) in zip(weights, cells) if why == 0]; k = sum(w for w, _ in known); reasons = [why for _, why in cells]
    why = 3 if 5 in reasons else 1 if k == 0 else 2 if flags[0] and any(reasons) else 0
    return [0, None if why else nearest(F(sum(w * t for w, t in known) * a, fine * k * b)), why, k, *(v for c in cells for v in c)]
