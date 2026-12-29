"""The rule a third time, for the tests: section 5 of rule_8.md with fractions, and with 80 decimal digits for ln, sin and the normal distribution. It is no proof.
The means are taken over all pairs and threes for up to 12 sums, and by the sorted list for more. A line is a list of whole numbers and None for M."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
getcontext().prec = 80
SIZE, YEAR, BALANCE, LEAST, SCALE, FAR = range(11, 17)
def dec(q): return D(q.numerator) / D(q.denominator)
def turned(k):
    """The arc whose tangent is 1 / k."""
    total, term, n = D(0), D(1) / k, 1
    while abs(term) > D(10) ** -85: total += term / n; term /= -k * k; n += 2
    return total
PI = 16 * turned(5) - 4 * turned(239)
def sine(x):
    total, term, n = D(0), x, 1
    while abs(term) > D(10) ** -85: total += term; term *= -x * x / ((n + 1) * (n + 2)); n += 2
    return total
@lru_cache(None)
def edge(e):
    """ln (N(e) / (1 - N(e))) for a fraction e, by the series e + e^3/3 + e^5/15 + ... of the integral from 0 to e over the curve."""
    if e < 0: return -edge(-e)
    x = dec(e); total, term, n = D(0), x, 1
    while term > D(10) ** -80: total += term; term *= x * x / (n + 2); n += 2
    half = total * (-x * x / 2).exp() / (2 * PI).sqrt(); return ((D(1) / 2 + half) / (D(1) / 2 - half)).ln()
def means(l):
    m = len(l)
    if m <= 12:
        pairs = [abs(x - y) for x, y in combinations(l, 2)]; threes = [z - 2 * y + x for x, y, z in map(sorted, combinations(l, 3))]
        return F(sum(l), m), F(sum(pairs), 2 * len(pairs)), F(sum(threes), 3 * len(threes))
    x = sorted(l); b0 = F(sum(x), m); b1 = F(sum(i * v for i, v in enumerate(x)), m * (m - 1)); b2 = F(sum(i * (i - 1) * v for i, v in enumerate(x)), m * (m - 1) * (m - 2))
    return b0, 2 * b1 - b0, 6 * b2 - 6 * b1 + b0
def curve(l, least):
    """The reason why there is no curve, or the three means with ln (pi t / sin (pi t))."""
    if len(l) < least: return 2
    if len(set(l)) == 1: return 3
    if any(l.count(v) == len(l) - 1 for v in set(l)): return 4
    l1, l2, l3 = means(l); t = l3 / l2; assert -1 < t < 1; return l1, l2, t, (PI * dec(t) / sine(PI * dec(t))).ln() if t else D(0)
closest = D(1)  # how near E came to an edge
def index(s, c, a, b, far):
    global closest
    l1, l2, t, bend = c; y = F(s - l1) / l2; r = 1 + t * y
    if t and r <= 0: return (-far if t > 0 else far), 0, 1
    height = (bend + dec(r).ln()) / dec(t) if t else dec(y)
    low, high = -far - 1, far + 2  # the edge of low is reached, or there is none, and that of high is not
    while high - low > 1:
        k = (low + high) // 2; g = edge(F((2 * k - 1) * b, 2 * a)); closest = min(closest, abs(g - height))
        if g <= height: low = k
        else: high = k
    return max(-far, min(far, low)), 0, int(not -far <= low <= far)
def refused(q):
    first, since, until, least, a, b, far = q[:7]; v = q[7:]
    if len(v) % 12 != 6 or not 18 <= len(v) <= 2406: return SIZE
    if not (1 <= first <= 9000 and 1 <= since <= until <= 9999): return YEAR
    if any(x is not None and abs(x) > 10 ** 9 for x in v): return BALANCE
    if not 4 <= least <= 200: return LEAST
    if not (1 <= a <= 1000 and 1 <= b <= 1000): return SCALE
    return 0 if 1 <= far and far * b <= 8 * a else FAR
def values(q):
    if len(q) < 7 or None in q[:7]: return [2]
    if no := refused(q): return [no]
    first, since, until, least, a, b, far = q[:7]; v = q[7:]; months = len(v); out = [0]
    for k, shown in ((1, range(months - 6)), (3, range(2, months - 6, 3)), (12, range(17, months, 12))):
        sums = [None if i < k - 1 or None in v[i - k + 1:i + 1] else sum(v[i - k + 1:i + 1]) for i in range(months)]; curves = {}
        for i in shown:
            c = i % 12; l = [sums[j] for j in range(c, months, 12) if sums[j] is not None and since <= first + j // 12 <= until]
            if c not in curves: curves[c] = curve(l, least)
            e = (None, 1, 0) if sums[i] is None else (None, curves[c], 0) if isinstance(curves[c], int) else index(sums[i], curves[c], a, b, far); out += [*e, len(l)]
    return out
