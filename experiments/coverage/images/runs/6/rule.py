"""The two rules rule_6.md and rule_7.md in Python, in exact fractions. The author of a second program should not open it.
`M` is a missing value. A refusal is the exception Refused with its name."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
import functools, math
M = None
getcontext().prec = 70


class Refused(Exception): pass


def need(name, *ok):
    if not all(ok): raise Refused(name)


def nearest(v): return math.floor(F(v) + F(1, 2))
def whole(x, lo, hi): return isinstance(x, int) and lo <= x <= hi
def scaled(v, s): return nearest(F(v) * s[0] / s[1])
def good_scale(s): return whole(s[0], 1, 10**9) and whole(s[1], 1, 10**9)


def median(v):
    v = sorted(v); k = len(v)
    return F(v[(k - 1) // 2] + v[k // 2]) / 2


def line(pairs):
    """slope and intercept of the line by least squares; None when all x are equal or there is no pair"""
    n = len(pairs); sx = sum(F(x) for x, _ in pairs); sy = sum(F(y) for _, y in pairs)
    d = n * sum(F(x) * x for x, _ in pairs) - sx * sx
    if d == 0: return None
    m = (n * sum(F(x) * y for x, y in pairs) - sx * sy) / d
    return m, (sy - m * sx) / n


# ---------------------------------------------------------------- rule 6, section 3: a series filled from another one
def index(p, q, zero):
    if p is M or q is M or p < 0 or q < 0: return M
    return F(p - q, p + q) if p + q else (F(0) if zero == 'zero' else M)


def fill(A, B, S, L, end, images, other, before=8, after=8, quality='median', fit_to=3, least=2, zero='none', scale=(10**6, 1)):
    day = 86400000
    need('Dates', whole(A, 0, 84005), whole(B, 0, 84005), A <= B, whole(S, 1, 366), whole(L, 1, 366), whole(before, 0, 366), whole(after, 0, 366))
    n = (B - A) // S + 1; need('Size', n <= 400, len(images) <= 10000, len(other) <= 10000)
    need('Time', *(whole(i[0], 0, 10**13) for i in images + other))
    need('Value', *(x is M or whole(x, -10**15, 10**15) for i in images for x in i[1:]), *(i[1] is M or whole(i[1], -10**9, 10**9) for i in other))
    need('Quality', *(i[2] is M or whole(i[2], 0, 3) for i in other), whole(fit_to, 0, 3))
    need('Least', whole(least, 2, 400)); need('Scale', good_scale(scale))
    rows = []
    for k in range(n):
        d = A + k * S; stop = d + L if end == 'whole' else min(d + L, B)
        own = [v for t, p, q in images if d * day <= t < stop * day for v in [index(p, q, zero)] if v is not M]
        near = [(v, q) for t, v, q in other if (d - before) * day <= t < (d + after) * day]
        x = [v for v, _ in near if v is not M]; g = [q for _, q in near if q is not M]
        rows.append((median(own) if own else M, len(own), median(x) if x else M, (median(g) if quality == 'median' else F(max(g))) if g else F(3)))
    pairs = [(x, y) for y, _, x, g in rows if y is not M and x is not M and g <= fit_to]
    f = line(pairs) if len(pairs) >= least else None; why = 0 if f else 1 if len(pairs) < least else 2
    out = []
    for y, k, x, g in rows:
        if y is not M: out.append((scaled(y, scale), 0, 10, k))
        elif x is M: out.append((M, 2, M, 0))
        elif f is None: out.append((M, 3, M, 0))
        else: out.append((scaled(f[0] * x + f[1], scale), 1, 8 if g == 0 else 5 if g == 1 else 2 if g >= 2 else 10, 0))
    r2 = M
    if f:
        c = agreement_parts(pairs); r2 = M if c[2] == 0 else nearest(10**6 * c[0]**2 / (c[1] * c[2]))
    return out, (len(pairs), why, M if f is None else (f[0] > 0) - (f[0] < 0), r2)


# ---------------------------------------------------------------- rule 6, section 4: a profile and its score
@functools.lru_cache(None)
def bases(n, g):
    """the values at 0..n-1 of orthogonal polynomials of degree 0..g, with their squares added up"""
    g = min(g, n - 1); p = [[F(1)] * n]; out = []
    for k in range(g + 1):
        out.append((tuple(p[k]), sum(v * v for v in p[k])))
        beta = F(k * k * (n * n - k * k), 4 * (4 * k * k - 1)) if k else F(0)
        p.append([(i - F(n - 1, 2)) * p[k][i] - (beta * p[k - 1][i] if k else 0) for i in range(n)])
    return out


def smooth(y, g):
    s = [F(0)] * len(y)
    for p, w in bases(len(y), g):
        c = sum(a * b for a, b in zip(p, y)) / w
        s = [u + c * v for u, v in zip(s, p)]
    return s


def slopes(y, g):
    s = smooth(y, g); n = len(y); out = []
    for j in range((n + 1) // 3):          # the number of pieces is (n - 1) / 3, rounded up
        piece = s[3 * j:3 * j + 4]; out.append(line(list(enumerate(piece)))[0])
    return out


def profile(rings, threshold, degree=8, starts='third', first=100, apart=50, scale=(1, 1)):
    n = len(rings); need('Size', 4 <= n <= 64)
    need('Value', *(r is M or whole(r, -10**15, 10**15) for r in rings))
    need('Threshold', whole(threshold, 1, 10**15)); need('Degree', whole(degree, 0, 12)); need('Rings', whole(first, 0, 10**6), whole(apart, 1, 10**6)); need('Scale', good_scale(scale))
    if M in rings: return M, 1, M, M
    m = slopes(rings, degree); J = len(m)
    score = lambda s, j: -sum(m[s:j + 1])
    impact = any(score(s, j) >= threshold for s in range(3) for j in range(s + 2, min(s + 5, J - 1) + 1))
    best = None
    for s in {'first': [0], 'third': [2], 'best': [0, 1, 2]}[starts]:
        for j in range(J - 2, s - 1, -1):
            c = score(s, j)
            if c >= threshold and (best is None or c > best[0]): best = (c, j)
    if best is None: return M, 2, int(impact), M
    return first + 3 * apart * (best[1] + 1), 0, int(impact), scaled(best[0], scale)


# ---------------------------------------------------------------- rule 6, section 5: agreement of two columns
def agreement_parts(pairs):
    n = len(pairs); sx = sum(F(x) for x, _ in pairs); sy = sum(F(y) for _, y in pairs)
    return n * sum(F(x) * y for x, y in pairs) - sx * sy, n * sum(F(x) * x for x, _ in pairs) - sx * sx, n * sum(F(y) * y for _, y in pairs) - sy * sy


def agreement(pairs, whole_area, least=3, ratio=(10**4, 1), area=(100, 1)):
    n = len(pairs); need('Size', 1 <= n <= 1000); need('Value', *(whole(v, -10**15, 10**15) for p in pairs for v in p))
    need('Area', whole(whole_area, 1, 10**18)); need('Least', whole(least, 2, 1000)); need('Scale', good_scale(ratio), good_scale(area))
    c, dx, dy = agreement_parts(pairs); why = 1 if n < least else 2 if dx == 0 else 0
    out = {}
    e = median([abs(x - y) for x, y in pairs]); out['error'] = (scaled(e, area), 0); out['percent'] = (nearest(10**4 * e / whole_area), 0)
    if why: out.update({k: (M, why) for k in ('slope', 'intercept', 'square', 'median slope', 'median intercept')}); return out
    m, b = line(pairs); out['slope'], out['intercept'] = (scaled(m, ratio), 0), (scaled(b, area), 0)
    out['square'] = (scaled(F(c * c, dx * dy), ratio), 0) if dy else (M, 3)
    t = median([F(v - y, u - x) for x, y in pairs for u, v in pairs if x < u])
    out['median slope'] = (scaled(t, ratio), 0); out['median intercept'] = (scaled(median([y for _, y in pairs]) - t * median([x for x, _ in pairs]), area), 0)
    return out


# ---------------------------------------------------------------- rule 7, section 2: rain of a window against past years
PI = D('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803')


def dec(v): v = F(v); return D(v.numerator) / D(v.denominator)


def normal(z):
    """N(z) to more than 40 places, for |z| up to 8"""
    z = dec(z); t = term = z; k = 0
    while abs(term) > D(10)**-66 or k < abs(z) * abs(z): k += 1; term = -term * z * z / (2 * k); t += term / (2 * k + 1)
    return D('0.5') + t / (2 * PI).sqrt()


BERNOULLI = [F(1, 6), F(-1, 30), F(1, 42), F(-1, 30), F(5, 66), F(-691, 2730), F(7, 6), F(-3617, 510), F(43867, 798), F(-174611, 330), F(854513, 138), F(-236364091, 2730)]


def log_gamma(a):
    """ln of the gamma function at a > 0, by the series of Stirling at a + 60 or more"""
    s = D(0)
    while a < 60: s -= a.ln(); a += 1
    r = (a - D('0.5')) * a.ln() - a + (2 * PI).ln() / 2
    for k, b in enumerate(BERNOULLI, 1): r += dec(b) / (2 * k * (2 * k - 1)) / a**(2 * k - 1)
    return s + r


def gamma_part(a, y):
    """P(a, y), the share of the gamma distribution of shape a and scale 1 up to y"""
    if y > 10 * a + 2000: return D(1)          # the rest is far below 10^-60
    term = total = 1 / a; k = 0
    while True:
        k += 1; term = term * y / (a + k); total += term
        if term < total * D(10)**-55 and y < a + k: break
    return (a * y.ln() - y - log_gamma(a) + total.ln()).exp()


def shape(wet):
    m = dec(F(sum(wet), len(wet))); g = m.ln() - sum(D(w).ln() for w in wet) / len(wet)
    return (1 + (1 + 4 * g / 3).sqrt()) / (4 * g), m


def chance(now, past):
    """H before it is cut, and the shape"""
    wet = [p for p in past if p > 0]; q = F(len(past) - len(wet), len(past))
    a, m = shape(wet)
    return (dec(q) + dec(1 - q) * gamma_part(a, a * now / m) if now else dec(q)), a


CUT = F(1, 10**6)
def edge(k, scale): return F((2 * k - 1) * scale[1], 2 * scale[0])


def rain_score(images, weights, now, past, method='gamma', least=3, spread='n', scale=(100, 1), close=F(1, 10**12)):
    """images: (day, a rain for each cell) in the order of days"""
    need('Size', 1 <= len(weights) <= 1000, len(images) <= 100000, 1 <= len(past) <= 200, all(len(i[1]) == len(weights) for i in images))
    need('Window', *(whole(a, 0, 84005) and whole(b, 0, 84005) and 1 <= b - a <= 366 for a, b in [now] + past))
    need('Day', *(whole(i[0], 0, 84004) for i in images), *(a[0] < b[0] for a, b in zip(images, images[1:])))
    need('Rain', *(v is M or whole(v, 0, 10**7) for i in images for v in i[1])); need('Weight', *(whole(w, 1, 10**9) for w in weights))
    need('Least', whole(least, 2, 200)); need('Scale', good_scale(scale), scale[0] <= 1000 * scale[1])
    by = {d: (M if M in v else sum(w * x for w, x in zip(weights, v))) for d, v in images}
    def total(w): v = [by.get(d, M) for d in range(*w)]; return M if M in v else sum(v)
    x = total(now); p = [total(w) for w in past]; count = (sum(v is not M for v in p), sum(v is not M and v > 0 for v in p))
    if x is M: return M, 1, count
    if M in p: return M, 2, count
    if (count[1] if method == 'gamma' else len(p)) < least: return M, 3, count
    if len({v for v in p if v > 0 or method != 'gamma'}) < 2: return M, 4, count
    if method != 'gamma':
        n = len(p); m = F(sum(p), n); var = sum((v - m)**2 for v in p) / (n if spread == 'n' else n - 1); d = x - m
        s = 1 if d >= 0 else -1; ok = lambda k: (lambda e: (d * d >= e * e * var and s > 0) if e >= 0 else (s > 0 or d * d <= e * e * var))(edge(k, scale))
        k = nearest(F(float(d) / math.sqrt(var)) * scale[0] / scale[1])
        while not ok(k): k -= 1
        while ok(k + 1): k += 1
        return k, 0, count
    h, a = chance(x, p); h = min(max(h, dec(CUT)), 1 - dec(CUT))
    lo, hi = nearest(F(-5 * scale[0], scale[1])) - 1, nearest(F(5 * scale[0], scale[1])) + 1
    while hi - lo > 1:
        k = (lo + hi) // 2
        if normal(edge(k, scale)) <= h: lo = k
        else: hi = k
    if min(abs(normal(edge(k, scale)) - h) for k in (lo, lo + 1)) <= dec(close): return M, 5, count
    return lo, 0, count


# ---------------------------------------------------------------- rule 7, section 3: greenness against past years
def ratio(a, b, lo, hi, zero):
    if a is M or b is M or not lo <= a <= hi or not lo <= b <= hi: return M
    return F(a - b, a + b) if a + b else (F(0) if zero == 'zero' else M)


def is_clear(q): return q is not M and q & 1031 in (0, 3)


def green_score(days, pixels, weights, years, inside=4, water='swir', limits=(0, 16000), zero='none', clouds='last', figure='largest', past_clouds='count', least=2, flat='none', one='other', gone='leave', how='down', scale=(100, 1)):
    """days: first days of the images. pixels: for each pixel its images (red, near infrared, third band, quality)"""
    need('Size', 1 <= len(pixels) <= 1000, len(weights) == len(pixels), len(days) <= 5000, 1 <= len(years) <= 200, all(len(p) == len(days) for p in pixels), len(days) * len(pixels) <= 10**6)
    need('Window', *(whole(a, 0, 84005) and whole(b, 0, 84005) and 1 <= b - a <= 366 for a, b in years), inside == 'start' or whole(inside, 1, 8))
    need('Day', *(whole(d, 0, 84004) for d in days), *(a < b for a, b in zip(days, days[1:])))
    need('Band', *(v is M or whole(v, -32768, 32767) for p in pixels for i in p for v in i[:3]), *(whole(v, -32768, 32767) for v in limits), limits[0] <= limits[1]); need('Quality', *(i[3] is M or whole(i[3], 0, 65535) for p in pixels for i in p))
    need('Weight', *(whole(w, 1, 10**9) for w in weights)); need('Least', whole(least, 1, 200)); need('Scale', good_scale(scale))
    member = [[k for k, d in enumerate(days) if (a <= d < b if inside == 'start' else min(d + 8, b) - max(d, a) >= inside)] for a, b in years]
    top = (lambda v: max(v)) if figure == 'largest' else (lambda v: sum(v) / len(v))
    total, known, cloudy = F(0), 0, 0
    for p, w in zip(pixels, weights):
        pair = []; used_cloud = False
        for a, b in ((1, 0), (1, 2) if water == 'swir' else (2, 1)):
            values = []
            for ks in member:
                v = [(ratio(p[k][a], p[k][b], *limits, zero), is_clear(p[k][3])) for k in ks]; v = [x for x in v if x[0] is not M]
                good = [x for x, c in v if c or clouds == 'all']; every = [x for x, _ in v]
                values.append((top(good), False) if good else (top(every), True) if every and clouds == 'last' else (M, False))
            v, c = values[-1]; used_cloud |= c
            past = [x for x, c in values if x is not M and (not c or past_clouds == 'count')]
            if v is M or len(past) < least: pair.append(M)
            elif min(past) == max(past): pair.append(M if flat == 'none' else F(0))
            else: pair.append(min(max((v - min(past)) / (max(past) - min(past)), F(0)), F(1)))
        c = M if pair == [M, M] or (M in pair and one == 'none') else min(x for x in pair if x is not M)
        if c is not M: total += w * c; known += w; cloudy += used_cloud * w
    if known == 0: return M, 1, 0, 0
    v = 100 * total / (known if gone == 'leave' else sum(weights)) * scale[0] / scale[1]
    return (math.floor(v) if how == 'down' else nearest(v)), 0, known, cloudy
