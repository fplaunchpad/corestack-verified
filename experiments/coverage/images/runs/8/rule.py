"""Rule 8 as a program: the filled raster (6), the forest (34) and the drought index (165). Fractions are exact. For the index the logarithm, the sine and the normal distribution are worked out to 70 digits, which is no proof of them."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb
getcontext().prec = 70
M = None

class Refused(Exception): pass
def need(ok, name):
    if not ok: raise Refused(name)
def nearest(v): return (2 * v.numerator + v.denominator) // (2 * v.denominator)

# ---- 2. The filled raster
def sign(v): return (v > 0) - (v < 0)
def two(p, m, q, n):
    """The sign of p √m + q √n."""
    a, b = sign(p) * p * p * m, sign(q) * q * q * n
    return sign(a + b)
def with_root(p, q, n):
    """The sign of p + q √n."""
    return two(p, 1, q, n)
digits = [0]
def four(terms):
    """The sign of the sum of c √n over at most four terms (c, n), with whole numbers only."""
    t = list(terms) + [(0, 1)] * (4 - len(terms)); (a, k), (b, l), (c, m), (d, n) = t
    left, right = two(a, k, b, l), two(-c, m, -d, n)        # left - right is asked for
    if left != right: return sign(left - right)
    if left == 0: return 0
    # both have one sign: compare the squares a²k + b²l + 2ab√(kl) and c²m + d²n + 2cd√(mn)
    p, q, r = a * a * k + b * b * l - c * c * m - d * d * n, 2 * a * b, -2 * c * d
    # the sign of p + q √(kl) + r √(mn): compare p + q √(kl) with -r √(mn)
    u, v = with_root(p, q, k * l), sign(-r)
    if u != v: s = sign(u - v)
    elif u == 0: s = 0
    else:
        big = p * p + q * q * k * l - r * r * m * n; digits[0] = max(digits[0], len(str(abs(big))), len(str(abs(2 * p * q))))
        s = u * with_root(big, 2 * p * q, k * l)
    return s * left

def quarters(cells, valid, i, j, w, h):
    """The nearest valid cells of each quarter, with their squared distance: all of them when several are equally near."""
    out = [(None, [])] * 4
    for (x, y) in valid:
        dx, dy = x - i, y - j; q = (0 if dx <= 0 else 2) + (0 if dy <= 0 else 1); n = dx * dx + dy * dy
        if out[q][0] is None or n < out[q][0]: out[q] = (n, [(x, y)])
        elif n == out[q][0]: out[q] = (n, out[q][1] + [(x, y)])
    return out
def fill(rows, low=0, reach='size', tie='mean', a=1, b=1):
    h = len(rows); w = len(rows[0]) if h else 0
    need(1 <= h <= 4000 and 1 <= w <= 4000, 'Size'); reach = max(w, h) if reach == 'size' else reach
    need(1 <= reach <= 10000, 'Reach'); need(-10**15 <= low <= 10**15, 'Low')
    need(all(v is M or abs(v) <= 10**15 for r in rows for v in r), 'Value'); need(1 <= a <= 10**9 and 1 <= b <= 10**9, 'Scale')
    ok = [(x, y) for y in range(h) for x in range(w) if rows[y][x] is not M and rows[y][x] >= low]; is_ok = set(ok); out, why = [], []
    for y in range(h):
        for x in range(w):
            if (x, y) in is_ok: out.append(nearest(F(rows[y][x] * a, b))); why.append(0); continue
            near = []
            for n, who in quarters(rows, ok, x, y, w, h):
                if n is None or n > reach * reach: continue
                pick = {'mean': who, 'column': [min(who, key=lambda c: abs(c[0] - x))], 'row': [min(who, key=lambda c: abs(c[1] - y))]}[tie]
                near.append((n, F(sum(rows[c[1]][c[0]] for c in pick), len(pick))))
            if not near: out.append(M); why.append(2); continue
            def at_least(k):                                 # is the filled value times a / b at least k - 1/2 ?
                c = [(v * 2 * a - (2 * k - 1) * b) / n for n, v in near]; m = 1
                for q in c: m *= q.denominator
                return four([(int(q * m), n) for q, (n, v) in zip(c, near)]) >= 0
            lo, hi = nearest(min(v for n, v in near) * a / b), nearest(max(v for n, v in near) * a / b)
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if at_least(mid): lo = mid
                else: hi = mid - 1
            out.append(lo); why.append(1)
    return [out[y * w:(y + 1) * w] for y in range(h)], [why[y * w:(y + 1) * w] for y in range(h)]

# ---- 3. The forest
HALF_DAY = 43_200_000
def features(scene, weather, at):
    """The 26 numbers as tests: test(f, limit) says whether number f is at most the limit, a fraction."""
    b1, b2, b3, b4, b5, b6, b7, t = scene
    nd = lambda p, q: F(0) if p + q == 0 else F(p - q, p + q)
    known = [M, nd(b5, b6), nd(b5, b4), nd(b3, b5), F(3 * (b5 - b4), 2 * (b5 + b4) + 1), nd(b6, b5), nd(b5, b7), F(356 * b1 + 130 * b2 + 373 * b3 + 85 * b4 + 72 * b5 - 18, 1016), F(341802 * t, 10**8) + 149] + weather
    def test(f, limit):
        if f: return known[f] <= limit
        s = 2 * b5 + 1 - 2 * limit; return s <= 0 or s * s <= (2 * b5 - 1)**2 + 8 * b4
    return test, known
def weather_at(images, time, place, short):
    x1, x2, y1, y2, x, y = place; w = [(x2 - x) * (y2 - y), (x - x1) * (y2 - y), (x2 - x) * (y - y1), (x - x1) * (y - y1)]
    mine = [v for t, v in images if time - HALF_DAY <= t < time + HALF_DAY]
    if not mine: return 4, []
    out = []
    for f in range(17):
        total, weight = F(0), 0
        for c in range(4):
            there = [v[f][c] for v in mine if v[f][c] is not M]
            if w[c] == 0: continue
            if not there:
                if short == 'none': return 5, []
                continue
            total += F(sum(there), len(there)) * w[c]; weight += w[c]
        if not weight: return 5, []
        out.append(total / weight / 10**9)
    return 0, out
def forest(scene, time, images, place, zones, forests, short='none', a=1, b=1):
    need(len(images) <= 100 and len(zones) <= 20 and len(forests) <= 20, 'Size'); need(all(v is M or 0 <= v <= 65535 for v in scene), 'Scene')
    need(all(abs(t) <= 10**14 for t in [time] + [t for t, _ in images]), 'Time'); need(all(p[0] < q[0] for p, q in zip(images, images[1:])), 'Time')
    need(all(v is M or abs(v) <= 10**18 for _, i in images for q in i for v in q), 'Weather')
    x1, x2, y1, y2, x, y = place; need(all(abs(v) <= 10**12 for v in place) and x1 < x2 and y1 < y2 and x1 <= x <= x2 and y1 <= y <= y2, 'Place')
    need(all(1 <= z <= 100 for z in zones) and all(1 <= z <= 100 for z, _ in forests) and len(set(zones)) == len(zones) and len({z for z, _ in forests}) == len(forests), 'Zone')
    for _, trees in forests:
        need(1 <= len(trees) <= 1000, 'Tree')
        for t in trees:
            need(1 <= len(t) <= 10**5, 'Tree')
            for k, node in enumerate(t):
                if len(node) == 1: need(abs(node[0]) <= 10**12, 'Tree')
                else: need(0 <= node[0] < 26 and abs(node[1]) <= 10**18 and k < node[2] < len(t) and k < node[3] < len(t), 'Tree')
            named = [c for node in t if len(node) > 1 for c in node[2:]]; need(sorted(named) == list(range(1, len(t))), 'Tree')
    need(1 <= a <= 10**9 and 1 <= b <= 10**9, 'Scale')
    if not zones: return M, 1, M
    z = zones[0]; mine = dict(forests).get(z)
    if mine is None: return M, 2, z
    if M in scene: return M, 3, z
    why, w = weather_at(images, time, place, short)
    if why: return M, why, z
    test, _ = features(scene, w, place); total = 0
    for t in mine:
        k = 0
        while len(t[k]) > 1: k = t[k][2] if test(t[k][0], F(t[k][1], 10**9)) else t[k][3]
        total += t[k][0]
    return nearest(F(total * a, len(mine) * b)), 0, z

# ---- 5. The drought index
def dec(v): return D(v.numerator) / D(v.denominator)
def _pi():
    a, b, t, p = D(1), 1 / D(2).sqrt(), D(1) / 4, D(1)
    for _ in range(8): a, b, t, p = (a + b) / 2, (a * b).sqrt(), t - p * ((a - b) / 2)**2, 2 * p
    return (a + b)**2 / (4 * t)
PI = _pi()
def bend(t):
    """ln(πt / sin πt) for 0 < |t| < 1."""
    t = abs(t); y = PI * dec(min(t, 1 - t)); term, s, k = y, y, 1
    while abs(term) > D(10)**-75 * y: term *= -y * y / ((2 * k) * (2 * k + 1)); s += term; k += 1
    return (PI * dec(t) / s).ln()
@lru_cache(None)
def normal_odds(e):
    """ln(N(e) / (1 - N(e))) for a fraction e."""
    x = dec(abs(e)); term, s, k = x, x, 1
    while term > D(10)**-80: term *= x * x / (2 * k + 1); s += term; k += 1
    up = s * (-x * x / 2).exp() / (2 * PI).sqrt(); v = ((D(1) / 2 + up) / (D(1) / 2 - up)).ln()
    return v if e > 0 else -v if e < 0 else D(0)
def moments(x):
    """The mean, half the mean gap of two and the third one, from the sorted values: exact."""
    x = sorted(x); n = len(x); b0, b1, b2 = F(sum(x), n), F(sum(i * v for i, v in enumerate(x)), n * (n - 1)), F(sum(i * (i - 1) * v for i, v in enumerate(x)), n * (n - 1) * (n - 2))
    return b0, 2 * b1 - b0, 6 * b2 - 6 * b1 + b0
closest = [D(1)]
def odds(x, ref):
    """What stands for the chance of x: 'low', 'high', or ln(F / (1 - F))."""
    m, l2, l3 = moments(ref); t = l3 / l2; y = (x - m) / l2
    if t == 0: return dec(y)
    r = 1 + t * y
    if r <= 0: return 'low' if t > 0 else 'high'
    return (bend(t) + dec(r).ln()) / dec(t)
def index(x, ref, least=4, far=800, a=100, b=1):
    """The rounded index, the reason, and whether it was cut."""
    if x is M: return M, 1, 0
    if len(ref) < least: return M, 2, 0
    if len(set(ref)) == 1: return M, 3, 0
    m, l2, l3 = moments(ref)
    if abs(l3) == l2: return M, 4, 0
    o = odds(x, ref)
    if o == 'low': return -far, 0, 1
    if o == 'high': return far, 0, 1
    edge = lambda k: normal_odds(F((2 * k - 1) * b, 2 * a)); lo, hi = -far - 1, far + 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if edge(mid) <= o: lo = mid
        else: hi = mid - 1
    for k in (lo, lo + 1): closest[0] = min(closest[0], abs(edge(k) - o))
    k = max(-far, min(far, lo)); return k, 0, int(k != lo)
def spei(v, first, ref, least=4, far=800, a=100, b=1):
    """The three lists for one pixel. v begins with January of the year `first` and ends with a June."""
    n = len(v); need(18 <= n <= 2406 and n % 12 == 6, 'Size'); need(1 <= first <= 9000, 'Year'); need(1 <= ref[0] <= ref[1] <= 9999, 'Year')
    need(all(q is M or abs(q) <= 10**9 for q in v), 'Balance'); need(4 <= least <= 200, 'Least'); need(1 <= a <= 1000 and 1 <= b <= 1000, 'Scale'); need(1 <= far <= 8 * a // b, 'Far')
    years = (n - 6) // 12; out = []
    for k in (1, 3, 12):
        s = [sum(v[i - k + 1:i + 1]) if i + 1 >= k and M not in v[i - k + 1:i + 1] else M for i in range(n)]
        for_month = [[s[i] for i in range(c, n, 12) if ref[0] <= first + i // 12 <= ref[1] and s[i] is not M] for c in range(12)]
        at = range(12 * years) if k == 1 else range(2, 12 * years, 3) if k == 3 else range(17, n, 12)
        out.append([index(s[i], for_month[i % 12], least, far, a, b) + (len(for_month[i % 12]),) for i in at])
    return out
