"""Rule 9 as a program: whole chains from the inputs of an entry to its figure. Fractions are exact. The hyperbolic tangent, the cosine, the logarithm, the gamma and the normal distribution are worked out to many digits, which is no proof of them.
The forest (rule 8) and the gamma distribution (rule 7) come from the programs of those rules. The author of a second program should not open this file."""
import importlib.util, pathlib, sys
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
sys.dont_write_bytecode = True
def load(folder):
    s = importlib.util.spec_from_file_location('rule_of_' + folder, pathlib.Path(__file__).resolve().parents[1] / folder / 'rule.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
one, six, eight = load('1'), load('6'), load('8')
M = None; DAY = 86_400_000; LAST = 84_005
class Refused(Exception): pass
def need(name, *ok):
    if not all(ok): raise Refused(name)
def whole(v, lo, hi): return isinstance(v, int) and lo <= v <= hi
def nearest(v): v = F(v); return (2 * v.numerator + v.denominator) // (2 * v.denominator)
def good(a, b): need('Scale', whole(a, 1, 10**9), whole(b, 1, 10**9))
def median(v): v = sorted(v); k = len(v); return F(v[(k - 1) // 2] + v[k // 2]) / 2
def number(x): return M if x is M else F(x[0], 2**x[1]) if isinstance(x, tuple) else F(x)
def good_number(x): return x is M or (whole(x[0], -10**16, 10**16) and whole(x[1], 0, 149) if isinstance(x, tuple) else whole(x, -10**16, 10**16))
def windows(way, zone=0):
    bad = one.no_windows(way, zone); need(bad, bad is None); kind, *x = way
    return [tuple(x)] if kind == 'one' else one.months(*x) if kind == 'months' else [one.year(*x)] if kind == 'year' else one.steps(*x)

# ---- 2. the value of one image. A sensor: (masks, lines of p, lines of q, limits). An image: (time, sensor from 1, qualities, p, q)
OLI = {'red': ('back', 101991, -210, 10**5), 'near': ('back', 114061, -1630, 10**5)}; MSI = {'red': ('back', 105681, -240, 10**5), 'near': ('back', 100450, -760, 10**5)}
UNIT4, REFLECT = ('forth', 1, 0, 10**4), ('forth', 275, -2_000_000, 10**7)
def turned(x, lines):
    y = number(x)
    for way, m, c, d in lines: y = (m * y + c) / d if way == 'forth' else (d * y - c) / m
    return y
def bands(image, sensors):
    """p and q as fractions after quality, lines and limits, each of which can be M"""
    _, s, quality, p, q = image; masks, lp, lq, limits = sensors[s - 1]
    if any(v is M or v & m for v, m in zip(quality, masks)): return M, M
    out = []
    for x, lines in ((p, lp), (q, lq)):
        y = M if x is M else turned(x, lines); out.append(y if y is M or limits is M or F(limits[0], limits[2]) <= y <= F(limits[1], limits[2]) else M)
    return tuple(out)
def index(p, q, below='none', zero='none'):
    if p is M or q is M or below == 'none' and (p < 0 or q < 0): return M
    return (p - q) / (p + q) if p + q else F(0) if zero == 'zero' else M
def look(images, sensors):
    """the refusals of sensors and images"""
    need('Size', 1 <= len(sensors) <= 8, len(images) <= 10_000, *(len(s[0]) <= 4 and len(s[1]) <= 3 and len(s[2]) <= 3 for s in sensors))
    need('Sensor', *(whole(m, 0, 65535) for s in sensors for m in s[0]), *(whole(l[1], 1, 10**9) and whole(l[2], -10**12, 10**12) and whole(l[3], 1, 10**9) for s in sensors for l in s[1] + s[2]), *(s[3] is M or whole(s[3][0], -10**12, 10**12) and whole(s[3][1], s[3][0], 10**12) and whole(s[3][2], 1, 10**9) for s in sensors), *(whole(i[1], 1, len(sensors)) for i in images))
    need('Time', *(whole(i[0], 0, 10**13) for i in images)); need('Quality', *(v is M or whole(v, 0, 65535) for i in images for v in i[2])); need('Value', *(good_number(x) for i in images for x in i[3:]))

# ---- 3. a figure of an index
def tanh(q, digits=80):
    with localcontext() as c:
        c.prec = digits + 20
        if q == 0: return D(0)
        if q > 200: return D(1)
        e = (2 * D(q.numerator) / D(q.denominator)).exp(); return (e - 1) / (e + 1)
def kernel(squares, a, b):
    """nearest(mean of the tanh in the middle * a / b), or M when a half is within 10^-30"""
    s = sorted(squares); k = len(s); lo, hi = s[(k - 1) // 2], s[k // 2]
    with localcontext() as c:
        c.prec = 100; v = (tanh(lo) + tanh(hi)) / 2 * a / b; n = int(v + D('0.5')); return M if hi and abs(v - int(v) - D('0.5')) <= D(10)**-30 else n
def figures(way, sensors, images, what, below='none', zero='none', zone=0, a=10**6, b=1):
    """for each window: figure, reason, images, known of p, known of q (for the index of the means), or images, known"""
    ws = windows(way, zone); look(images, sensors); good(a, b); out = []
    for w in ws:
        here = [bands(i, sensors) for i in one.inside([(i[0], i) for i in images], w, zone)]
        if what == 'of means':
            ps, qs = [p for p, _ in here if p is not M], [q for _, q in here if q is not M]; n = (len(here), len(ps), len(qs))
            if not here: out.append((M, 1) + n); continue
            if not ps or not qs: out.append((M, 2) + n); continue
            p, q = F(sum(ps), len(ps)), F(sum(qs), len(qs))
            if below == 'none' and (p < 0 or q < 0): out.append((M, 3) + n)
            elif p + q == 0: out.append((0 if zero == 'zero' else M, 4) + n)
            else: out.append((nearest((p - q) / (p + q) * a / b), 0) + n)
            continue
        v = [x for p, q in here for x in [index(p, q, below, zero)] if x is not M]; n = (len(here), len(v))
        if not v: out.append((M, 1 if not here else 2) + n)
        elif what == 'kernel': k = kernel([x * x for x in v], a, b); out.append((k, 5 if k is M else 0) + n)
        else: out.append((nearest((median(v) if what == 'median' else F(sum(v), len(v))) * a / b), 0) + n)
    return out

# ---- 4. a month of evaporation between four cells
def shares(right, up): u, w = F(right, 10**9), F(up, 10**9); return (1 - u) * (1 - w), u * (1 - w), (1 - u) * w, u * w
def between(four, weight, short):
    """the straight line between four numbers"""
    used = [(w, v) for w, v in zip(weight, four) if w]
    if short == 'none' and any(v is M for _, v in used): return M
    used = [(w, v) for w, v in used if v is not M]; return sum(w * v for w, v in used) / sum(w for w, _ in used) if used else M
def evaporation(way, place, images, lo=0, hi=32700, short='leave', by='start', what='mean', least=1, a=1, b=1):
    """images: (first day, span, four stored numbers). For each window: figure, reason, n, C"""
    ws = windows(way); need('Size', len(images) <= 1000); need('Place', *(whole(v, 0, 10**9) for v in place))
    need('Image', *(whole(d, 0, LAST) and whole(s, 1, 8) for d, s, _ in images), *(p[0] + p[1] <= q[0] for p, q in zip(images, images[1:])))
    need('Value', *(v is M or whole(v, -10**6, 10**6) for i in images for v in i[2]), whole(lo, -10**9, 10**9), whole(hi, lo, 10**9)); need('Least', whole(least, 1, 366)); good(a, b)
    w4 = shares(*place); out = []
    for w in ws:
        n = C = 0; total = F(0); seen = 0
        for d, s, four in images:
            c = (s if w[0] <= d < w[1] else 0) if by == 'start' else max(0, min(d + s, w[1]) - max(d, w[0]))
            if not c: continue
            seen += 1; v = between([x if x is not M and lo <= x <= hi else M for x in four], w4, short)
            if v is not M: n += 1; C += c; total += v * c / s
        if not n: out.append((M, 2 if seen else 1, 0, 0)); continue
        if by == 'days' and C < least: out.append((M, 3, n, C)); continue
        out.append((nearest(total / (1 if what == 'total' else 8 * n if by == 'start' else C) * a / b), 0, n, C))
    return out

# ---- 5. a month of evapotranspiration from stored trees
def forest_month(way, scenes, weather, place, trees, side=1, short='leave', a=1, b=1):
    """scenes: (time, eight numbers). weather: (time, 17 lists of four corners of side * side numbers in billionths). trees: lists of nodes as in rule 8. For each window: figure, reason, scenes, known"""
    ws = windows(way); need('Size', len(scenes) <= 100, len(weather) <= 1000, side in range(1, 5)); need('Scene', *(v is M or whole(v, 0, 65535) for _, s in scenes for v in s))
    need('Time', *(whole(t, 0, 10**13) for t, _ in scenes), *(whole(t, 0, 10**13) for t, _ in weather), *(p[0] < q[0] for p, q in zip(weather, weather[1:])))
    need('Weather', *(v is M or whole(v, -10**18, 10**18) for _, q in weather for f in q for c in f for v in c)); need('Place', *(whole(v, 0, 10**9) for v in place))
    try: eight.forest([0] * 8, 0, [], [0, 1, 0, 1, 0, 0], [1], [(1, trees)])
    except eight.Refused as x: need(str(x), False)
    good(a, b); w4 = shares(*place)
    def value(t, scene):
        near = [q for u, q in weather if t - DAY // 2 <= u < t + DAY // 2]
        if M in scene or not near: return M
        sky = []
        for f in range(17):
            corners = []
            for c in range(4):
                cells = [F(sum(v), len(v)) for k in range(side * side) for v in [[q[f][c][k] for q in near if q[f][c][k] is not M]] if v]; corners.append(F(sum(cells), len(cells)) if cells else M)
            v = between(corners, w4, short)
            if v is M: return M
            sky.append(v / 10**9)
        test, _ = eight.features(tuple(scene), sky, M); total = 0
        for tree in trees:
            k = 0
            while len(tree[k]) > 1: f, limit, left, right = tree[k]; k = left if test(f, F(limit, 10**9)) else right
            total += tree[k][0]
        return F(total, len(trees))
    out = []; values = [(t, value(t, s)) for t, s in scenes]
    for w in ws:
        here = one.inside(values, w); v = [x for x in here if x is not M]
        out.append((nearest(F(sum(v), len(v)) * a / b), 0, len(here), len(v)) if v else (M, 1 if not here else 2, len(here), 0))
    return out

# ---- 6. groups of pixels with the class map of the date
def year_of(day):
    y = 1970
    while one.first_of(y + 1, 1) <= day: y += 1
    return y
def by_date(A, length, weights, maps, groups, images, lo=-10**13, hi=10**13, least=0, a=1, b=1):
    """maps: {year: classes}. images: (day, values). For each image: the year of its map, and for each group mean, reason, k, K"""
    need('Size', len(weights) <= 10**7, 1 <= len(groups) <= 300, len(images) <= 1000, 1 <= len(maps) <= 1000, *(g == 'all' or 1 <= len(g) <= 256 for g in groups)); need('Weight', *(whole(w, 1, 10**12) for w in weights))
    need('Class', *(c is M or whole(c, 0, 255) for m in maps.values() for c in m), *(whole(c, 0, 255) for g in groups if g != 'all' for c in g)); need('Limits', whole(lo, -10**13, 10**13), whole(hi, lo, 10**13)); need('Value', *(v is M or whole(v, -10**13, 10**13) for _, i in images for v in i)); need('Least', whole(least, 0, 10**6)); need('Scale', whole(a, 1, 10**9), whole(b, 1, 10**12))
    need('Date', whole(A, 0, LAST), whole(length, 1, 366), *(whole(d, A, LAST) for d, _ in images)); out = []
    named = [year_of(A + length * max(0, -(-(d - A) // length) - 1)) for d, _ in images]; need('Map', *(y in maps for y in named))
    for y, (_, values) in zip(named, images):
        row = [y]
        for g in groups:
            mine = [(w, v) for w, c, v in zip(weights, maps[y], values) if g == 'all' or c is not M and c in g]; S = sum(w for w, _ in mine); known = [(w, v) for w, v in mine if v is not M and lo <= v <= hi]; K = sum(w for w, _ in known)
            why = 1 if not weights else 2 if not mine else 3 if not known else 4 if K * 10**6 < least * S else 0
            row.append((M if why else nearest(F(sum(w * v for w, v in known) * a, K * b)), why, len(known), K))
        out.append(row)
    return out

# ---- 7. steeper than a limit
def cos2(latitude, digits=60):
    """the square of the cosine of a latitude in billionths of a degree: a fraction where it is one, else to many digits"""
    x = F(latitude, 10**9); exact = {0: F(1), 30: F(3, 4), 45: F(1, 2), 60: F(1, 4), 90: F(0)}
    if abs(x) in exact: return exact[abs(x)], True
    with localcontext() as c:
        c.prec = digits + 20; pi = eight._pi(); t = 2 * D(x.numerator) / D(x.denominator) * pi / 180; term = total = D(1); k = 0
        while abs(term) > D(10)**-(digits + 10): k += 2; term = -term * t * t / (k * (k - 1)); total += term
        return F((1 + total) / 2), False
def steep(west, east, south, north, latitude, per=1200, degree=111_195_052, limit=(1, 3), own=0):
    """1 when tan^2 of the slope is at least the limit, else 0, or M. Heights in m, `own` that of the cell itself, the length of a degree in mm, `per` cells in a degree"""
    need('Height', *(v is M or whole(v, -1000, 10_000) for v in (west, east, south, north, own))); need('Latitude', whole(latitude, -60 * 10**9, 60 * 10**9)); need('Grid', whole(per, 1, 10**6), whole(degree, 1, 112_000_000)); need('Limit', whole(limit[0], 1, 10**9), whole(limit[1], 1, 10**9))
    if M in (west, east, south, north, own): return M
    c, _ = cos2(latitude); s = F(2 * degree, 1000 * per); x, y = east - west, north - south; return int(x * x + y * y * c >= F(*limit) * s * s * c)
def crops(start, steep_, green):
    """87 from the label of the classifier, the vote on the slope and the largest NDVI in millionths"""
    four = load('4'); return four.label(start, [M, M, green, steep_], [([5], 4, 'equal', 1, 6, 'stay'), ([5], 3, 'below', 150_000, 7, 'stay'), ([6], 3, 'below', 300_000, 7, 'stay')])

# ---- 8. the kind of crop
def kind(A, B, S, L, end, sensors, images, modis, centres, leave=(12,), before=8, after=8, quality='worst', fit_to=1, fewest=6, zero='none', below='none', mark=3, reach=120, single='copy', least=M, a=10**6, b=1, c=10**6, d=1):
    """modis: (time, value, quality). centres: (class, numbers). (class, reason, place, D, next class, its D, dates in use), and for each date (value, way, mark of rule 6, way of rule 2)"""
    need('Dates', whole(A, 0, LAST), whole(B, A, LAST), whole(S, 1, 366), whole(L, 1, 366), whole(before, 0, 366), whole(after, 0, 366)); n = (B - A) // S + 1; least = n if least is M else least
    need('Size', n <= 400, len(modis) <= 10_000, len(centres) <= 1000, len(leave) <= 256, *(len(w) == n for _, w in centres)); look(images, sensors); need('Time', *(whole(i[0], 0, 10**13) for i in modis)); need('Value', *(i[1] is M or whole(i[1], -10**9, 10**9) for i in modis), *(good_number(x) for _, w in centres for x in w))
    need('Quality', *(i[2] is M or whole(i[2], 0, 3) for i in modis), whole(fit_to, 0, 3)); need('Class', *(whole(k, 0, 255) for k in [*leave, *(k for k, _ in centres)])); need('Mark', whole(mark, 0, 10)); need('Reach', whole(reach, 0, 400)); need('Least', whole(fewest, 2, 400), whole(least, 1, n)); good(a, b); good(c, d)
    rows = []; days = [A + k * S for k in range(n)]
    for day in days:
        stop = day + L if end == 'whole' else min(day + L, B); own = [v for i in images if day * DAY <= i[0] < stop * DAY for v in [index(*bands(i, sensors), below, zero)] if v is not M]
        near = [(v, q) for t, v, q in modis if (day - before) * DAY <= t < (day + after) * DAY]; x = [v for v, _ in near if v is not M]; g = [q for _, q in near if q is not M]
        rows.append((median(own) if own else M, median(x) if x else M, (median(g) if quality == 'median' else F(max(g))) if g else F(3)))
    pairs = [(x, y) for y, x, g in rows if x is not M and y is not M and g <= fit_to]; line = six.line(pairs) if len(pairs) >= fewest else M; first = []
    for y, x, g in rows: first.append((y, 0, 10) if y is not M else (M, 2, M) if x is M else (M, 3, M) if line is M else (line[0] * x + line[1], 1, 8 if g == 0 else 5 if g == 1 else 2 if g >= 2 else 10))
    kept = [v if v is not M and m >= mark else M for v, _, m in first]; series = []
    for t, v in zip(days, kept):
        if v is not M: series.append((v, 0)); continue
        early = [(u, w) for u, w in zip(days, kept) if w is not M and t - reach <= u < t]; late = [(u, w) for u, w in zip(days, kept) if w is not M and t < u <= t + reach]
        if early and late: (t1, v1), (t2, v2) = early[-1], late[0]; series.append((v1 + (v2 - v1) * F(t - t1, t2 - t1), 1))
        elif (early or late) and single == 'copy': series.append((early[-1][1], 2) if early else (late[0][1], 3))
        else: series.append((M, 5 if early or late else 4))
    told = [(M if v is M else nearest(v * a / b), f[1], f[2], h) for (v, h), f in zip(series, first)]; use = [i for i in range(n) if series[i][0] is not M]
    if len(use) < least: return (M, 1, M, M, M, M, len(use)), told
    far = [(sum((series[i][0] - number(w[i]))**2 for i in use), k, cl) for k, (cl, w) in enumerate(centres, 1) if cl not in leave and all(w[i] is not M for i in use)]
    if not far: return (M, 2, M, M, M, M, len(use)), told
    best = min(far); rest = [q for q in far if q[2] != best[2]]; other = min(rest) if rest else M; size = lambda q: nearest(q * c / d)
    return (best[2], 0, best[1], size(best[0]), M if other is M else other[2], M if other is M else size(other[0]), len(use)), told

# ---- 9. the mean of the scores of the cells, with a gamma distribution
def spi_mean(days, weights, now, past, least=3, short='leave', fine=100, a=100, b=1):
    """(mean, reason, K), and the scores of the cells"""
    need('Size', 1 <= len(weights) <= 1000); score = []
    try:
        six.rain_score(days, weights, now, past, 'deviation', least)
        for c in range(len(weights)): k, why, _ = six.rain_score([(d, [r[c]]) for d, r in days], [1], now, past, 'gamma', least, scale=(fine, 1)); score.append((k, why))
    except six.Refused as x: need(str(x), False)
    need('Scale', whole(a, 1, 10**9), whole(b, 1, 10**9), a <= 1000 * b, whole(fine, 1, 1000)); K = sum(w for w, s in zip(weights, score) if s[0] is not M)
    if any(s[1] == 5 for s in score): return (M, 3, K), score
    if not K: return (M, 1, 0), score
    if short == 'none' and any(s[0] is M for s in score): return (M, 2, K), score
    return (nearest(F(sum(w * s[0] for w, s in zip(weights, score) if s[0] is not M) * a, fine * K * b)), 0, K), score
