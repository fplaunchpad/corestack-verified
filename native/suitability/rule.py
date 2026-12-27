"""The rule in plain Python, pixel by pixel and slowly, and the files of run.ml.

A case is a dict with the fields of Spec.input. Maps are lists of rows. A table is
([(limit, included, label)], otherwise), a range ('in', a, b), ('below', b) or ('above', a)."""
import struct
from array import array

NONE, NO_VALUE, NO_CODE = -1, -2_000_000_000, -1
GROUPS = dict(climate=4, topsoil=4, subsoil=4, rooting=4, soil=5, topography=3, ecology=2, distances=3, final=5)
CHOICES = dict(missing=('best', 'worst', 'none'), unlisted=('best', 'worst', 'none'), tie=('lowest', 'latest', 'none'),
               total=('accept', 'refuse'), scale=('five', 'site', 'own'), other=('leave', 'count'))


def table(text, otherwise):
    """'<=1000:5 <1300:4' in units; None is unlisted."""
    tests = []
    for t in text.split():
        limit, label = t.split(':')
        kept = limit.startswith('<=')
        tests.append((round(float(limit.strip('<=')) * 10_000), kept, NONE if label == '-' else int(label)))
    return tests, otherwise


PH = table('<=4.6:5 <=5.5:2 <7.2:1 <7.4:2 <7.6:3', 5)
AWAY = table('<60:1 <120:2 <180:3 <240:4', 5)
TABLES = [
    table('<=1000:5 <=1300:4 <=1500:3 <=2000:2', 1), table('<=5:5 <=10:4 <=15:3 <=20:2', 1),
    table('<=5000:5 <=10000:4 <=15000:3 <=35000:2', 1), table('<=1000:5 <=1100:4 <=1250:3 <=1450:2', 1),
    PH, table('<=0.6:4 <=1:3 <=2:2 <3.71:1', 5), table('<=5:4 <=10:3 <=13:2 <26:1', 5), table('<1.4:1 <1.44:2 <1.48:3', 4),
    PH, table('<=0.2:4 <=0.4:3 <=0.6:2 <1.03:1', 5), table('<=1:4 <=5:3 <=10:2', 1), table('<1.2:1 <1.4:2 <1.58:3 <1.66:4', 5),
    table('<1500:1 <2200:2 <3500:3 <4500:4', 5), table('<0:- <5:1 <10:2 <15:3 <20:4', 5),
    table('<0:- <67.5:3 <292.5:1 <=360:3', NONE), table('<=0.1:5 <=0.2:4 <=0.4:3 <=0.6:2 <=0.9:1', NONE), AWAY, AWAY, AWAY]
LINES = [list(enumerate(labels)) for labels in (
    [5, 3, 2, 1], [5, 3, 5, 3, 2, 1, 5, 1, 5, 1, 3, 5, 2, 5], [4, 4, 3, 2, 1, 2, 2], [5, 1, 1, 2, 2, 3, 4, 5],
    [5, 5, 5, 5, 5, 5, 5, 1, 5, 5, 5, 5, 1])]
WEIGHTS = dict(climate=[35, 35, 15, 15], topsoil=[25] * 4, subsoil=[25] * 4, rooting=[25] * 4, soil=[20] * 5,
               topography=[40, 40, 20], ecology=[50, 50], distances=[34, 33, 33], final=[35, 20, 25, 10, 10])
LISTS = [range(1, 4), range(1, 14), range(1, 8), range(1, 8), range(5, 13)]


def order(q, limit):
    """-1, 0 or 1: a value, or a distance as (n, area), against a limit."""
    if q == 'nowhere': return 1
    if isinstance(q, tuple):
        c = limit // 10_000
        a, b = q[0] * q[1], c * c * 10_000
    else: a, b = q, limit
    return (a > b) - (a < b)


def usual(years, tie):
    seen = [y for y in years if 1 <= y <= 13]
    for y in seen:
        if seen.count(y) >= 2: return y
    if len(seen) <= 1: return seen[0] if seen else 0
    return min(seen) if tie == 'lowest' else seen[-1] if tie == 'latest' else 0


def answer(case, k, q, codes=False):
    c = case['choices']
    own = 'ranges' in case
    if own: worst = 0
    elif codes: worst = max(l for _, l in case['lines'][k])
    else: worst = max([t[2] for t in case['tables'][k][0]] + [case['tables'][k][1]])
    fill = dict(best=1, worst=worst, none=NONE)
    if codes:
        if q == NO_CODE: return fill[c['missing']]
        if own: return 1 if q in case['wanted'][k] else 0 if q in LISTS[k] else fill[c['unlisted']]
        return dict(case['lines'][k]).get(q, fill[c['unlisted']])
    if q == NO_VALUE: return fill[c['missing']]
    if own:
        for r in case['ranges'][k]:
            low = r[0] == 'below' or order(q, r[1]) >= 0
            high = r[0] == 'above' or order(q, r[-1]) < 0
            if low and high: return 1
        return 0
    for limit, kept, label in case['tables'][k][0]:
        o = order(q, limit)
        if o < 0 or (o == 0 and kept): return fill[c['unlisted']] if label == NONE else label
    label = case['tables'][k][1]
    return fill[c['unlisted']] if label == NONE else label


def near(yes, x, y, area):
    n = min(((x - i) ** 2 + (y - j) ** 2 for i, j in yes), default=None)
    return 'nowhere' if n is None else (n, area)


def add(weights, scores, times=1):
    return NONE if NONE in scores else times * sum(w * s for w, s in zip(weights, scores, strict=True))


def accepted(case):
    c, own = case['choices'], 'ranges' in case
    h = len(case['inside']); w = len(case['inside'][0]) if h else 0
    def size(m, w, h): return len(m) == h and all(len(r) == w for r in m)
    def all_in(m, low, high, *extra): return all(low <= v <= high or v in extra for r in m for v in r)
    big = 10 ** 9
    if max(3 * w, 3 * h) > 10 ** 6: return False
    if not all(size(m, w, h) for m in [case['inside'], case['roads'], case['streams'], *case['measured'], *case['codes']]): return False
    if not all(size(m, 3 * w, 3 * h) for m in case['years']): return False
    if [len(case[k]) for k in ('measured', 'codes', 'years', 'areas', 'small_areas')] != [16, 4, 3, h, 3 * h]: return False
    if not all(all_in(m, 0, 1) for m in (case['inside'], case['roads'], case['streams'])): return False
    if not all(all_in(m, -big, big, NO_VALUE) for m in case['measured']): return False
    if not all(all_in(m, 0, 255, NO_CODE) for m in [*case['codes'], *case['years']]): return False
    if not all_in([case['areas'], case['small_areas']], 1, 10 ** 8): return False
    def limit(v, far): return -big <= v <= big and (not far or (0 <= v <= 10 ** 8 and v % 10_000 == 0))
    if own:
        if len(case['ranges']) != 19 or len(case['wanted']) != 5: return False
        for k, ranges in enumerate(case['ranges']):
            if not ranges: return False
            for r in ranges:
                if not all(limit(v, k >= 16) for v in r[1:]) or (r[0] == 'in' and r[1] >= r[2]): return False
        for codes, known in zip(case['wanted'], LISTS):
            if not codes or len(set(codes)) < len(codes) or not set(codes) <= set(known): return False
    else:
        if len(case['tables']) != 19 or len(case['lines']) != 5: return False
        for k, (tests, otherwise) in enumerate(case['tables']):
            labels = [t[2] for t in tests] + [otherwise]
            limits = [t[0] for t in tests]
            if not set(labels) <= {NONE, 1, 2, 3, 4, 5} or set(labels) == {NONE}: return False
            if not all(limit(v, k >= 16) for v in limits) or any(a >= b for a, b in zip(limits, limits[1:])): return False
        for lines in case['lines']:
            codes = [a for a, _ in lines]
            if not lines or len(set(codes)) < len(codes): return False
            if not all(0 <= a <= 255 and 1 <= l <= 5 for a, l in lines): return False
    for g, n in GROUPS.items():
        ws = case['weights'][g]
        if len(ws) != n or not all(0 <= v <= 100 for v in ws) or (c['total'] == 'refuse' and sum(ws) != 100): return False
    if own != (c['scale'] == 'own'): return False
    for s in case['sites']:
        if not size(s[0], w, h) or not all_in(s[0], 0, 1): return False
        if not all(-big <= v <= big or v == NO_VALUE for v in s[1:]): return False
    return True


def named(value, limits, high):
    return NONE if not 0 <= value <= high else sum(value >= v for v in limits)


def solve(case):
    """None when refused, or (figures by row, answers)."""
    if not accepted(case): return None
    c, W, own = case['choices'], case['weights'], 'ranges' in case
    h = len(case['inside']); w = len(case['inside'][0]) if h else 0
    land = [[usual([m[y][x] for m in case['years']], c['tie']) for x in range(3 * w)] for y in range(3 * h)]
    where = lambda m: [(x, y) for y, r in enumerate(m) for x, v in enumerate(r) if v == 1]
    roads, streams, houses = where(case['roads']), where(case['streams']), where(land)
    rows = []
    for y in range(h):
        row = []
        for x in range(w):
            if not case['inside'][y][x]: row.append((1,) + (NONE,) * 8); continue
            m = [answer(case, k, case['measured'][k][y][x]) for k in range(16)]
            s = [answer(case, k, case['codes'][k][y][x], True) for k in range(4)]
            cover = land[3 * y + 1][3 * x + 1]
            ground = answer(case, 4, cover or NO_CODE, True)
            away = [answer(case, 16, near(roads, x, y, case['areas'][y])), answer(case, 17, near(streams, x, y, case['areas'][y])),
                    answer(case, 18, near(houses, 3 * x + 1, 3 * y + 1, case['small_areas'][3 * y + 1]))]
            hundred = lambda v: NONE if v == NONE else 100 * v
            climate = add(W['climate'], m[0:4], 100)
            parts = [add(W['topsoil'], [m[4], m[5], m[6], s[0]]), add(W['subsoil'], [m[8], m[9], m[10], s[1]]),
                     add(W['rooting'], [m[4], m[7], m[8], m[11]]), hundred(s[2]), hundred(s[3])]
            soil = add(W['soil'], parts)
            top = add(W['topography'], m[12:15], 100)
            eco = add(W['ecology'], [m[15], ground], 100)
            far = add(W['distances'], away, 100)
            f = add(W['final'], [climate, soil, top, eco, far])
            seen = cover >= 5 if own else cover == 5 or cover >= 7
            state = 2 if not seen else 3 if f == NONE else 4
            if state < 4: cls = NONE
            elif c['scale'] == 'five': cls = 1 + sum(f >= v for v in (1_500_000, 2_500_000, 3_500_000, 4_500_000))
            elif c['scale'] == 'site': cls = int(f < 3_000_000)
            else: cls = int(f > 500_000)
            row.append((state, cls, cover, climate, soil, top, eco, far, f))
        rows.append(row)
    answers = []
    for pixels, dry, turn in case['sites']:
        inside = [rows[y][x] for x, y in where(pixels)]
        K = sum(r[0] == 4 for r in inside); S = sum(r[1] == 1 for r in inside)
        D = K if c['other'] == 'leave' else len(inside)
        if c['scale'] == 'five' or D == 0: a = (NONE, NONE)
        elif 2 * S >= D: a = (1, 10_000 * S // D)
        else: a = (0, 10_000 * (D - S) // D)
        way = named(turn, [225_000 + 450_000 * i for i in range(8)], 3_600_000)
        answers.append(a + (named(dry, [3_000_000, 20_000_000, 50_000_000, 65_000_000], 10 ** 9), way % 8 if way >= 0 else NONE))
    return rows, answers


def flat(case):
    """The numbers of a case, in the order that run.ml reads. Rows may be numpy arrays."""
    out = array('i')
    def row(r):
        out.append(len(r)); out.frombytes(r.astype('<i4').tobytes()) if hasattr(r, 'astype') else out.extend(r)
    def items(l, f):
        out.append(len(l))
        for v in l: f(v)
    grid = lambda g: items(g, row)
    grids = lambda g: items(g, grid)
    grid(case['inside']); grids(case['measured']); grids(case['codes']); grid(case['roads']); grid(case['streams'])
    grids(case['years']); row(case['areas']); row(case['small_areas'])
    if 'ranges' in case:
        out.append(1)
        kinds = {'in': 0, 'below': 1, 'above': 2}
        items(case['ranges'], lambda rs: items(rs, lambda r: out.extend([kinds[r[0]], *r[1:]])))
        items(case['wanted'], row)
    else:
        out.append(0)
        def one(t): items(t[0], lambda v: out.extend([v[0], int(v[1]), v[2]])); out.append(t[1])
        items(case['tables'], one)
        items(case['lines'], lambda ls: items(ls, out.extend))
    for g in GROUPS: row(case['weights'][g])
    for k, values in CHOICES.items(): out.append(values.index(case['choices'][k]))
    items(case['sites'], lambda s: (grid(s[0]), out.extend(s[1:])))
    return out


def read(path, w, h, sites):
    a = array('i'); a.frombytes(open(path, 'rb').read())
    if a[0] == 0: assert len(a) == 1; return None
    assert len(a) == 1 + 9 * w * h + 4 * sites
    f = [tuple(a[1 + 9 * i: 10 + 9 * i]) for i in range(w * h)]
    b = 1 + 9 * w * h
    return [f[y * w: y * w + w] for y in range(h)], [tuple(a[b + 4 * i: b + 4 * i + 4]) for i in range(sites)]
