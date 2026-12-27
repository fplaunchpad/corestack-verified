"""Random small inputs that reach every branch of the rule, and every kind of refusal.

usage: cases.py [COUNT] [SEED] [OUT_DIR]

Each input goes through second.py and through `truth`, which works out every single result from the
sentence of the rule that defines it, with fractions, and shares no code with second.py. Each refusal
is a good input with one thing made wrong, and its neighbour on the good side of the limit has to pass.
The run fails if a branch in BRANCHES is never reached. With OUT_DIR, the inputs are written there as
NUMBER.txt in the format of second.py, and what second.py prints for them as NUMBER.out.
"""
import collections, contextlib, copy, io, math, pathlib, random, sys
from fractions import Fraction
import second
from second import Refused

TOP = 10 ** 14
BRANCHES = '''pixels|layer|gaps 0 with a gap|gaps 1 with a gap|no data in one year|no data at all|never wet|wet only in the last year|
wet in a year that is missing|class outside 1 to 13|split 0, several watersheds|split 1, several watersheds|split 1, a watershed that holds nothing|
0 in a list|0 twice in a list|pixel in no watershed|pixel in no watershed, no 0 in the list, split 1|left-over missing|centimetres left by the division|
no bodies|bare 0, a watershed without a body|bare 1, a watershed without a body|base 0, a dry year|base 1, a dry year|base 1, a dry watershed|
crops missing in kharif|crops missing outside kharif|no crops|crops none counts|share above 100%|missing body with others|
size -1|size 0|size 1|size 2|size 3|at a limit of a size|just below a limit of a size|extent given|extent from the newest year|extent from an older year|
extent from the total area|no extent|extent of 0 given|share missing|area missing, shares there|tolerance used up|a mean that ends in a half'''.replace('\n', '').split('|')


# The rule, one result at a time

def near(x): return math.floor(x + Fraction(1, 2))


def truth(kind, g):
    n, W, lists, gaps, split, base, bare = (g[k] for k in ('n', 'W', 'lists', 'gaps', 'split', 'base', 'bare'))
    B, Y, S = range(len(lists)), range(n), range(3)
    if kind == 'pixels':
        wet = lambda c, s: 2 + s <= c <= 4
        seen = lambda c: c in range(1, 14)
        own = [[p for p in g['pixels'] if p[1] == b + 1] for b in B]
        def gone(b, y):
            blind = [p for p in own[b] if not seen(p[3][y])]
            return len(blind) == len(own[b]) or (gaps == 1 and len(blind) > 0)
        def amount(b, y, s, holder=None):       # y None: the extent
            chosen = [p for p in own[b] if holder is None or p[2] == holder]
            if y is None:
                if not any(seen(c) for p in own[b] for c in p[3]): return -1
                return sum(p[0] for p in chosen if max(wet(c, 0) for c in p[3]))
            return -1 if gone(b, y) else sum(p[0] for p in chosen if wet(p[3][y], s))
    else:
        def extent(b):
            if g['extents'][b] > 0: return g['extents'][b]
            for y in Y[::-1]:
                a, k = g['values'][b][y][:2]
                if a > 0 and k > 0: return near(Fraction(a) / Fraction(k, 1_000_000))
            return g['totals'][b] if g['totals'][b] > 0 else -1
        def amount(b, y, s, holder=None):
            if y is None: return extent(b)
            ks = g['values'][b][y][1:]
            return -1 if min(ks) == -1 or extent(b) == -1 else near(Fraction(ks[s], 1_000_000) * extent(b))

    def part(b, w, y, s):
        """What watershed w (0: the left-over) gets, or None if the body has no part for it."""
        places = [i for i, v in enumerate(lists[b]) if v == w]
        if split:
            if not places and not (w == 0 and any(p[2] == 0 for p in own[b])): return None
            return amount(b, y, s, w)
        if not places: return None
        t, m = amount(b, y, s), len(lists[b])
        return -1 if t == -1 else sum(t // m + (i < t % m) for i in places)
    def gathered(w, y, s, none):
        parts = [p for p in (part(b, w, y, s) for b in B) if p is not None]
        return none if not parts else -1 if min(parts) == -1 else sum(parts)
    def average(values): return near(Fraction(sum(values), len(values))) if values else -1

    areas = [[tuple(amount(b, y, s) for s in S) for y in Y] for b in B]
    extents = [amount(b, None, 0) for b in B]
    shares = [[tuple(-1 if areas[b][y][s] == -1 or extents[b] < 1 else near(Fraction(10 ** 6 * areas[b][y][s], extents[b])) for s in S) for y in Y] for b in B]
    def size(e): return -1 if e < 0 else 0 if e < 5_000_000 else 1 if e < 10_000_000 else 2 if e < 50_000_000 else 3
    empty = 0 if bare else -1
    w_areas = [[tuple(gathered(w, y, s, empty) for s in S) for y in Y] for w in range(1, W + 1)]
    w_extent = [gathered(w, None, 0, empty) for w in range(1, W + 1)]
    of_water, of_crops, means, ratios = [], [], [], []
    for a, e, land in zip(w_areas, w_extent, g['crops']):
        of_water.append(tuple(average([near(Fraction(10 ** 6 * a[y][s], e if base else a[y][0])) for y in Y
                                       if a[y][s] >= 0 and (e if base else a[y][0]) > 0]) for s in S))
        def cropped(y, s):
            one, other, two, three = land[y]; needed = {0: [one, two, three], 1: [other, two, three], 2: [three]}[s]
            return None if min(needed) < 0 or max(needed) == 0 else sum(needed)
        of_crops.append(tuple(average([near(10 ** 6 * Fraction(a[y][s], cropped(y, s))) for y in Y if a[y][s] >= 0 and cropped(y, s)]) for s in S))
        k, r = ([a[y][s] for y in Y if a[y][s] >= 0] for s in (0, 1))
        means.append((average(k), average(r))); ratios.append(near(10 ** 4 * Fraction(sum(r), sum(k))) if sum(k) else -1)
    return second.Result(areas, extents, shares, [size(e) for e in extents], w_areas, w_extent, of_water, of_crops, means, ratios,
                         [tuple(gathered(0, y, s, 0) for s in S) for y in Y], gathered(0, None, 0, 0))


# Random inputs

def a_list(R, W):
    inside = R.sample(range(1, W + 1), R.randint(0, min(W, 3)))
    out = inside + [0] * R.choice([0, 0, 0, 1, 2] if inside else [1, 2]); R.shuffle(out); return out


def crops(R, n, W):
    one = lambda: R.choice([-1, 0, 0, 10_000, R.randint(10_000, 10 ** 8), R.randint(10_000, 10 ** 8), R.randint(10_000, 10 ** 8)])
    dull = R.choice([None, None, None, -1, 0])
    return [[tuple(one() if dull is None else dull for _ in range(4)) for _ in range(n)] for _ in range(W)]


def random_pixels(R):
    n, W, B = R.randint(1, 5), R.randint(1, 4), R.choice([0, 1, 1, 2, 3, 5])
    lists = [a_list(R, W) for _ in range(B)]; rows = []
    for b, touched in enumerate(lists, 1):
        mood = R.choice(['any', 'any', 'any', 'dry', 'blind', 'last', 'full']); size = R.choice([1, 2, 3, 6])
        lost = {y for y in range(n) if R.random() < .15}
        for _ in range(size):
            classes = []
            for y in range(n):
                c = {'any': R.choice([2, 2, 3, 3, 4, 4, 1, 6, 13, 0]), 'dry': R.choice([1, 5, 6, 8, 13]), 'blind': R.choice([0, 14, 255, -1]),
                     'last': R.choice([2, 3, 4]) if y == n - 1 else R.choice([1, 5, 12]), 'full': R.choice([2, 3, 4])}[mood]
                classes.append(R.choice([0, 255, -1, 14, 10 ** 30, -10 ** 30]) if y in lost else c)
            area = R.choice([1_000_000, 10_000, 2_000_000_000, R.randint(10_000, 3_000_000), R.randint(900_000, 1_000_000)])
            rows.append((area, b, R.choice(touched + [0]) if R.random() < .3 else R.choice(touched), tuple(classes)))
        if size == 1 and R.random() < .5:
            limit = R.choice([5_000_000, 10_000_000, 50_000_000]); rows[-1] = (limit - R.randint(0, 1), *rows[-1][1:])
    R.shuffle(rows)
    return 'pixels', dict(n=n, W=W, lists=lists, pixels=rows, crops=crops(R, n, W), gaps=R.randint(0, 1), split=R.randint(0, 1), base=R.randint(0, 1), bare=R.randint(0, 1))


def random_layer(R):
    n, W, B = R.randint(1, 5), R.randint(1, 4), R.choice([0, 1, 1, 2, 3, 5]); extents, totals, values = [], [], []
    for _ in range(B):
        e = R.choice([R.randint(1, 10 ** 8), R.randint(1, 10 ** 8), 5_000_000, 9_999_999, 1, R.randint(1, 10 ** 12)]); years = []
        given = R.choice([e, e, 0, -1])
        for _ in range(n):
            ks = sorted((R.choice([0, 0, 1_000_000, R.randint(0, 1_000_000), R.randint(0, 20)]) for _ in range(3)), reverse=True)
            a = near(Fraction(e * ks[0], 10 ** 6))
            if R.random() < .3: a = max(0, a + R.choice([-1, 1]) * (1 + e // 10 ** 6))
            if R.random() < .15: ks[R.randrange(3)] = -1
            if R.random() < .15: a = -1
            if R.random() < .15: a, ks = 0, [0, 0, 0]
            if given < 1: a = min(a, 10 ** 7 * ks[0]) if ks[0] > 0 else a      # keeps a recovered extent in bounds
            years.append((a, *ks))
        extents.append(given); totals.append(R.choice([-1, 0, e, R.randint(1, 10 ** 8)])); values.append(years)
    return 'layer', dict(n=n, W=W, lists=[a_list(R, W) for _ in range(B)], extents=extents, totals=totals, values=values,
                         crops=crops(R, n, W), gaps=R.randint(0, 1), split=0, base=R.randint(0, 1), bare=R.randint(0, 1))


def large():
    """The largest allowed numbers."""
    none = [(0, 0, 0, 0)]
    args = dict(gaps=0, split=0, base=0, bare=0)
    rows = [(2_000_000_000, 1, 1, (4,))] * 50_000
    yield 'pixels', dict(n=1, W=1, lists=[[1]], pixels=rows, crops=[[(10_000, 10_000, 0, 10_000)]], **args)
    yield 'pixels', dict(n=1, W=1, lists=[[1]], pixels=rows[1:] + [(1_999_999_999, 1, 1, (3,))], crops=[[(TOP,) * 4]], **args)
    yield 'pixels', dict(n=100, W=99, lists=[list(range(99, 0, -1)) + [0], [0] * 100], pixels=[(2_000_000_000 - i, 1 + i % 2, 0, tuple((i + y) % 6 for y in range(100))) for i in range(60)],
                         crops=[[(TOP,) * 4] * 100] * 99, **{**args, 'base': 1})
    for years in ([(TOP, 1_000_000, 1_000_000, 1_000_000)] * 2, [(TOP - 7, 1_000_000, 999_999, 1), (0, 0, 0, 0)]):
        yield 'layer', dict(n=2, W=1, lists=[[1, 0, 0]], extents=[TOP], totals=[TOP], values=[years], crops=[[(10_000, 0, 0, 10_000), (TOP,) * 4]], **args)
    # just below a half, and a share above 2^53: arithmetic in floating point gets both wrong
    yield 'layer', dict(n=1, W=1, lists=[[1]], extents=[99_999_999_500_001], totals=[-1], values=[[(-1, 999_999, 999_999, 1)]], crops=[none], **args)
    for land in (10_007, 10_009, 10_037): yield 'pixels', dict(n=1, W=1, lists=[[1]], pixels=rows, crops=[[(0, 0, 0, land)]], **args)
    yield 'layer', dict(n=1, W=2, lists=[[1, 2], [2]], extents=[-1, -1], totals=[TOP, -1], values=[[(TOP // 2, 500_001, 3, 3)], [(1, 1_000_000, 0, 0)]], crops=[none, none], **args)


# Branches reached

def branches(kind, g, r):
    out, n = {kind}, g['n']; add = lambda name, yes: out.add(name) if yes else None
    inside = {w for l in g['lists'] for w in l}
    for b, l in enumerate(g['lists']):
        add('0 in a list', 0 in l); add('0 twice in a list', l.count(0) > 1)
        add(f'size {r.size[b]}', True); add('at a limit of a size', r.extent[b] in (5_000_000, 10_000_000, 50_000_000)); add('just below a limit of a size', r.extent[b] in (4_999_999, 9_999_999, 49_999_999))
        add('missing body with others', (-1,) * 3 in r.areas[b] and any(set(l) & set(m) - {0} for i, m in enumerate(g['lists']) if i != b))
        if not g['split'] and len(l) > 1: add('split 0, several watersheds', True); add('centimetres left by the division', r.extent[b] > 0 and r.extent[b] % len(l))
        if kind == 'pixels':
            own = [p for p in g['pixels'] if p[1] == b + 1]; known = [[1 <= p[3][y] <= 13 for p in own] for y in range(n)]; holders = {p[2] for p in own}
            partial = [any(k) and not all(k) for k in known]
            add('gaps 0 with a gap', not g['gaps'] and any(partial)); add('gaps 1 with a gap', g['gaps'] and any(partial))
            add('no data in one year', any(not any(k) for k in known) and any(map(any, known))); add('no data at all', not any(map(any, known)))
            add('never wet', r.extent[b] == 0); add('class outside 1 to 13', any(partial))
            add('wet only in the last year', n > 1 and r.areas[b][-1][0] > 0 and all(y[0] == 0 for y in r.areas[b][:-1]))
            add('wet in a year that is missing', any(r.areas[b][y][0] == -1 and any(2 <= p[3][y] <= 4 for p in own) for y in range(n)))
            add('split 1, several watersheds', g['split'] and len(holders - {0}) > 1); add('split 1, a watershed that holds nothing', g['split'] and set(l) - holders - {0})
            add('pixel in no watershed', 0 in holders); add('pixel in no watershed, no 0 in the list, split 1', g['split'] and 0 in holders and 0 not in l)
        else:
            years, e = g['values'][b], g['extents'][b]; good = [y for y in range(n) if years[y][0] > 0 and years[y][1] > 0]
            add('extent given', e > 0); add('extent of 0 given', e == 0)
            if e < 1:
                add('extent from the newest year', good and good[-1] == n - 1); add('extent from an older year', good and good[-1] < n - 1)
                add('extent from the total area', not good and g['totals'][b] > 0); add('no extent', not good and g['totals'][b] < 1)
            add('share missing', any(-1 in y[1:] for y in years)); add('area missing, shares there', any(y[0] == -1 and -1 not in y[1:] for y in years))
            add('tolerance used up', e > 0 and any(-1 not in y and abs(near(Fraction(e * y[1], 10 ** 6)) - y[0]) == 1 + e // 10 ** 6 for y in years))
    add('left-over missing', -1 in [r.left_extent, *(a for y in r.left_areas for a in y)])
    add('no bodies', not g['lists'])
    for w in range(g['W']):
        dry = any(y[0] == 0 for y in r.ws_areas[w]); add(f'bare {g["bare"]}, a watershed without a body', w + 1 not in inside)
        add(f'base {g["base"]}, a dry year', dry and r.ws_extent[w] > 0); add('base 1, a dry watershed', g['base'] and r.ws_extent[w] == 0)
        land = g['crops'][w]; add('crops missing in kharif', any(y[0] == -1 for y in land)); add('crops missing outside kharif', any(y[1] == -1 for y in land))
        add('no crops', any(y == (0,) * 4 for y in land)); add('crops none counts', r.of_crops[w][0] == -1 and r.ws_areas[w][0][0] != -1); add('share above 100%', max(r.of_crops[w]) > 1_000_000)
        kharif = [y[0] for y in r.ws_areas[w] if y[0] >= 0]; add('a mean that ends in a half', kharif and 2 * sum(kharif) % len(kharif) == 0 and sum(kharif) % len(kharif))
    return out


# Refusals: a good input, one change, the reason; and the nearest changes that have to pass

def put(*path_and_value):
    *path, last, value = path_and_value
    def change(g):
        at = g
        for k in path: at = at[k]
        at[last] = value
    return change


GOOD_P = dict(n=2, W=3, lists=[[1, 2], [3, 0]], pixels=[[1_000_000, 1, 1, [2, 3]], [1_000_000, 1, 2, [4, 6]], [1_000_000, 2, 3, [6, 2]]],
              crops=[[[0, 0, 0, 0], [0, 0, 0, 0]] for _ in range(3)], gaps=0, split=0, base=0, bare=0)
GOOD_L = dict(n=2, W=3, lists=[[1, 2], [3, 0]], extents=[40_000_000, 10_000_000], totals=[-1, -1],
              values=[[[30_000_000, 750_000, 400_000, 0], [0, 0, 0, 0]], [[-1, -1, -1, -1], [10_000_000, 1_000_000, 1_000_000, 1_000_000]]],
              crops=[[[0, 0, 0, 0], [0, 0, 0, 0]] for _ in range(3)], gaps=0, split=0, base=0, bare=0)


def both(*changes):
    def change(g):
        for c in changes: c(g)
    return change


def years_long(n, kind):
    def change(g):
        g['n'] = n; g['crops'] = [[[0] * 4] * n] * 3
        if kind == 'pixels': g['pixels'] = [[*p[:3], [2] * n] for p in g['pixels']]
        else: g['values'] = [[[-1] * 4] * n] * 2
    return change


def common(kind):
    for name in ('gaps', 'split', 'base', 'bare'):
        for v in (2, -1): yield 'argument', put(name, v)
        if (name, kind) != ('split', 'layer'): yield None, put(name, 1)
    yield 'number', years_long(0, kind); yield None, years_long(1, kind); yield None, years_long(100, kind); yield 'number', years_long(101, kind)
    yield 'number', both(put('W', 0), put('crops', []))
    yield 'list', put('lists', 1, []); yield 'list', put('lists', 1, [3, 0, 3]); yield None, put('lists', 1, [0, 3, 0])
    yield 'number', put('lists', 1, [3, 4]); yield 'number', put('lists', 1, [3, -1]); yield None, put('lists', 1, [3, 1, 2])
    yield None, put('lists', 1, [3] + [0] * 99); yield 'number', put('lists', 1, [3] + [0] * 100)
    for i in range(4):
        for v in (-2, 1, 9_999, TOP + 1): yield 'number', put('crops', 2, 1, i, v)
        for v in (-1, 0, 10_000, TOP): yield None, put('crops', 2, 1, i, v)
    yield 'shape', lambda g: g['crops'].pop(); yield 'shape', lambda g: g['crops'][1].pop(); yield 'shape', lambda g: g['crops'][1][0].pop()
    yield 'shape', lambda g: g['crops'].append(g['crops'][0]); yield 'shape', lambda g: g['crops'][2].append([0] * 4)


def with_pixels():
    yield from common('pixels')
    for v in (9_999, 0, -1, 2_000_000_001): yield 'number', put('pixels', 1, 0, v)
    for v in (10_000, 2_000_000_000): yield None, put('pixels', 1, 0, v)
    for v in (0, 3, -1): yield 'number', put('pixels', 1, 1, v)
    for v in (-1, 4): yield 'number', put('pixels', 1, 2, v)
    yield None, put('pixels', 1, 2, 0); yield 'elsewhere', put('pixels', 1, 2, 3); yield 'elsewhere', both(put('split', 1), put('pixels', 1, 2, 3))
    for v in (0, 14, 255, -1, 10 ** 20): yield None, put('pixels', 1, 3, 0, v)
    yield 'shape', lambda g: g['pixels'][2][3].pop(); yield 'shape', lambda g: g['pixels'][0][3].append(2)
    yield 'no pixel', lambda g: g['pixels'].pop(); yield 'no pixel', lambda g: g['lists'].append([1])
    many = [[2_000_000_000, 1, 1, [2, 2]]] * 49_999
    yield None, put('pixels', many + [[1_999_990_000, 1, 1, [2, 2]], [10_000, 2, 3, [2, 2]]])
    yield 'sum', put('pixels', many + [[1_999_990_001, 1, 1, [2, 2]], [10_000, 2, 3, [6, 6]]])


def with_layer():
    yield from common('layer')
    yield 'split', put('split', 1); yield 'split', both(put('split', 1), *(put(k, []) for k in ('lists', 'extents', 'totals', 'values')))
    for table in ('extents', 'totals'):
        for v in (-2, TOP + 1): yield 'number', put(table, 0, v)
        yield 'shape', lambda g, t=table: g[t].pop()
    yield 'number', put('values', 1, 0, 0, TOP + 1); yield 'number', put('values', 1, 0, 0, -2)
    for i in (1, 2, 3):
        yield 'number', put('values', 1, 0, i, -2); yield 'number', put('values', 1, 0, i, 1_000_001); yield None, put('values', 1, 0, i, 1_000_000)
    yield 'shape', lambda g: g['values'].pop(); yield 'shape', lambda g: g['values'][0].pop(); yield 'shape', lambda g: g['values'][1][1].pop()
    yield 'order', put('values', 0, 0, 2, 750_001); yield None, put('values', 0, 0, 2, 750_000)
    yield 'order', put('values', 0, 0, 3, 400_001); yield None, put('values', 0, 0, 3, 400_000)
    yield 'order', both(put('values', 0, 0, 0, -1), put('values', 0, 0, 2, 750_001))
    yield None, both(put('values', 0, 0, 1, -1), put('values', 0, 0, 3, 500_000))
    for v in (30_000_042, 29_999_958): yield 'disagree', put('values', 0, 0, 0, v)
    for v in (30_000_041, 29_999_959, -1): yield None, put('values', 0, 0, 0, v)
    for e in (-1, 0): yield None, both(put('extents', 0, e), put('values', 0, 0, 0, 30_000_042))
    for i in (1, 2, 3): yield None, both(put('values', 0, 0, 0, 1), put('values', 0, 0, i, -1))
    # a tolerance that is not a whole number: 1 + 1.5 allows 2 and not 3
    small = lambda a: both(put('extents', 0, 1_500_000), put('values', 0, 0, [a, 1_000_000, 0, 0]))
    yield None, small(1_500_002); yield 'disagree', small(1_500_003)
    empty = [[-1] * 4] * 2
    for one, why in ((TOP - 10_000_000, None), (TOP - 9_999_999, 'sum')):
        yield why, both(put('values', 0, empty), put('extents', 0, one))
        yield why, both(put('values', 0, empty), put('extents', 0, -1), put('totals', 0, one))
    yield 'sum', both(put('extents', 0, -1), put('values', 0, 0, [TOP, 1, 0, 0]))
    yield None, both(put('extents', 0, 0), put('totals', 0, TOP), put('values', 0, 0, [1, 1, 0, 0]))


def ask(kind, g):
    try: return (second.pixels if kind == 'pixels' else second.layer)(**g)
    except Refused as e: return e.why


def main(count=4000, seed=1, out=None):
    R = random.Random(seed); bad, met, reasons = 0, collections.Counter(), collections.Counter()
    inputs = [(random_pixels if i % 2 else random_layer)(R) for i in range(count)] + list(large())
    for i, (kind, g) in enumerate(inputs):
        got = ask(kind, g)
        if isinstance(got, str) or got != truth(kind, g):
            bad += 1
            if bad < 4: print('DIFFERENT', kind, str(g)[:600]); print(got if isinstance(got, str) else [f for f, a, b in zip(got._fields, got, truth(kind, g)) if a != b])
            continue
        met.update(branches(kind, g, got))
        if out:
            path = pathlib.Path(out); path.mkdir(parents=True, exist_ok=True); text = io.StringIO()
            rows = list(zip(g['extents'], g['totals'], g['values'])) if kind == 'layer' else None
            second.write(path / f'{i}.txt', kind, g['n'], g['W'], g['lists'], rows, g.get('pixels', []), g['crops'], g['gaps'], g['split'], g['base'], g['bare'])
            with contextlib.redirect_stdout(text): second.show(second.run(path / f'{i}.txt'))
            (path / f'{i}.out').write_text(text.getvalue())
            if second.run(path / f'{i}.txt') != got: bad += 1; print(f'{i}: another result after writing and reading')
    print(f'{len(inputs)} inputs, {bad} differ from the definitions one by one')
    lost = [b for b in BRANCHES if not met[b]]; rare = min((met[b], b) for b in BRANCHES)
    print(f'{len(BRANCHES) - len(lost)} of {len(BRANCHES)} branches reached; the rarest {rare[0]} times: {rare[1]}')
    for b in lost: print('  NOT REACHED:', b)
    passed = 0
    for kind, good, changes in (('pixels', GOOD_P, with_pixels()), ('layer', GOOD_L, with_layer())):
        for i, (why, change) in enumerate(changes):
            g = copy.deepcopy(good); change(g); got = ask(kind, g)
            if why is None:
                passed += 1; fine = not isinstance(got, str) and (sum(map(len, g['lists'])) > 90 or len(g.get('pixels', [])) > 99 or got == truth(kind, g))
            else: reasons[why] += 1; fine = got == why
            if not fine: bad += 1; print(f'{kind}, change {i}: {why or "should pass"}, but {got if isinstance(got, str) else "it passes or differs"}')
    unseen = set(second.REASONS) - set(reasons)
    print(f'{sum(reasons.values())} refused inputs, of every kind: {dict(reasons)}; {passed} neighbours that pass')
    for r in unseen: print('  NOT REFUSED FOR:', r)
    print('all as it should be' if not (bad or lost or unseen) else 'NOT AS IT SHOULD BE'); sys.exit(bool(bad or lost or unseen))


if __name__ == '__main__': main(*map(int, sys.argv[1:3]), *sys.argv[3:4])
