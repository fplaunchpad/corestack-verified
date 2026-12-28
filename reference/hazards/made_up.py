"""Made-up inputs for hazards.py.

    python made_up.py SEED [COUNT]

Makes COUNT cases (default 20,000), of the seeds from SEED on, and prints how often each branch, limit,
tie and refusal is reached. A name with count 0 was not reached.

`case(seed)` gives (kind, arguments) of one case and depends only on the seed. Kinds are pixel, areas,
balance and fire. `answer(kind, arguments)` is what hazards.py says, or {'refused': reasons}. Both are
plain numbers, lists and dicts, so they can be written as JSON.
"""
import random
import sys
from collections import Counter
from math import isqrt

import hazards as h
from hazards import EVENT, M, NEITHER, NORMAL, UNKNOWN

FUNCTIONS = {'pixel': h.pixel, 'areas': h.areas, 'balance': h.balance, 'fire': h.fire}


# ---------------------------------------------------------------- one pixel
def one_way(r, Y, way):
    """An index and an edge for the ways 1 to 3, mostly near the limits."""
    low, high = h.limits_of_edge(way)
    edge = r.choice([low, high, r.randint(low, high), {1: 15_000, 2: -1_000_000, 3: 1_000_000}[way], max(low, 0), 2])
    far = 100_000_000
    near = [edge - 1, edge, edge + 1] + ([-edge - 1, -edge, -edge + 1] if way == 3 else [])
    near = [v for v in near if -far <= v <= far]
    return [r.choice(near) if r.random() < 0.7 else r.choice([-far, far, 0, r.randint(-far, far)]) for _ in range(Y)], edge


def by_z(r, Y, start, stop):
    """An index and an edge for way 0."""
    edge = r.choice([1, 500, 999, 1000, 1000, 1000, 1001, 10_000, r.randint(1, 10_000)])
    top, n = 10_000_000, stop - start + 1
    how = r.choice(['any', 'any', 'rare', 'few', 'same', 'whole', 'whole', 'none', 'top'])
    if how == 'none':
        base = [M] * n
    elif how == 'same':
        base = [r.choice([0, 7, top])] * n
    elif how == 'whole':
        # Half of the years 0 and half 2a: the mean and the deviation are a. Or one year in four is 4a:
        # mean a, and deviation 2a if the sum is divided by 3.
        a = r.choice([1, 2, 1000, 2000, 4000, 1000 * r.randint(1, 600)])
        part = [0, 2 * a] if r.random() < 0.6 else [0, 0, 0, 4 * a]
        base = (part * n)[:n // len(part) * len(part)]
        base += [M] * (n - len(base))
        r.shuffle(base)
    else:
        base = [{'any': r.randint(0, 5000), 'rare': r.choice([0, 0, 0, 0, r.randint(1, 9000)]),
                 'few': r.randint(0, 3), 'top': r.choice([top, top - 1, 0, 1])}[how] for _ in range(n)]
    present = [v for v in base if v != M]
    m, S, Q = len(present), sum(present), sum(v * v for v in present)
    D = m * Q - S * S
    index = []
    for _ in range(Y):                                      # years outside the baseline: near a limit or a half
        t = r.choice([edge, -edge, edge, -edge, 0, 500, r.randint(-3000, 3000)])
        if D == 0:
            v = r.choice([0, 7, 900])
        else:
            step = isqrt(t * t * D // 10**6) * (1 if t >= 0 else -1)
            v = (S + step) // m + r.choice([-1, 0, 0, 1, 2]) if r.random() < 0.8 else r.randint(0, top)
        index.append(min(max(v, 0), top))
    index[start - 1:stop] = base
    return index, edge


def greenness(r, Y, kinds):
    """Mostly the same greenness b in normal years, and values at the limits of the classes in the
    events and the years after them."""
    b = r.choice([500_000, 500_000, 20 * r.randint(1, 47_000), r.randint(1, 950_000), 20, 1, 1_000_000])
    marks = [b, b, b * 95 // 100, b * 95 // 100, b * 105 // 100, b * 8 // 10, b * 9 // 10, 0]
    noise = r.choice([0, 0, 0, 1, 2, 50_000])
    if r.random() < 0.05:
        b, marks = 0, [0, 1, 500_000]
    green = []
    for year in range(Y + 1):
        after = year > 0 and kinds[year - 1] == EVENT
        if year < Y and kinds[year] == EVENT or after and r.random() < 0.7:
            v = green[-1] if after and r.random() < 0.15 else r.choice(marks) + r.choice([-1, 0, 0, 1])
        else:
            v = b + r.randint(-noise, noise)
        green.append(v if v == M else min(max(v, 0), 1_000_000))
    return green


def pixel_case(r):
    Y = r.choice([1, 2, 3, 4, 5, 6, 8, 10, 12, 21, 22, 60, r.randint(1, 60)])
    way = r.choice([0, 0, 1, 2, 3])
    start, stop = r.choice([(1, Y), (1, Y), (1, max(1, Y - 1)), (r.randint(1, Y), Y),
                            sorted((r.randint(1, Y), r.randint(1, Y))), (Y, Y)])
    index, edge = by_z(r, Y, start, stop) if way == 0 else one_way(r, Y, way)
    spread = r.randint(0, 1)
    if way and r.random() < 0.3:                            # a few events in calm years
        calm = {1: edge, 2: edge, 3: 0}[way]
        hit = {1: min(edge + 1, 10**8), 2: max(edge - 1, -10**8), 3: min(edge + 1, 10**8)}[way]
        index = [hit if r.random() < 0.25 else calm for _ in range(Y)]
    holes = r.choice([0, 0, 0.1, 0.4])
    index = [M if r.random() < holes else v for v in index]
    green = greenness(r, Y, h.kinds_and_z(index, way, edge, spread, start, stop)[0])
    green = [M if r.random() < r.choice([0, 0, holes]) else v for v in green]
    share = r.choice([1, 1, 0.9, 0.5, 0.3, 0.15, 0])
    tree = [1 if r.random() < share else r.choice([0, 0, M]) for _ in range(Y)]
    if r.random() < 0.3:                                    # forest that comes, or that goes
        k = r.randint(0, Y)
        tree = r.choice([[0] * k + [1] * (Y - k), [1] * k + [0] * (Y - k)])
    a = dict(index=index, tree=tree, green=green, way=way, edge=edge, spread=spread, start=start, stop=stop,
             end=r.choice([Y, Y, r.randint(1, Y)]), reach=r.choice([0, 1, 2, 2, r.randint(0, 10)]),
             fill=r.randint(0, 1), latest=r.randint(0, 1), always=r.randint(0, 1),
             least=r.choice([1, 1, 1, 2, 3, r.randint(1, 60)]))
    _, c = h.normal_greenness(h.kinds_and_z(index, way, edge, spread, start, stop)[0], green,
                              h.forest_period(h.forest_years(tree, a['end'], a['reach'], a['fill']), a['latest']),
                              start, stop, a['always'])
    if c and r.random() < 0.15:                             # exactly enough normal years, or one too few
        a['least'] = min(c + r.randint(0, 1), 60)
    return spoil_pixel(r, a) if r.random() < 0.12 else a


def spoil_pixel(r, a):
    """The same case with one thing that has to be refused."""
    Y, way = len(a['index']), a['way']
    low, high = h.limits_of_edge(way)
    what = r.choice(['Y', 'index', 'tree', 'green', 'length of tree', 'length of green', 'start after stop', 'argument',
                     'argument', 'argument'])
    if what == 'Y':
        n = r.choice([0, 61])
        a.update(index=[0] * n, tree=[1] * n, green=[0] * (n + 1))
        if n:
            a.update(start=1, stop=n, end=n)
    elif what in ('index', 'tree', 'green'):
        bad = {'index': (-1, 10_000_001) if way == 0 else (-100_000_001, 100_000_001), 'tree': (-1, 2),
               'green': (-1, 1_000_001)}[what]
        a[what][r.randrange(len(a[what]))] = r.choice(bad + (M - 1, M + 1))
    elif what.startswith('length'):
        name = what[10:]
        a[name] = r.choice([a[name][:-1], a[name] + [1]])
    elif what == 'start after stop' and Y > 1:
        a['stop'] = r.randint(1, Y - 1)
        a['start'] = a['stop'] + 1
    else:
        name = r.choice(['way', 'edge', 'spread', 'start', 'stop', 'end', 'reach', 'fill', 'latest', 'always', 'least'])
        below, above = {'way': (-1, 4), 'edge': (low - 1, high + 1), 'start': (0, Y + 1), 'stop': (0, Y + 1),
                        'end': (0, Y + 1), 'reach': (-1, 11), 'least': (0, 61)}.get(name, (-1, 2))
        a[name] = r.choice([below, above, M])
    return a


# ---------------------------------------------------------------- the areas
def areas_case(r):
    end, W = r.choice([1, 2, 3, 5, 60]), r.choice([1, 2, 3, 8, 200])
    kind = r.choice(['pixels', 'any', 'halves', 'top'])
    used = r.choice([W, max(1, W // 2)])
    pixels = []
    for _ in range(r.choice([0, 1, 2, 5, 30])):
        area = {'pixels': 9_000_000 + r.randint(0, 5000), 'any': r.randint(1, 10**11),
                'halves': r.choice([1, 2500, 4999, 5000, 5001, 15_000]), 'top': 10**11 - r.randint(0, 1)}[kind]
        years = []
        for _ in range(end):
            s, one = r.choice([0, 1, 2, 3, 4, 4, 4, 4]), r.randint(1, 4)
            years.append((s, M, M) if s < 4 else (4, one, r.randint(1, 5) if one == 1 else 0))
        pixels.append([r.randint(0, used), area] + [list(v) for v in zip(*years)])
    if r.random() < 0.15:
        what = r.choice(['end', 'W', 'watershed', 'area', 'years', 'result'])
        p = r.choice(pixels) if pixels else None
        if what == 'end' or not p:
            end = r.choice([0, 61])
        elif what == 'W':
            W = r.choice([0, 1_000_001])
        elif what == 'watershed':
            p[0] = r.choice([-1, W + 1])
        elif what == 'area':
            p[1] = r.choice([0, 10**11 + 1])
        elif what == 'years':
            p[r.randint(2, 4)].append(0)
        else:
            for place, v in enumerate(r.choice([(5, M, M), (-1, M, M), (4, M, M), (4, 0, 1), (4, 5, 0), (4, 1, 0), (4, 1, 6),
                                                (4, 2, 1), (3, 1, 1), (0, 0, 0)])):
                p[2 + place][0] = v
    return dict(end=end, watersheds=W, pixels=pixels)


# ---------------------------------------------------------------- rain minus PET, and fire
def balance_case(r):
    top, years = 10_000_000, r.choice([1, 2, 3, 60])
    rain, pet = ([M if r.random() < 0.1 else r.choice([0, top, r.randint(0, 300_000)]) for _ in range(12 * years + 6)]
                 for _ in range(2))
    if r.random() < 0.2:
        what, one = r.randrange(3), r.choice([rain, pet])
        if what == 0:
            years = r.choice([0, 61])
        elif what == 1:
            one[:] = r.choice([one[:-1], one + [0], one[:-6]])
        else:
            one[r.randrange(len(one))] = r.choice([-1, top + 1])
    return dict(years=years, rain=rain, pet=pet)


def fire_case(r):
    n, holes, top = r.choice([1, 2, 3, 8, 16, 21, 60]), r.choice([0, 0.3, 0.6, 1]), 10_000_000
    values = r.choice([(0,), (0, 1, 2, 3), (0, top, top - 1), range(5000)])
    frp = [M if r.random() < holes else r.choice(values) for _ in range(n)]
    days = [M if r.random() < r.choice([holes, 0]) else r.choice([0, 0, 1, 2, 366]) for _ in range(n)]
    blank = r.randint(0, 1)
    if r.random() < 0.2:
        what = r.randrange(5)
        if what == 0:
            frp, days = r.choice([([], []), ([0] * 61, [0] * 61)])
        elif what == 1:
            days = days + [0]
        elif what == 2:
            frp[-1] = r.choice([-1, top + 1])
        elif what == 3:
            days[-1] = r.choice([-1, 367])
        else:
            blank = r.choice([-1, 2])
    return dict(frp=frp, days=days, blank=blank)


def case(seed):
    r = random.Random(f'hazards {seed}')
    kind = r.choices(['pixel', 'areas', 'balance', 'fire'], [16, 2, 1, 2])[0]
    return kind, {'pixel': pixel_case, 'areas': areas_case, 'balance': balance_case, 'fire': fire_case}[kind](r)


def answer(kind, arguments):
    try:
        return FUNCTIONS[kind](**arguments)
    except h.Refused as refused:
        return {'refused': refused.reasons}


# ---------------------------------------------------------------- what is reached
def tie(a, b):
    """Whether a / b lies in the middle between two whole numbers."""
    return 2 * a % (2 * b) == b


def reached_by_pixel(a, x):
    Y, way, end, edge = len(a['index']), a['way'], a['end'], a['edge']
    kinds, _ = h.kinds_and_z(a['index'], way, edge, a['spread'], a['start'], a['stop'])
    S, c = h.normal_greenness(kinds, a['green'], x['period'], a['start'], a['stop'], a['always'])
    low, high = h.limits_of_edge(way)
    for name in ('way', 'spread', 'fill', 'latest', 'always'):
        yield f'{name} {a[name]}'
    for name in ('reach', 'least', 'start', 'stop', 'end'):
        yield name, a[name]
    yield 'years', Y
    for kind in set(kinds):
        yield f'way {way}: {kind}'
    for name, holds in (('at the lower end', edge == low), ('at the upper end', edge == high)):
        if holds:
            yield f'way {way}: edge {name}'
    if way == 0:
        squares = h.squares_of_z(a['index'], a['spread'], a['start'], a['stop'])
        base = [v for v in a['index'][a['start'] - 1:a['stop']] if v != M]
        if set(squares) == {None} and any(v != M for v in a['index']):
            yield 'no z: ' + ('no year in the baseline' if not base else 'one year only' if len(base) == 1 else 'all equal')
        n, total = len(base), sum(base)
        for v, q in zip(a['index'], squares):
            if q is None:
                continue
            for sign, side in ((1, 'above'), (-1, 'below')):
                limit = sign * edge * edge
                if q == limit:
                    yield f'z exactly at the limit {side}'
                else:
                    # The same baseline with this year one step higher or lower, as if it stood outside.
                    under = q / h.signed_square(1000 * (n * v - total)) if q else None
                    if under and (q < limit) != (h.signed_square(1000 * (n * (v + 1) - total)) * under < limit):
                        yield f'z next to the limit {side}, less'
                    if under and (q > limit) != (h.signed_square(1000 * (n * (v - 1) - total)) * under > limit):
                        yield f'z next to the limit {side}, more'
            k = h.rounded_root(q)
            if h.signed_square(2 * k - 1) == 4 * q:
                yield 'z rounded from a half, ' + ('above 0' if q > 0 else 'below 0')
    else:
        for v in a['index']:
            for limit in (edge, -edge) if way == 3 else (edge,):
                if v != M and abs(v - limit) <= 1:
                    yield f'way {way}: {("one below", "at", "one above")[v - limit + 1]} {"-" if limit != edge else ""}edge'
    if any(kinds[k] == EVENT for k in range(end)):
        yield 'an event in the years that are judged'
        if kinds[end - 1] == EVENT:
            yield 'event in the last judged year' + (', which is the last of all' if end == Y else '')
    else:
        yield 'no event'
    given = [int(t == 1) for t in a['tree'][:end]]
    if given != x['forest']:
        yield 'a filled year'
        if any(t == M and f for t, f in zip(a['tree'], x['forest'])):
            yield 'a filled year whose map is missing'
    if x['forest'] != h.forest_years(a['tree'], end, a['reach'], 1 - a['fill']):
        yield 'fill makes a difference'
    if x['forest'] != h.forest_years(a['tree'], Y, a['reach'], a['fill'])[:end]:
        yield 'a tree after `end` would fill a year'
    if x['period'] != h.forest_period(x['forest'], 1 - a['latest']):
        yield 'latest makes a difference'
    length, first, last = x['period']
    yield 'period: ' + ('no forest at all' if not any(x['forest']) else 'empty, forest lost' if not length else
                        'all years' if length == end else 'a part')
    if length and any(x['forest'][:first - 1]):
        yield 'period: an earlier run of forest is left out'
    yield 'baseline: ' + ('no normal year' if c == 0 else 'too few normal years' if c < a['least'] else
                          'sum 0' if S == 0 else 'yes')
    if c == a['least']:
        yield 'baseline: exactly enough years'
    if c == a['least'] - 1:
        yield 'baseline: one year too few'
    if c and S % c:
        yield 'baseline: with a fraction'
        if tie(S, c):
            yield 'baseline: exactly a half'
    if any(kinds[k] == NORMAL and a['green'][k] == M for k in range(a['start'] - 1, a['stop'])):
        yield 'baseline: a normal year without greenness'
    if (S, c) != h.normal_greenness(kinds, a['green'], x['period'], a['start'], a['stop'], 1 - a['always']):
        yield 'always makes a difference'
    if a['always'] and a['stop'] > end and any(k == NORMAL for k in kinds[end:a['stop']]):
        yield 'always 1 with normal years after `end`'
    for k, state in enumerate(x['state']):
        yield f'state {state}'
        if state == 2:
            yield f'state 2, {kinds[k]}'
        g, after = a['green'][k], a['green'][k + 1]
        if state == 3:
            missing = [n for n, holds in (('baseline', x['baseline'] == M), ('greenness', g == M), ('next', after == M)) if holds]
            yield 'state 3, without ' + ' and '.join(missing)
        if state != 4:
            continue
        one, two = x['resistance_class'][k], x['resilience_class'][k]
        yield f'classes {one} and {two}'
        for name, v in (('year', g), ('next year', after)):
            if name == 'next year' and one > 1:
                continue
            for part in (95, 100, 105):
                gap = 100 * v * c - part * S
                if gap == 0:
                    yield f'greenness of the {name} exactly {part}%'
                elif -100 * c <= gap < 0:
                    yield f'greenness of the {name} just below {part}%'
                elif 0 < gap <= 100 * c:
                    yield f'greenness of the {name} just above {part}%'
        d, u = g * c - S, after * c - S
        for name, v in (('change', d),) + ((('rest', u),) if one == 1 else ()):
            yield f'{name}: ' + ('0' if v == 0 else 'less than 1' if abs(v) < c else 'exactly 1' if abs(v) == c else 'more than 1')
            yield f'{name}: ' + ('a loss' if v < 0 else 'no loss')
        if tie(1000 * S, max(abs(d), c)):
            yield 'resistance rounded from a half'
        if one == 1:
            if tie(1000 * max(abs(d), c), max(abs(u), c)):
                yield 'resilience rounded from a half'
            if two < 3:
                yield 'next year ' + ('the same' if after == g else 'lower' if after < g else 'higher but below 95%')
        if kinds[k + 1:k + 2] == [EVENT]:
            yield 'the next year is an event too'
        if k + 1 == Y:
            yield 'a score from the greenness after the last year'
    ones, twos = ([v for v in x[name] if v not in (M, 0)] for name in ('resistance_class', 'resilience_class'))
    yield 'means: ' + ('none' if not ones else 'one event' if len(ones) == 1 else 'several events') + \
        ('' if not ones or twos else ', resilience 0')
    for name, v in (('resistance', ones), ('resilience', twos)):
        if v and tie(sum(v), len(v)):
            yield f'means: {name} from a half'


def reached_by_areas(a, x):
    if not a['pixels']:
        yield 'areas: no pixels at all'
    here = {p[0] for p in a['pixels']}
    if 0 in here:
        yield 'areas: a pixel in no watershed'
    if a['pixels'] and set(range(1, a['watersheds'] + 1)) - here:
        yield 'areas: a watershed without pixels'
    for w in here - {0}:
        mine = [p for p in a['pixels'] if p[0] == w]
        yield 'areas: ' + ('one pixel' if len(mine) == 1 else 'several pixels')
        for k in range(a['end']):
            total = Counter()
            for p in mine:
                total[p[2][k]] += p[1]
                yield f'areas: state {p[2][k]}' + ('' if p[2][k] < 4 else f', classes {p[3][k]} and {p[4][k]}')
            for v in total.values():
                if v % 10_000 in (4999, 5000, 5001):
                    yield 'areas: ' + {4999: 'just below a half', 5000: 'exactly a half', 5001: 'just above a half'}[v % 10_000]


def reached_by_balance(a, x):
    for r, p, v in zip(a['rain'], a['pet'], x):
        yield 'balance: ' + ('both missing' if r == p == M else 'rain missing' if r == M else 'PET missing' if p == M else
                             'below 0' if v < 0 else 'above 0' if v else '0')


def reached_by_fire(a, x):
    for name, values, mean, factor in (('FRP', a['frp'], x['mean'], 100), ('days', a['days'], x['days'], 1000)):
        there = [v for v in values if v != M]
        yield f'fire: {name}, ' + ('all missing' if not there else 'none missing' if len(there) == len(values) else 'some missing')
        yield f'fire: {name}, blank {a["blank"]}' + (', result 0' if mean == 0 else '')
        if there and tie(factor * sum(there), len(values) if a['blank'] else len(there)):
            yield f'fire: {name}, mean from a half'
    if (x['mean'] == M) != (x['days'] == M):
        yield 'fire: only one of the lists is all missing'


def reached(kind, arguments, result):
    if isinstance(result, dict) and 'refused' in result:
        return {f'refused: {kind}, {reason}' for reason in result['refused']}
    return set({'pixel': reached_by_pixel, 'areas': reached_by_areas, 'balance': reached_by_balance,
                'fire': reached_by_fire}[kind](arguments, result))


def every(before, middles, after=''):
    return [f'{before}{m}{after}' for m in middles]


THREE = ['one below', 'at', 'one above']
NAMES = [
    *every('refused: pixel, ', ['way', 'number of years', 'length of tree', 'length of green', 'value of index',
                                'value of tree', 'value of green', 'edge', 'spread', 'start', 'stop', 'start after stop',
                                'end', 'reach', 'fill', 'latest', 'always', 'least']),
    *every('refused: areas, ', ['end', 'number of watersheds', 'watershed of a pixel', 'area of a pixel',
                                'years of a pixel', 'result of a pixel']),
    *every('refused: balance, ', ['number of years', 'length of rain', 'length of PET', 'value of rain', 'value of PET']),
    *every('refused: fire, ', ['number of years', 'lists of different lengths', 'value of FRP', 'value of days', 'blank']),
    *every('way ', range(4)), *[f'{n} {v}' for n in ('spread', 'fill', 'latest', 'always') for v in (0, 1)],
    *[f'way {w}: {k}' for w in range(4) for k in (EVENT, NORMAL, NEITHER, UNKNOWN) if k != NEITHER or w in (0, 3)],
    *[f'way {w}: edge at the {e} end' for w in range(4) for e in ('lower', 'upper')],
    *[f'way {w}: {t} edge' for w in (1, 2, 3) for t in THREE], *every('way 3: ', THREE, ' -edge'),
    *every('no z: ', ['no year in the baseline', 'one year only', 'all equal']),
    *[f'z {t}' for s in ('above', 'below') for t in (f'exactly at the limit {s}', f'next to the limit {s}, less',
                                                     f'next to the limit {s}, more')],
    *every('z rounded from a half, ', ['above 0', 'below 0']),
    'no event', 'an event in the years that are judged', 'event in the last judged year',
    'event in the last judged year, which is the last of all', 'a filled year', 'a filled year whose map is missing',
    'fill makes a difference', 'a tree after `end` would fill a year', 'latest makes a difference',
    *every('period: ', ['no forest at all', 'empty, forest lost', 'all years', 'a part', 'an earlier run of forest is left out']),
    *every('baseline: ', ['no normal year', 'too few normal years', 'sum 0', 'yes', 'exactly enough years', 'one year too few',
                          'with a fraction', 'exactly a half', 'a normal year without greenness']),
    'always makes a difference', 'always 1 with normal years after `end`', *every('state ', range(5)),
    'state 2, normal', 'state 2, neither',
    *every('state 3, without ', ['baseline', 'greenness', 'next', 'baseline and greenness', 'baseline and next',
                                 'greenness and next', 'baseline and greenness and next']),
    *every('classes 1 and ', range(1, 6)), *every('classes ', (2, 3, 4), ' and 0'),
    *[f'greenness of the {y} {w} {p}%' for y in ('year', 'next year') for p in (95, 100, 105)
      for w in ('just below', 'exactly', 'just above')],
    *[f'{n}: {v}' for n in ('change', 'rest') for v in ('0', 'less than 1', 'exactly 1', 'more than 1', 'a loss', 'no loss')],
    'resistance rounded from a half', 'resilience rounded from a half',
    *every('next year ', ['the same', 'lower', 'higher but below 95%']), 'the next year is an event too',
    'a score from the greenness after the last year',
    *every('means: ', ['none', 'one event', 'several events', 'one event, resilience 0', 'several events, resilience 0',
                       'resistance from a half', 'resilience from a half']),
    *every('areas: ', ['no pixels at all', 'a pixel in no watershed', 'a watershed without pixels', 'one pixel',
                       'several pixels', 'just below a half', 'exactly a half', 'just above a half']),
    *every('areas: state ', range(4)), *every('areas: state 4, classes 1 and ', range(1, 6)),
    *every('areas: state 4, classes ', (2, 3, 4), ' and 0'),
    *every('balance: ', ['both missing', 'rain missing', 'PET missing', 'below 0', '0', 'above 0']),
    *[f'fire: {n}, {t}' for n in ('FRP', 'days') for t in ('all missing', 'some missing', 'none missing', 'blank 0', 'blank 1',
                                                           'blank 0, result 0', 'blank 1, result 0', 'mean from a half')],
    'fire: only one of the lists is all missing']
VALUES = {'reach': range(11), **{name: range(1, 61) for name in ('least', 'start', 'stop', 'end', 'years')}}


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 20_000
    seen, made, refused = Counter(), Counter(), Counter()
    for k in range(seed, seed + count):
        kind, arguments = case(k)
        result = answer(kind, arguments)
        made[kind] += 1
        refused[kind] += 'refused' in result
        seen.update(reached(kind, arguments, result))
    for name in NAMES:
        print(f'{seen[name]:7} {name}')
    for name, values in VALUES.items():
        print(f'{name}: ' + ', '.join(f'{v} {seen[name, v]}x' for v in values))
    for name in seen:
        if name not in NAMES and not isinstance(name, tuple):
            print(f'{seen[name]:7} {name}   (NOT IN THE LIST)')
    for kind in made:
        print(f'{kind}: {made[kind]} cases, {refused[kind]} refused')
    missed = [n for n in NAMES if not seen[n]] + [f'{n} {v}' for n in VALUES for v in VALUES[n] if not seen[n, v]]
    print('not reached: ' + ('; '.join(missed) or 'none'))


if __name__ == '__main__':
    main()
