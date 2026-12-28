"""Made-up inputs for rule_1.py and rule_2.py, with counts of what they reach.

    made_up.py SEED [COUNT] [FILE]

COUNT is the number of cases of each kind. FILE gets one line of JSON for each case: the kind,
the arguments by name, and the answer or {"refused": reason}. The same seed gives the same cases.
It also checks itself: a case with one planted fault is refused with the reason of the fault, one
with two with the earlier reason, and one without a fault is answered.
"""
import json
import random
import re
import sys
from collections import Counter
from pathlib import Path

import rule_1 as one
import rule_2 as two
from rule_1 import HECTARE, M, MOST_AREA

tags = Counter()          # what the makers themselves count
planted = []              # the names of the faults of the last case

ORDER = ['Argument', 'Size', 'Range', 'Clash']
HUGE = 10**15


def shift(r, v, low, high):
    """v or a number beside it, inside the range."""
    return min(high, max(low, v + r.choice([0, 0, 0, -1, 1])))


def lines_of(r, keys, make, others=()):
    """A layer in which each key has no line, one, two alike, or two that differ in one field.
    `make` gives the fields of one line. Some lines have a key that nobody asks for."""
    mode = r.random()
    if mode < 0.05:
        return None
    if mode < 0.08:
        return []
    lines = []

    def fields():
        return [M if r.random() < 0.05 else v for v in make()]

    for key in keys:
        times = r.choice([0] + [1] * 9 + [2, 2])
        first = fields()
        lines += [(key, *first)] * min(times, 1)
        if times == 2:
            again = list(first)
            if r.random() < 0.7:
                i = r.randrange(len(again)) if again else 0
                if again:
                    again[i] = M if r.random() < 0.3 else make()[i]
            lines.append((key, *again))
            if r.random() < 0.2:
                lines.append((key, *first))
    for key in others:
        if r.random() < 0.3:
            lines.append((key, *fields()))
    r.shuffle(lines)
    return lines


def asked(r):
    W = r.choice([1, 2, 3, 5, 100_000])
    return dict(W=W, w=r.choice([1, W, r.randint(1, W)]))


def layer_for(r, case, make):
    W, w = case['W'], case['w']
    return lines_of(r, [w], make, [k for k in (w + 1, w - 1, W + 1, 10**12) if k > 0 and k != w])


def add_line(c, name, *fields, key=None):
    return {name: list(c[name] or []) + [(key or c.get('W', 1), *fields)]}


def key_faults(name, fields):
    """Faults that every layer can have. `fields` is the number of its fields."""
    return {f'Range: key 0 in {name}': lambda c: {name: list(c[name] or []) + [(0, *[M] * fields)]},
            f'Range: key M in {name}': lambda c: {name: [(M, *[M] * fields)] + list(c[name] or [])}}


def value_faults(name, limits):
    """One below the least and one above the most, in a line that is used and in one that is not."""
    faults = {}
    for i, (low, high) in enumerate(limits):
        for v, text in ((low - 1, 'below'), (high + 1, 'above')):
            def change(c, i=i, v=v):
                fields = [M] * len(limits)
                fields[i] = v
                return {name: list(c[name] or []) + [(c.get('W', 1) + 5, *fields)]}
            faults[f'Range: field {i + 1} of {name} {text} its range'] = change
    return faults


def W_faults(asks=True):
    faults = {'Size: W is 100,001': lambda c: dict(W=100_001)}
    if asks:                              # a w that is planted outside stays outside
        faults['Size: W is 100,001'] = lambda c: dict(W=100_001, w=100_002 if c['w'] > c['W'] else c['w'])
        faults.update({'Argument: w is 0': lambda c: dict(w=0),
                       'Argument: w is W + 1': lambda c: dict(w=c['W'] + 1)})
    else:
        faults['Size: W is 0'] = lambda c: dict(W=0)
    return faults


def spoil(r, case, faults, share=0.15):
    """With some luck one fault that the words refuse, or two in one input."""
    planted.clear()
    if r.random() < share:
        for _ in range(r.choice([1, 1, 2])):
            reason = r.choice(sorted({name.split(':')[0] for name in faults}))
            name = r.choice([name for name in faults if name.startswith(reason)])
            case.update(faults[name](case))
            planted.append(name)
        for name in set(planted):
            tags['fault ' + name] += 1
        if len(set(name.split(':')[0] for name in planted)) == 2:
            tags['two reasons in one input'] += 1
    return case


# ================================================================ rule 1

def case_cell(r):
    case = asked(r)
    listed = r.random() < 0.3

    def make():
        if listed:
            return [[r.choice([1, 2, M]) for _ in range(r.randint(0, 2))]]
        return [r.choice([0, 0, 1, -1, -9999, HUGE, -HUGE])]
    case['layer'] = layer_for(r, case, make)
    return spoil(r, case, {**W_faults(), **key_faults('layer', 1),
                           'Size: a list of 1,001': lambda c: add_line(c, 'layer', [1] * 1001)})


MARKS = [-1, -9999, 0, 7, HUGE]


def case_read(r):
    marks = [r.choice(MARKS) for _ in range(r.randint(0, 3))]
    case = dict(column=[r.choice([None, M, *MARKS, 1, -2]) for _ in range(r.randint(0, 6))], marks=marks)
    return spoil(r, case, {'Argument: a mark is M': lambda c: dict(marks=c['marks'] + [M])})


def case_write(r):
    mark = r.choice([None, *MARKS])
    case = dict(column=[v for v in (r.choice([M, M, *MARKS, 1, -2]) for _ in range(r.randint(0, 6))) if v != mark],
                mark=mark)
    def clash(c):
        mark = -9999 if c['mark'] in (None, M) else c['mark']
        return dict(mark=mark, column=c['column'] + [mark])
    # The mark M stays when both are planted, so that the order of the reasons is tried.
    return spoil(r, case, {'Argument: the mark is M': lambda c: dict(mark=M, column=c['column'] + [M]),
                           'Clash: a known value is the mark': lambda c: clash(c) if not planted else {}})


def case_cropping(r):
    case = asked(r)
    L = r.choice([30 * HECTARE, 30 * HECTARE, 0, 1, 10, MOST_AREA])
    form = r.random()

    def pieces(n):
        """n areas with a sum at the limit, beside it, or anywhere."""
        if form < 0.1:
            return [r.choice([0, MOST_AREA]) for _ in range(n)]
        total, parts = L + r.choice([0, 0, 1, 1, 1, -1, L // 2, -L // 2]), []
        for _ in range(n - 1):
            parts.append(r.randint(0, max(0, total)))
            total -= parts[-1]
        return [min(MOST_AREA, max(0, v)) for v in parts + [total]]
    case.update(farmland=layer_for(r, case, lambda: pieces(2)),
                crops=layer_for(r, case, lambda: pieces(3) + pieces(1)), L=L, second=r.choice(['all', 'less']))
    area = 0, MOST_AREA
    return spoil(r, case, {**W_faults(), **key_faults('farmland', 2), **key_faults('crops', 4),
                           **value_faults('farmland', [area] * 2), **value_faults('crops', [area] * 4),
                           'Argument: L is -1': lambda c: dict(L=-1),
                           'Argument: L is above 10^14': lambda c: dict(L=MOST_AREA + 1),
                           'Argument: second': lambda c: dict(second='both')})


def any_area(r):
    return r.choice([0, 1, 2, 3, r.randint(0, 200), r.randint(0, 10**5) * 10**6, MOST_AREA])


def case_tree_cover(r):
    case = asked(r)
    case.update(gained=layer_for(r, case, lambda: [any_area(r)]),
                lost=layer_for(r, case, lambda: [any_area(r), any_area(r)]),
                part=r.choice([75, 75, 0, 100, 50, r.randint(0, 100)]))
    area = 0, MOST_AREA
    return spoil(r, case, {**W_faults(), **key_faults('gained', 1), **key_faults('lost', 2),
                           **value_faults('gained', [area]), **value_faults('lost', [area] * 2),
                           'Argument: part is -1': lambda c: dict(part=-1),
                           'Argument: part is 101': lambda c: dict(part=101)})


def case_name(r):
    table = r.choice(list(one.TABLES))
    source = one.TABLES[table if r.random() < 0.85 else r.choice(list(one.TABLES))]
    name = r.choice([*source] * 3 + ['no data'] * 5 + ['', ' ', 'basalt', 'data', 'clay heavy'])
    if r.random() < 0.8:
        name = ''.join(r.choice([v, v.upper()]) for v in name)
        name = ''.join(''.join(r.choice(' -_\t\n\r') for _ in range(r.choice([1, 1, 2, 3]))) if v == ' ' else v for v in name)
        name = r.choice(['', '', ' ', '-', '\t_']) + name + r.choice(['', '', ' ', '--', '\r\n'])
    if r.random() < 0.08:                 # signs that look like others
        able = [pair for pair in ((' ', '\u00a0'), (' ', '\u2013'), (' ', '\v'), *[('k', '\u212a')] * 9, ('a', '\u0430'), (' ', ''))
                if pair[0] in name]
        old, new = r.choice(able or [('', '')])
        tags['name: a sign that is like another'] += bool(able)
        tags['name: a Kelvin sign for k'] += old == 'k'
        name = name.replace(old, new)
    if r.random() < 0.05:
        name = None
    return spoil(r, dict(name=name, table=table), {'Argument: no such table': lambda c: dict(table='soil')}, 0.05)


def case_landform(r):
    planted.clear()
    return dict(number=r.choice([0, 1, 2, 3, 4, -1, M, -9999, HUGE]))


def case_land_cover(r):
    case = asked(r)
    n = r.choice([0, 1, 2, 3, 3, 4, 9])
    if r.random() < 0.02:
        n = 100
        tags['land cover: 100 years'] += 1
    A = r.choice([0, 0, 1, 3, 200, 20_000, 20_000, r.randint(1, 10**6), 100 * HECTARE, MOST_AREA])
    gappy = r.random() < 0.3

    def area():
        return shift(r, r.choice([0, A, A // 2, r.randint(0, A), 2 * A, MOST_AREA]), 0, MOST_AREA)
    # In some layers of years many are missing, in the others almost none.
    case.update(n=n, cover=layer_for(r, case, lambda: [A] + [M if gappy and r.random() < 0.6 else area() for _ in range(n)]),
                cropped=layer_for(r, case, lambda: [area()]), gaps=r.choice(['strict', 'skip']))
    limits = [(0, MOST_AREA)]
    return spoil(r, case, {**W_faults(), **key_faults('cover', 1 + n), **key_faults('cropped', 1),
                           **value_faults('cover', limits * (1 + n)),
                           **value_faults('cropped', limits),
                           'Argument: gaps': lambda c: dict(gaps='zero'),
                           'Size: 101 years': lambda c: dict(n=101, cover=[])})


def case_upstream(r):
    case = asked(r)

    def entries():
        size = r.choice([0, 0, 1, 2, 3, 6])
        found = [r.choice([case['w'], 1, 2, 3, 4, 5, case['W'], case['W'] + 1, 0, -5, HUGE]) for _ in range(size)]
        if found and r.random() < 0.12:
            found[r.randrange(size)] = M
        if r.random() < 0.02:
            tags['upstream: 1,000 entries'] += 1
            found = [r.randint(1, 900) for _ in range(1000)]
        return [found]
    case.update(upstream=layer_for(r, case, entries),
                fires=layer_for(r, case, lambda: [r.choice([0, 150, 10**9, M, M, r.randint(0, 5000)])]),
                quiet=r.choice([0, 1]))
    return spoil(r, case, {**W_faults(), **key_faults('upstream', 1), **key_faults('fires', 1),
                           **value_faults('fires', [(0, 10**9)]),
                           'Argument: quiet': lambda c: dict(quiet=2),
                           'Size: a list of 1,001': lambda c: add_line(c, 'upstream', [1] * 1001)})


def case_nutrient(r):
    case = asked(r)
    t = r.choice([280_000, 10_000, 120_000, 500, 0, 5, 10**9])

    def values():
        steps = r.choice([[0], [0, 1, 1], [1], [0, 0, 7, 10], [10_000], [3, 1, 50], [10**7]])
        v = [0]
        for _ in range(10):
            v.append(v[-1] + r.choice(steps))
        # One of the eleven is put at the limit, or beside it, or all are on one side.
        base = t - r.choice([v[0], v[10], *v, v[10] + 1, -1]) + r.choice([0, 0, 0, 1, -1])
        v = [min(10**9, max(0, x + base)) for x in v]
        if r.random() < 0.12:
            i = r.randrange(10)
            v[i], v[i + 1] = v[i + 1], v[i]
        return v
    soil = layer_for(r, case, values)
    if soil and r.random() < 0.7:         # with eleven fields a blank in most lines is too often
        soil = [line if M not in line[1:] else (line[0], *values()) for line in soil]
    case.update(soil=soil, cropped=layer_for(r, case, lambda: [any_area(r)]), t=t, edge=r.choice(['with', 'below']))
    return spoil(r, case, {**W_faults(), **key_faults('soil', 11), **key_faults('cropped', 1),
                           **value_faults('soil', [(0, 10**9)] * 11), **value_faults('cropped', [(0, MOST_AREA)]),
                           'Argument: t is -1': lambda c: dict(t=-1),
                           'Argument: t is above 10^9': lambda c: dict(t=10**9 + 1),
                           'Argument: edge': lambda c: dict(edge='at')})


def case_trees(r):
    case = asked(r)
    top = r.choice([0, 0, 1, 2, 10, 80, 10**6, 90 * HECTARE, MOST_AREA])
    gappy = r.random() < 0.3

    def area():
        return M if gappy and r.random() < 0.5 else r.choice([0, top, r.randint(0, top)])
    case.update(cover=layer_for(r, case, lambda: [area() for _ in range(3)]),
                change=layer_for(r, case, lambda: [any_area(r), r.randint(0, top)]), gaps=r.choice(['strict', 'skip']))
    limits = [(0, MOST_AREA)]
    return spoil(r, case, {**W_faults(), **key_faults('cover', 3), **key_faults('change', 2),
                           **value_faults('cover', limits * 3), **value_faults('change', limits * 2),
                           'Argument: gaps': lambda c: dict(gaps='zero')})


def case_streams(r):
    case = asked(r)

    def lengths():
        size = r.choice([0, 1, 2, 3, 7])
        found = [r.choice([0, 1, 250_000, 10**10, r.randint(0, 10**7)]) for _ in range(size)]
        if found and r.random() < 0.15:
            found[r.randrange(size)] = M
        if r.random() < 0.02:
            tags['streams: 1,000 of the largest'] += 1
            found = [10**10] * 1000
        return [found]
    case['lengths'] = layer_for(r, case, lengths)
    return spoil(r, case, {**W_faults(), **key_faults('lengths', 1),
                           'Size: a list of 1,001': lambda c: add_line(c, 'lengths', [1] * 1001),
                           'Range: a length of -1': lambda c: add_line(c, 'lengths', [5, -1]),
                           'Range: a length above 10^10': lambda c: add_line(c, 'lengths', [10**10 + 1])})


def case_ever_cropped(r):
    case = asked(r)
    e = r.choice([2000, 2100, 2025, 2025, 2025, r.randint(2000, 2100)])
    near = [y for y in range(e - 3, e + 4) if 2000 <= y <= 2100]
    years = r.sample(near, r.choice([0, 1, 1, 2, 3]))
    if r.random() < 0.02:
        years = r.sample(range(2000, 2101), 100)
        tags['ever cropped: 100 years'] += 1
    gappy = r.random() < 0.4
    case.update(years=years, areas=layer_for(r, case, lambda: [
        M if gappy and r.random() < 0.6 else any_area(r) for _ in years]
        + [r.choice([M, 0, 1, 750_000, 10**10])]), e=e, year=r.choice(['asked', 'latest']))
    limits = [(0, MOST_AREA)] * len(years) + [(0, 10**10)]

    def wrong_year(c, y):                 # and a planted repetition stays
        return dict(years=c['years'] * (len(set(c['years'])) < len(c['years'])) + [y], areas=None)
    return spoil(r, case, {**W_faults(), **key_faults('areas', len(limits)), **value_faults('areas', limits),
                           'Argument: e is 1999': lambda c: dict(e=1999), 'Argument: e is 2101': lambda c: dict(e=2101),
                           'Argument: year': lambda c: dict(year='last'),
                           'Size: a year twice': lambda c: dict(years=[2020, 2020], areas=[]),
                           'Size: 101 years': lambda c: dict(years=list(range(2000, 2100)) + [2000], areas=[]),
                           'Range: the year 1999': lambda c: wrong_year(c, 1999),
                           'Range: the year 2101': lambda c: wrong_year(c, 2101)})


def case_drought(r):
    case = asked(r)

    def labels():
        size = r.choice([0, 1, 4, 20, 60])
        return [[r.choice([0, 0, 1, 1, 2, 3, -1, 4, HUGE, M]) for _ in range(size)]]
    case['labels'] = layer_for(r, case, labels)
    return spoil(r, case, {**W_faults(), **key_faults('labels', 1),
                           'Size: a list of 61': lambda c: add_line(c, 'labels', [0] * 61)})


# ================================================================ rule 2

def case_villages(r):
    case = asked(r)
    pool = r.sample([1, 11, 12, 13, 14, 15, 200_000, HUGE], 4)

    def entries():
        if r.random() < 0.02:
            tags['villages: a list of 1,000'] += 1
            return [[r.randint(1, 700) for _ in range(1000)]]
        return [[r.choice([*pool, *pool, 0, -3, M]) for _ in range(r.choice([0, 1, 2, 3, 4, 6]))]]

    def few(top):
        return r.choice([0, 1, 2, top, r.randint(0, 20)])
    case.update(lists=layer_for(r, case, entries),
                distances=lines_of(r, pool, lambda: [few(10**8) for _ in range(4)], [77]),
                animals=lines_of(r, pool, lambda: [few(10**7), few(10**7)], [77]),
                people=lines_of(r, pool, lambda: [few(10_000)], [77]),
                of=r.choice(['all', 'any']), over=r.choice(['first', 'largest']), gaps=r.choice(['strict', 'skip']))
    return spoil(r, case, {**W_faults(), **key_faults('lists', 1), **key_faults('distances', 4),
                           **key_faults('animals', 2), **key_faults('people', 1),
                           **value_faults('distances', [(0, 10**8)] * 4), **value_faults('animals', [(0, 10**7)] * 2),
                           **value_faults('people', [(0, 10_000)]),
                           'Argument: of': lambda c: dict(of='some'), 'Argument: over': lambda c: dict(over='last'),
                           'Argument: gaps': lambda c: dict(gaps='zero'),
                           'Size: a list of 1,001': lambda c: add_line(c, 'lists', [1] * 1001)})


def case_features(r):
    W, S = r.choice([1, 2, 3, 6]), r.choice([0, 1, 2, 5])
    if r.random() < 0.01:
        S = 1000
        tags['features: 1,000 sectors'] += 1
    layer = [(r.choice([1, W, W + 1, r.randint(1, W)]), 1, r.choice([M, r.randint(1, S), S] if S else [M]))
             for _ in range(r.choice([0, 1, 2, 5, 9]))]
    form = r.random()
    if form < 0.1:
        layer = None
    elif form < 0.25:
        layer = [(key, 0, M) for key, _, _ in layer]
    elif form < 0.6:
        layer += [(w, 0, M) for w in range(1, W + 1)]
        r.shuffle(layer)
    return spoil(r, dict(W=W, S=S, layer=layer), {
        **W_faults(False), 'Range: key 0 in layer': lambda c: add_line(c, 'layer', 1, M, key=-1),
        'Range: key M in layer': lambda c: add_line(c, 'layer', 0, M, key=M),
        'Argument: S is -1': lambda c: dict(S=-1), 'Argument: S is 1,001': lambda c: dict(S=1001),
        'Range: full is 2': lambda c: add_line(c, 'layer', 2, M), 'Range: full is M': lambda c: add_line(c, 'layer', M, M),
        'Range: sector 0': lambda c: add_line(c, 'layer', 1, 0), 'Range: sector S + 1': lambda c: add_line(c, 'layer', 1, max(c['S'], 0) + 1)})


def case_relief(r):
    W = r.choice([1, 2, 2, 3, 4, 7])
    form = r.choice(['small', 'small', 'real', 'ends', 'zero'])

    def height():
        return {'small': r.randint(-3, 3), 'real': r.randint(0, 3 * 10**6), 'ends': r.choice([-10**6, 10**7, 0]), 'zero': 0}[form]

    def three():
        lo, hi, m = height(), height(), height()
        if lo > hi and r.random() < 0.8:
            lo, hi = hi, lo
        return [lo, hi, m]
    none = r.random() < 0.15
    case = dict(W=W, heights=lines_of(r, range(1, W + 1), three, [W + 1]),
                areas=lines_of(r, range(1, W + 1), lambda: [0 if none else r.choice([0, 1, 2, 3, 3 * HECTARE, 10**13])], [W + 1]),
                weigh=r.choice(['equal', 'area']), gaps=r.choice(['strict', 'skip']))
    if case['weigh'] == 'equal' and r.random() < 0.3:
        tags['relief: areas that are not looked at are out of range'] += 1
        case['areas'] = [(0, -1)]
    faults = {**W_faults(False), **key_faults('heights', 3), **value_faults('heights', [(-10**6, 10**7)] * 3),
              'Argument: weigh': lambda c: dict(weigh='mean'), 'Argument: gaps': lambda c: dict(gaps='zero')}
    if case['weigh'] == 'area':
        faults.update({**key_faults('areas', 1), **value_faults('areas', [(0, 10**13)])})
    return spoil(r, case, faults)


def case_panchayats(r):
    planted.clear()
    villages, gps = [101, 102, 103, 104, 105, 106, HUGE], [1, 9, 10, 11, HUGE]

    def number(numbers):
        return r.choice([M, 0, -4]) if r.random() < 0.12 else r.choice(numbers)
    source = [(number(villages), number(gps)) for _ in range(r.choice([0, 2, 5, 9, 14]))]
    return dict(ours=[number(villages) for _ in range(r.choice([0, 1, 2, 3, 5]))], source=source)


CHOICES = {'second': ('all', 'less'), 'gaps': ('strict', 'skip'), 'quiet': (0, 1), 'edge': ('with', 'below'),
           'year': ('asked', 'latest'), 'of': ('all', 'any'), 'over': ('first', 'largest'), 'weigh': ('equal', 'area')}

# name, maker, answer, the reasons of the words, the arguments whose values are counted
KINDS = [
    ('1.2 cell', case_cell, one.cell_of, 'Argument, Size, Range', ()),
    ('1.2 read', case_read, one.read, 'Argument', ()),
    ('1.2 write', case_write, one.write, 'Argument, Clash', ()),
    ('1.3 cropping', case_cropping, one.cropping_worse, 'Argument, Size, Range', ('second',)),
    ('1.4 tree cover', case_tree_cover, one.tree_cover, 'Argument, Size, Range', ()),
    ('1.5 name', case_name, one.code_of, 'Argument', ()),
    ('1.5 landform', case_landform, one.name_of_landform, '', ()),
    ('1.6 land cover', case_land_cover, one.land_cover, 'Argument, Size, Range', ('gaps',)),
    ('1.7 upstream', case_upstream, one.upstream_and_fires, 'Argument, Size, Range', ('quiet',)),
    ('1.8 nutrient', case_nutrient, one.low_in_nutrient, 'Argument, Size, Range', ('edge',)),
    ('1.9 trees', case_trees, one.trees, 'Argument, Size, Range', ('gaps',)),
    ('1.10 streams', case_streams, one.streams, 'Argument, Size, Range', ()),
    ('1.11 ever cropped', case_ever_cropped, one.ever_cropped, 'Argument, Size, Range', ('year',)),
    ('1.12 drought', case_drought, one.drought_weeks, 'Argument, Size, Range', ()),
    ('2.3 villages', case_villages, two.villages, 'Argument, Size, Range', ('of', 'over', 'gaps')),
    ('2.4 features', case_features, two.features, 'Argument, Size, Range', ()),
    ('2.5 relief', case_relief, two.relief, 'Argument, Size, Range', ('weigh', 'gaps')),
    ('2.6 panchayats', case_panchayats, two.panchayats, '', ())]

# Every figure of a section and the reasons that it can have, 0 for known.
ALL = '012345'
REASONS = {'1.2 cell': {'': '01234'}, '1.3 cropping': {'area': '01234', 'flag': '01234'},
           '1.4 tree cover': dict.fromkeys(('up', 'down', 'farm', 'part of down'), '01234'),
           '1.5 name': {'': '046'}, '1.5 landform': {'': '046'},
           '1.6 land cover': {'mean share': ALL, 'cropped share': ALL},
           '1.7 upstream': {'upstream': '01234', 'fires': '01234'},
           '1.8 nutrient': dict.fromkeys(('percent', 'low bound', 'high bound', 'area'), ALL),
           '1.9 trees': {'mean': '01234', 'loss': ALL, 'gain': ALL}, '1.10 streams': {'length': '01234'},
           '1.11 ever cropped': {'area': '01234'}, '1.12 drought': dict.fromkeys(one.DROUGHT, ALL),
           '2.3 villages': dict.fromkeys(('bank', 'cooperative', 'animals', 'groups'), ALL),
           '2.4 features': dict.fromkeys(('numbers', 'flags', 'sectors', 'without'), '01'),
           '2.5 relief': {'relief': ALL, 'mean': ALL, 'relative': ALL}}


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    r = random.Random(seed)
    for _ in range(count):
        for kind, make, answer, _, _ in KINDS:
            case = make(r)
            try:
                got = answer(**case)
            except one.Refused as e:
                got = {'refused': str(e)}
            yield kind, case, got


def results(kind, got):
    """The reasons of the figures, and other values that are worth a count."""
    found = []
    for name in REASONS.get(kind, {}):
        figures = got[name] if name else got
        for figure in figures if isinstance(figures, list) else [figures]:
            found.append(f'{kind}, {name}, reason {figure[1]}')
    if kind == '1.3 cropping' and got['flag'][1] == 0:
        found.append(f"flag {got['flag'][0]}")
    if kind == '1.5 name' and got[1] == 0:
        found.append(f'code {got[0]}')
    if kind == '1.5 landform':
        found.append(f'landform {got[0]}')
    if kind == '1.11 ever cropped':
        found.append('year ' + {0: '0', M: 'M'}.get(got['year'], 'taken'))
    if kind == '2.4 features':
        found += [f'flag of a feature {v}' for v, _ in got['flags']]
    if kind == '2.6 panchayats':
        found += [f'kind {line[0]}' for line in got['lines']] + ['villages of two GPs'] * got['two or more']
    return found


def expected():
    """The refusal that the planted faults of the last case ask for, or None."""
    return min((name.split(':')[0] for name in planted), key=ORDER.index, default=None)


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    answered, refused, values, given, wrong = Counter(), Counter(), Counter(), Counter(), 0
    counted = {kind: names for kind, _, _, _, names in KINDS}
    answers = {kind: answer for kind, _, answer, _, _ in KINDS}
    matters = Counter({f'{kind}, {name}': 0 for kind, names in counted.items() for name in names})
    for kind, case, got in cases(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': got}) + '\n')
        reason = got.get('refused') if isinstance(got, dict) else None
        if reason != expected():
            wrong += 1
            print(f'WRONG  {kind}: planted {planted}, got {reason}')
        if reason:
            refused[kind, reason] += 1
            continue
        answered[kind] += 1
        for name in counted[kind]:
            values[f'{kind}, {name} = {case[name]}'] += 1
            before = one.seen.copy()      # the branches of these runs are not counted
            for other in CHOICES[name]:
                try:
                    if answers[kind](**{**case, name: other}) != got:
                        matters[f'{kind}, {name}'] += 1
                        break
                except one.Refused:       # areas that `weigh` = `area` looks at
                    pass
            one.seen.clear()
            one.seen.update(before)
        given.update(results(kind, got))
    if out:
        out.close()
    never = 0

    def show(title, names, table):
        nonlocal never
        print(title)
        for name in names:
            never += not table[name]
            print(f"{table[name]:9}  {name if isinstance(name, str) else ', refused: '.join(name)}"
                  + ('' if table[name] else '   NOT REACHED'))
    here = Path(__file__).resolve().parent
    text = (here / 'rule_1.py').read_text() + (here / 'rule_2.py').read_text()
    show('Branches, limits and ties', dict.fromkeys(re.findall(r"note\('([^']+)'", text)), one.seen)
    show('Large inputs, planted faults and others', sorted(tags), tags)
    show('Answered', [kind for kind, *_ in KINDS], answered)
    show('Refused', [(kind, why) for kind, _, _, reasons, _ in KINDS for why in reasons.split(', ') if why], refused)
    show('Arguments', [f'{kind}, {name} = {v}' for kind, names in counted.items() for name in names for v in CHOICES[name]], values)
    show('Another value of the argument gives another answer', list(matters), matters)
    possible = [f'{kind}, {name}, reason {v}' for kind, names in REASONS.items() for name, all_ in names.items() for v in all_]
    show('Reasons of the figures, 0 for known', possible, given)
    show('Answers', sorted(set(given) - set(possible)), given)
    print(f'{never} names of these lists are not reached, and {wrong} cases are not refused as planned')
    sys.exit(bool(wrong))


if __name__ == '__main__':
    main()
