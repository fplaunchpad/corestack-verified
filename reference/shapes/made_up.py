"""Made-up inputs for rule_1.py and rule_2.py, with counts of what they reach.

    made_up.py SEED [COUNT] [FILE]

COUNT is the number of cases of each kind. FILE gets one line of JSON for each case: the kind,
the arguments by name, and the answer or {"refused": reason}, with "place" where the reason has a
number. A fraction is a text, "a/b", and a missing value null. The same seed gives the same cases.

Every fourth case is refused on purpose: the reasons of the section, one by one and in every pair,
take turns. A case of a pair is made again until both reasons hold. An argument `most_...` is a
limit of size that is lower than that of the words, and is given only where it is lowered.
"""
import copy
import json
import random
import re
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import rule_1 as one
import rule_2 as two

ABSENT = one.ABSENT
tags = Counter()          # what the makers themselves count
named = set()             # every name that `tag` can count, also those that are not reached


def tag(name, reached=True):
    named.add(name)
    tags[name] += bool(reached)


# ================================================================ shapes on a coarse grid

N = 6                     # corners are whole numbers from 0 to N before they are placed


def box(w, s, e, n):
    return [[w, s], [e, s], [e, n], [w, n]]


def some_box(r):
    w, s = r.randint(0, N - 1), r.randint(0, N - 1)
    return box(w, s, r.randint(w + 1, N), r.randint(s + 1, N))


def number_of_crossings(ring):
    """How many pairs of edges of a ring cross within both."""
    return sum(one.cross_inside(e, f) for e, f in combinations(one.edges_of(ring), 2))


RINGS = 'box', 'box', 'box', 'corners', 'corners', 'corners', 'eight', 'track', 'double loop', 'twice', 'there and back', 'closed', 'in line', 'two', 'one', 'none'


def some_ring(r):
    form = r.choice(RINGS)
    if form in ('box', 'twice', 'there and back', 'closed'):
        ring = some_box(r)
        if form == 'twice':
            ring = ring * 2
        elif form == 'there and back':
            ring = ring + ring[:1] + ring[:0:-1]
        elif form == 'closed':
            ring = ring + ring[:1]
    elif form == 'eight':
        x, y = r.randint(0, N - 2), r.randint(0, N - 2)
        ring = r.choice([[[x, y], [x + 2, y + 2], [x + 2, y], [x, y + 2]], [[x, y], [x + 2, y + 2], [x, y + 2], [x + 2, y]], [[0, 0], [0, 4], [3, 1], [3, 3]]])
    elif form == 'track':
        ring = [[0, 0], [4, 0], [4, 4], [1, 4], [1, 1], [3, 1], [3, 3], [0, 3]]
    elif form == 'double loop':           # twice round a small box one way, then once round a larger one the other way
        ring = box(2, 2, 3, 3) * 2 + [[2, 2], [2, 0], [0, 0], [0, 2]]
    elif form == 'corners':
        ring = [[r.randint(0, N), r.randint(0, N)] for _ in range(r.choice([3, 4, 5, 6, 8]))]
    elif form == 'in line':
        x, y = r.randint(0, 2), r.randint(0, 2)
        ring = [[x, y], [x + 2, y + 2], [x + 4, y + 4]]
    else:
        ring = [[r.randint(0, N), r.randint(0, N)] for _ in range(('none', 'one', 'two').index(form))]
    if r.random() < 0.4:
        ring = ring[::-1]
    tag(f'ring: {form}')
    crossings = number_of_crossings(ring)
    tag('ring: crosses itself once', crossings == 1)
    tag('ring: crosses itself several times', crossings > 1)
    return copy.deepcopy(ring)


FORMS = ('one ring',) * 5 + ('hole inside', 'hole over the side', 'hole beside', 'hole with a common side', 'two holes', 'the same ring twice in a part', 'the same ring in two parts',
                             'parts with a common side', 'parts across each other', 'a part in the hole', 'no part', 'a part without rings', 'rings at random', 'rings at random', 'rings at random')


def some_outline(r):
    form = r.choice(FORMS)
    big = box(0, 0, 4, 4)
    ring = some_ring(r)
    outline = {
        'one ring': [[ring]], 'hole inside': [[big, box(1, 1, 3, 2)]], 'hole over the side': [[big, box(3, 1, 6, 2)]], 'hole beside': [[big, box(5, 0, 6, 3)]],
        'hole with a common side': [[big, box(0, 1, 2, 3)]], 'two holes': [[big, r.choice([box(1, 1, 2, 2), []]), box(r.randint(2, 3), 1, 5, 3)]], 'the same ring twice in a part': [[ring, ring]], 'the same ring in two parts': [[ring], [ring]],
        'parts with a common side': [[box(0, 0, 2, 2)], [box(2, 0, 4, r.randint(1, 3))]], 'parts across each other': [[some_box(r)], [box(1, 1, 3, 3)]],
        'a part in the hole': [[big, box(1, 1, 3, 3)], [r.choice([box(1, 1, 3, 3), box(1, 1, 2, 2), box(2, 2, 3, 3)])]], 'no part': [], 'a part without rings': [[], [ring]],
        'rings at random': [[some_ring(r) for _ in range(r.choice([1, 1, 2, 3]))] for _ in range(r.choice([1, 2, 2]))]}[form]
    if r.random() < 0.3:
        outline = [[[[y, x] for x, y in ring] for ring in part] for part in outline]
    tag(f'outline: {form}')
    return copy.deepcopy(outline)


STEPS = 1, 10**10, 10**12, 10**12, 10**15, 123_456_789_012


def some_place(r, *steps):
    """The west and south end of the coarse grid, and its step, in units."""
    u = r.choice(steps or STEPS)
    return r.choice([(0, 0, u), (0, 0, u), (77 * 10**15 + 123_456_789, 13 * 10**15 + 987_654_321, u), (-3 * u, -3 * u, u)])


def placed(outline, place):
    x0, y0, u = place
    return [[[[int(x0 + x * u), int(y0 + y * u)] for x, y in ring] for ring in part] for part in outline]


def some_scale(r):
    return r.choice([1, 2, 50, 10**8, 10**8, 10**8, 110_000_000, r.randint(1, 120_000_000)])


def maybe(r, share, value):
    return None if r.random() < share else value


# ================================================================ faults and limits

class Range:
    """A number of the input with its least and largest value. set(r, case, value) puts a value
    in place, and raises IndexError where the case has no room for it."""

    def __init__(self, reason, label, low, high, put):
        self.reason, self.label, self.low, self.high, self.put = reason, label, low, high, put
        self.values = {'one below the least': low - 1, 'the least': low, 'the largest': high, 'one above the largest': high + 1}

    def set(self, r, case, *names):
        name = r.choice(names)
        self.put(r, case, self.values[name])
        return f'{self.label}, {name}'


class Fault:
    """Another way to a reason to refuse."""

    def __init__(self, reason, label, put):
        self.reason, self.label, self.put = reason, label, put


class Size:
    """A limit of size, with its count of a case."""

    def __init__(self, reason, name, count):
        self.reason, self.name, self.count = reason, name, count


def argument(name):
    def put(r, case, value):
        case[name] = value
    return put


def field(name, place):
    def put(r, case, value):
        r.choice(case[name])[place] = value
    return put


def member(name):
    def put(r, case, value):
        case[name][r.randrange(len(case[name]))] = value
    return put


def moved_to(outlines, axis):
    """Moves one of the outlines, so that its outermost corner gets the value."""
    def put(r, case, value):
        outline = r.choice([o for o in outlines(case) if one.corners_of(o)])
        reach = [c[axis] for c in one.corners_of(outline)]
        step = value - (max(reach) if value > 0 else min(reach))
        for corner in one.corners_of(outline):
            corner[axis] += step
    return put


def position_ranges(reason, what, put_x, put_y):
    return [Range(reason, f'{what} x', -one.MOST_X, one.MOST_X, put_x), Range(reason, f'{what} y', -one.MOST_Y, one.MOST_Y, put_y)]


def corner_ranges(outlines):
    return position_ranges('Corner', 'corner', moved_to(outlines, 0), moved_to(outlines, 1))


def scale_ranges():
    return [Range('Scale', k, 1, one.MOST_SCALE, argument(k)) for k in ('kx', 'ky')]


def total_things(outlines):
    return lambda case: sum(map(one.things, outlines(case)))


# ================================================================ rule 1

def make_repaired(r):
    place = some_place(r)
    x0, y0, u = place
    outline = some_outline(r)
    points = []
    for _ in range(r.choice([0, 2, 5, 8])):
        x, y = r.randint(0, 2 * N), r.randint(0, 2 * N)
        corners = one.corners_of(outline)
        if corners and r.random() < 0.3:
            x, y = (2 * v for v in r.choice(corners))
        dx, dy = r.choice([(0, 0), (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)])
        points.append([x0 + x * u // 2 + dx, y0 + y * u // 2 + dy])
    outline = placed(outline, place)
    for p in points:
        on = [e for e in one.all_edges(outline) if one.is_on(p, e)]
        tag('1.2: a point on a corner', p in one.corners_of(outline))
        tag('1.2: a point on a side', on and p not in one.corners_of(outline))
        tag('1.2: a point on a side that is in', on and one.is_in(p, outline))
        tag('1.2: a point on a side that is out', on and not one.is_in(p, outline))
    return dict(outline=outline, kx=some_scale(r), ky=some_scale(r), points=points, fill=r.choice(one.FILLS))


REPAIRED = scale_ranges() + corner_ranges(lambda c: [c['outline']]) + position_ranges('Point', 'point', field('points', 0), field('points', 1)) + [
    Size('Long', 'most_things', lambda c: one.things(c['outline']) + len(c['points']))]


def make_remaining(r):
    least = r.choice([0, 1, 40_000_000_000, 10**17 - 1, r.randint(2, 10**12)])
    values = [0, least, least, least + 1, max(0, least - 1), r.randint(0, 10**17)]
    gaps, blank = r.choice([0, 0.2]), r.choice([0, 0.3, 0.8, 1])
    shapes = [[maybe(r, gaps, r.choice(values)), maybe(r, blank, r.choice(values))] for _ in range(r.choice([0, 1, 2, 3, 5]))]
    return dict(shapes=shapes, source=r.choice(['column', 'each', 'drawn']), least=least)


REMAINING = [Range('Least', 'least', 0, 10**17, argument('least')), Range('Area', 'drawn', 0, 10**17, field('shapes', 0)), Range('Area', 'stored', 0, 10**17, field('shapes', 1)),
             Size('Long', 'most_shapes', lambda c: len(c['shapes']))]


def make_largest(r):
    place = x0, y0, u = some_place(r, 2, 10**10, 10**10, 10**10, 10**12, 2 * 10**14)
    metres = u == 10**10 and r.random() < 0.8          # one step is 1,000 mm
    kx, ky = (10**8, 10**8) if metres else (some_scale(r), some_scale(r))
    grow = 1_000 * r.choice([1, 1, 2, 3, 5]) + r.choice([-1, 0, 0, 0, 1]) if r.random() < 0.85 else r.choice([0, 1, 10**6])
    small = r.choice([9_000_000, 9_000_000, 0, 1, 10**17])
    close = metres and r.random() < 0.6   # centres on the coarse grid, so some at exactly the margin
    if close:
        grow, small = r.choice([1_000, 1_000, 1_000, 2_000, 999, 1_001]), 9_000_000
    maps = []
    for _ in range(2):
        dx, dy = (2 * u if close else r.choice([u, 2 * u, 2 * u, 3 * u, u + 1]) for _ in 'xy')
        gaps, columns = r.choice([0, 0.3, 1]), r.choice([0, 1, 2, 3, 4])
        rows = [[maybe(r, gaps, r.choice([0, -1, r.randint(1, 9), 10**15, -10**15])) for _ in range(columns)] for _ in range(r.choice([0, 1, 2, 3, 4]))]
        maps.append([x0 + u * r.randint(-2, 3), y0 + u * r.randint(2, 7), dx, dy, rows])
    outline = [[[[r.randint(0, N), r.randint(0, N)]]]] if r.random() < 0.1 else some_outline(r)
    return dict(outline=placed(outline, place), kx=kx, ky=ky, area=max(0, min(10**17, small + r.choice([-1, -1, -1, -1, -1, 0, 1]))), grow=grow, small=small, take=r.choice(['centre', 'centre', 'touched']), maps=maps)


def uneven_rows(r, case):
    r.choice([m for m in case['maps'] if m[4]])[4].append([1] * 5)


def put_value(r, case, value):
    row = r.choice([row for m in case['maps'] for row in m[4] if row])
    row[r.randrange(len(row))] = value


LARGEST = scale_ranges() + [Range('Area', 'area', 0, 10**17, argument('area'))] + corner_ranges(lambda c: [c['outline']]) + [
    Range('Margin', 'grow', 0, 10**6, argument('grow')), Range('Margin', 'small', 0, 10**17, argument('small'))] + position_ranges(
    'Grid', 'west and north side', field('maps', 0), field('maps', 1)) + [
    Range('Grid', 'dx', 1, 10**15, field('maps', 2)), Range('Grid', 'dy', 1, 10**15, field('maps', 3)), Fault('Map', 'two lengths', uneven_rows),
    Range('Value', 'value', -10**15, 10**15, put_value), Size('Long', 'most_things', lambda c: one.things(c['outline'])),
    Size('Long', 'most_pixels', lambda c: sum(len(row) for m in c['maps'] for row in m[4]))]

NAMES = 'Asha', 'Asha', 'Tara', 'tara', 'As', '', 'Do"b', 'a\\b', 'x, y', '\t\n\r\f\b', '\x00\x0b\x1f\x7f', '\u0915\u0947\u0930\u0947', '\uFFFD', '\U0001F600'


def make_identifiers(r):
    place = some_place(r, 1, 10**12, 123_456_789_012)
    some = lambda most: [placed(some_outline(r), place) for _ in range(r.randint(0, most))]  # noqa: E731
    bodies, sheds, others = some(3), some(4), some(5)
    if r.random() < 0.3:                  # one lies in the other, or in its hole
        small, large = placed([[some_box(r)]], place), placed(r.choice([[[box(-1, -1, N + 1, N + 1)]], [[box(-1, -1, N + 1, N + 1), some_box(r)]]]), place)
        for those in (bodies, sheds, others):
            those.insert(r.randint(0, len(those)), copy.deepcopy(large if (those is bodies) == (r.random() < 0.3) else small))
        tag('1.5: one outline within another')
    villages = [[maybe(r, 0.2, r.choice(NAMES)), outline] for outline in others]
    return dict(bodies=bodies, watersheds=[[r.choice(['12_100', '12_101', '7', '', '12_100_1']), outline] for outline in sheds],
                villages=ABSENT if r.random() < 0.1 else villages, meet=r.choice(['touch', 'area']))


def named_outlines(c):
    return c['watersheds'] + ([] if c['villages'] == ABSENT else c['villages'])


IDENTIFIERS = corner_ranges(lambda c: c['bodies'] + [o for _, o in named_outlines(c)]) + [
    Fault('Number', 'a watershed without a text', lambda r, c: field('watersheds', 0)(r, c, None)), Size('Long', 'most_things', total_things(lambda c: c['bodies'] + [o for _, o in named_outlines(c)])),
    Size('Long', 'most_characters', lambda c: max((len(text) for text, _ in named_outlines(c) if text is not None), default=0))]


def make_census(r):
    place = x0, y0, u = some_place(r, 10**10, 10**10, 10**10, 10**12)
    sizes = r.choice([[5, 5, 15], [0, 10, 20], [100, 200, 300, 10**13], [7]])
    few = r.random() < 0.3                # one body and many points
    if few:
        sizes = [5, 15, 20]
    names = ['name', 'depth', 'owner', 'uid', '']
    body_columns, census_columns = (r.sample(names, r.choice([0, 1, 2, 3, 5])) for _ in 'bc')
    text = lambda: maybe(r, 0.4, r.choice(['1', '2', 'Kere', '']))  # noqa: E731
    scale = (lambda: 10**8) if r.random() < 0.8 else (lambda: some_scale(r))
    alike = r.random() < 0.3              # bodies that share a place, so that several are near
    first = some_outline(r)
    bodies = [[placed(first if alike else some_outline(r), place), r.choice(sizes), [text() for _ in body_columns]] for _ in range(1 if few else r.randint(0, 4))]
    points = [[x0 + u * r.randint(-3, N + 3) + r.choice([0, 0, 0, 1, -1]), y0 + u * r.randint(-3, N + 3), scale(), scale(), maybe(r, 0.3, r.choice(sizes)),
               [text() for _ in census_columns]] for _ in range(5 if few else r.choice([0, 1, 2, 3, 5]))]
    reach = 90_000 if few else r.choice([0, 1_000, 2_000, 5_000, 1_999, 90_000, 90_000])
    case = dict(body_columns=body_columns, bodies=bodies, census_columns=census_columns, points=points, reach=reach, noarea=r.choice(['zero', 'only']), keep=r.choice(['closest', 'closest', 'first']))
    for p in points:
        for b in bodies:
            far = lambda mm: not one.is_near(b[0], *p[:4], mm)  # noqa: E731, B023
            tag('1.6: a point at exactly `reach`', reach and not far(reach) and far(reach - Fraction(1, 1000)))
            tag('1.6: a point one unit beyond `reach`', p[0] % 10 in (1, 9) and far(reach) and not far(reach + 1))
    return case


def same_name_twice(names):
    def put(r, case):
        rows = case['bodies' if names == 'body_columns' else 'points']
        for record in rows:
            record[-1] += ['1'] * (len(case[names]) and 1)
        case[names].append(r.choice(case[names]))
    return put


def another_length(name):
    return lambda r, case: r.choice(case[name])[-1].append('1')


CENSUS = [Range('Reach', 'reach', 0, 10**7, argument('reach')), Range('Scale', 'kx', 1, one.MOST_SCALE, field('points', 2)), Range('Scale', 'ky', 1, one.MOST_SCALE, field('points', 3))] + corner_ranges(
    lambda c: [b[0] for b in c['bodies']]) + position_ranges('Point', 'point', field('points', 0), field('points', 1)) + [
    Range('Area', 'size of a body', 0, 10**13, field('bodies', 1)), Range('Area', 'size of a point', 0, 10**13, field('points', 4)),
    Fault('Names', 'a name twice in the bodies', same_name_twice('body_columns')), Fault('Names', 'a name twice in the census', same_name_twice('census_columns')),
    Fault('Fields', 'a row of the bodies', another_length('bodies')), Fault('Fields', 'a row of the census', another_length('points')),
    Size('Long', 'most_points', lambda c: len(c['points'])), Size('Long', 'most_things', total_things(lambda c: [b[0] for b in c['bodies']])),
    Size('Long', 'most_columns', lambda c: max(len(c['body_columns']), len(c['census_columns'])))]


def make_merged(r):
    place = some_place(r, 1, 10**12, 123_456_789_012)
    if r.random() < 0.6:                  # squares in a row, which make chains
        some = lambda: [[[box(x, y, x + 2, y + 2)]] for x, y in [(r.randint(0, 9), r.choice([0, 0, 1])) for _ in range(r.randint(0, 5))]]  # noqa: E731
    else:
        some = lambda: [some_outline(r) for _ in range(r.randint(0, 3))]  # noqa: E731
    return dict(bodies=[placed(o, place) for o in some()], ponds=[placed(o, place) for o in some()], meet=r.choice(['touch', 'area']), join=r.choice(['groups', 'each']))


MERGED = corner_ranges(lambda c: c['bodies'] + c['ponds']) + [Size('Long', 'most_things', total_things(lambda c: c['bodies'] + c['ponds']))]


# ================================================================ rule 2

def make_cells(r):
    place = _, _, u = some_place(r, 1, 1, 10, 10**12, 123_456_789_012, 10**14)
    side = max(1, r.choice([u, u, 2 * u, 2 * u, 3 * u, 4 * u, 10 * u, 2 * u - 1, 2 * u + 1]))
    outline = placed(some_outline(r), place)
    halves = r.random()                   # denominators of the shares that divide 2 * 10^6 and not 10^6
    if halves < 0.05:
        outline, side = placed(some_outline(r), (5, 5, r.choice([1, 2]))), 16
        return dict(outline=outline, side=side, least=r.choice([1, 8]), by=r.choice(['whole', 'parts']), holes=r.choice(['keep', 'fill']))
    elif halves < 0.1:
        return dict(outline=[[box(0, 0, 16, 8)]], side=5, least=r.choice([300, 750, 1_000]), by=r.choice(['whole', 'parts']), holes=r.choice(['keep', 'fill']))
    return dict(outline=outline, side=side, least=r.choice([1, 1_000, 300, 500, 500, 250, 750, 501, 499]), by=r.choice(['whole', 'parts']), holes=r.choice(['keep', 'fill']))


def cells_of(case):
    shapes = [part[:1] for part in case['outline']] if case['holes'] == 'fill' else case['outline']
    total = 0
    for shape in ([shapes] if case['by'] == 'whole' else [[part] for part in shapes]):
        corners = one.corners_of(shape)
        if corners and case['side'] > 0:
            total += ((max(x for x, _ in corners) - min(x for x, _ in corners)) // case['side'] + 1) * ((max(y for _, y in corners) - min(y for _, y in corners)) // case['side'] + 1)
    return total


def far_hole(r, case):
    r.choice([part for part in case['outline'] if part]).append([[0, r.choice([-1, 1]) * (one.MOST_Y + 1)]])


CELLS = [Fault('Corner', 'a corner of a hole', far_hole), Range('Side', 'side', 1, 10**15, argument('side')), Range('Least', 'least', 1, 1_000, argument('least'))] + corner_ranges(lambda c: [c['outline']]) + [
    Size('Long', 'most_things', lambda c: one.things(c['outline'])), Size('Large', 'most_cells', cells_of)]

CLASSES = list(range(1, 14))


def some_classes(r, count, gaps=0.2, among=None):
    among = among or r.choice([CLASSES, [6, 8], [6, 8, 9], [8, 9, 10, 11, 12]])
    return [maybe(r, gaps, r.choice(among)) for _ in range(count)]


def make_share(r):
    cells = [some_classes(r, r.choice([0, 1, 2, 5, 8, 128]), r.choice([0, 0.3, 1])) for _ in range(r.randint(0, 4))]
    over = r.choice([0, 400, 500, 1_000, 250, 200, 600, 399, 401])
    return dict(cells=cells, crops=r.choice([[8, 9, 10, 11], [9, 10, 11, 12], [], [8, 8], [1, 13], CLASSES[:]]), over=over)


def put_in_a_list(name):
    def put(r, case, value):
        some = r.choice([those for those in case[name] if those])
        some[r.randrange(len(some))] = value
    return put


SHARE = [Range('Over', 'over', 0, 1_000, argument('over')), Range('Crops', 'crop', 1, 13, member('crops')), Range('Code', 'class', 1, 13, put_in_a_list('cells')),
         Size('Long', 'most_cells', lambda c: len(c['cells'])), Size('Long', 'most_pixels', lambda c: sum(map(len, c['cells'])))]


def make_joined(r):
    def table(twice):
        columns = r.sample(['area', 'name', 'ci', ''], r.choice([0, 1, 2, 2, 3]))
        keys = r.sample(['A', 'B', 'C', 'a', ''], r.choice([0, 1, 2, 4, 5])) + [None] * r.choice([0, 0, 1, 2])
        if twice and keys:
            keys += r.choices(keys, k=2)
        r.shuffle(keys)
        return [columns, [[key, [maybe(r, 0.25, r.choice(['1', '2', '3', '1.0', ''])) for _ in columns]] for key in keys]]
    twice = r.choice(['refuse', 'all'])
    further = [ABSENT if r.random() < 0.15 else table(twice == 'all' and r.random() < 0.6) for _ in range(r.choice([0, 1, 2, 3, 4]))]
    return dict(first=table(r.random() < 0.3), further=further, join=r.choice(['inner', 'left', 'left']), twice=twice, clash=r.choice(['last', 'first']))


def some_table(r, case, enough=lambda table: True, with_first=True):
    return r.choice([t for t in [case['first']] * with_first + case['further'] if t != ABSENT and enough(t)])


def name_twice(r, case):
    columns, lines = some_table(r, case, lambda t: t[0])
    columns.append(columns[0])
    for _, values in lines:
        values.append('1')


def key_twice(r, case):
    case['twice'] = 'refuse'
    _, lines = some_table(r, case, lambda t: any(key is not None for key, _ in t[1]), False)
    lines.append(copy.deepcopy(r.choice([line for line in lines if line[0] is not None])))


def key_twice_in_two(r, case):
    key_twice(r, case)
    case['further'].append(copy.deepcopy(some_table(r, case, lambda t: len(t[1]) > 1, False)))


def lines_of(case):
    """The most lines after any further table."""
    keys, most = [key for key, _ in case['first'][1]], -1
    for table in case['further']:
        if table != ABSENT:
            keys = [key for key in keys for _ in range(sum(key is not None and key == other for other, _ in table[1]) or (case['join'] == 'left'))]
            most = max(most, len(keys))
    if most < 0:
        raise IndexError('no further table')
    return most


JOINED = [Fault('Names', 'a name twice', name_twice), Fault('Fields', 'a value too many', lambda r, c: r.choice(some_table(r, c, lambda t: t[1])[1])[1].append('1')),
          Fault('Fields', 'a value too few', lambda r, c: r.choice([values for t in [c['first']] + c['further'] if t != ABSENT for _, values in t[1] if values]).pop()),
          Fault('Twice', 'a key twice', key_twice), Fault('Twice', 'a key twice in two tables or more', key_twice_in_two), Size('Long', 'most_tables', lambda c: len(c['further'])),
          Size('Long', 'most_columns', lambda c: max(len(t[0]) for t in [c['first']] + c['further'] if t != ABSENT)),
          Size('Long', 'most_lines', lambda c: max(len(t[1]) for t in [c['first']] + c['further'] if t != ABSENT)), Size('Large', 'most_joined', lines_of)]


def make_pixel(r):
    form = r.choice(['plain', 'half', 'half', 'turned', 'any'])
    a, b, d, e = r.randint(-10**11, 10**11), 0, 0, r.randint(-10**11, 10**11)
    if form == 'half':
        a, e = 10**7, 5 * 10**6 * r.choice([-3, -1, 1, 5]) + r.choice([-1, 0, 0, 1])
    elif form == 'turned':
        a, b, d, e = 0, a, e, 0
    elif form == 'any':
        a, b, d, e = (r.choice([r.randint(-10**10, 10**10), r.randint(-10**15, 10**15)]) for _ in 'abde')
    return dict(a=a or 1, b=b, d=d, e=e or 1) if form != 'turned' else dict(a=a, b=b or 1, d=d or 1, e=e)


def make_flat(r, case):
    p, q, m, n = (r.randint(-1_000, 1_000) for _ in 'pqmn')
    case.update(r.choice([dict(a=p * m, b=p * n, d=q * m, e=q * n), dict(a=p, b=q, d=0, e=0), dict(a=0, b=0, d=p, e=q), dict(a=0, d=0, b=p, e=q), dict(a=0, b=0, d=0, e=0)]))


PIXEL = [Range('Grid', name, -10**15, 10**15, argument(name)) for name in 'abde'] + [Fault('Flat', 'no area', make_flat)]


def make_frequent(r):
    Y = r.choice([1, 2, 3, 3, 3, 4, 5, 6, 7, 8, 13])
    pixels = [some_classes(r, Y, r.choice([0, 0.2, 0.5, 1])) for _ in range(r.choice([0, 1, 3, 6]))]
    if Y in (5, 7, 8):                    # two or three leaders, and one year that votes for none
        pair = r.sample([6, 8, 9, 13], (Y - 1) // 2)
        others = pair * 2 + [r.choice([7, None])] * (Y % 2) + [None, None] * (Y == 8)
        pixels.append(r.sample(others, len(others)))
    return dict(Y=Y, pixels=pixels, gaps=r.choice(['skip', 'vote']), tie=r.choice(['low', 'middle', 'late', 'none']))


def put_years(r, case, value):
    case.update(Y=value, pixels=[(years * 101)[:value] for years in case['pixels']])


FREQUENT = [Range('Years', 'Y', 1, 100, put_years), Range('Code', 'class', 1, 13, put_in_a_list('pixels'))]


def make_soil(r):
    n = r.choice([0, 1, 3, 8, 8])
    return dict(values=[maybe(r, 0.3, r.choice([0, 280, -5, 10**12, -10**12])) for _ in range(n)], classes=some_classes(r, n), land=r.choice([[8, 9, 10, 11], [6, 12, 13], [], [6, 6]]))


SOIL = [Range('Land', 'land', 1, 13, member('land')), Range('Code', 'class', 1, 13, member('classes')), Range('Value', 'value', -10**12, 10**12, member('values')),
        Fault('Map', 'more classes than values', lambda r, c: c['classes'].append(6)), Fault('Map', 'more values than classes', lambda r, c: c['values'].append(6)),
        Size('Long', 'most_pixels', lambda c: len(c['values']))]


def make_green(r):
    days = r.choice([[1, 2, 3, 4], [10, 20, 20, 30, 40], list(range(17_000, 17_365, 16))])
    dates = [[r.choice(days), maybe(r, 0.2, r.choice([-1, 0, 1, r.randint(-10_000, 10_000), 10_000, -10_000])), maybe(r, 0.2, r.choice([100, 80, 50, 20, 20, 0]))] for _ in range(r.choice([0, 1, 2, 4, 9]))]
    first = r.choice(days)
    return dict(dates=dates, drop=r.choice([[], [20], [20], [20, 50], [0, 100]]), first=first, last=r.choice([d for d in days if d >= first]), end=r.choice(['with', 'without']))


def put_first(r, case, value):
    case.update(first=value, last=max(case['last'], value))


def put_last(r, case, value):
    case.update(last=value, first=min(case['first'], value))


def first_after_last(r, case):
    case['first'] = case['last'] + 1


GREEN = [Range('Window', 'first', -10**6, 10**6, put_first), Range('Window', 'last', -10**6, 10**6, put_last), Fault('Window', '`first` a day after `last`', first_after_last),
         Range('Day', 'day', -10**6, 10**6, field('dates', 0)), Range('Value', 'value', -10_000, 10_000, field('dates', 1)), Range('Weight', 'weight', 0, 100, field('dates', 2)),
         Range('Weight', 'weight in `drop`', 0, 100, member('drop')), Size('Long', 'most_dates', lambda c: len(c['dates'])), Size('Long', 'most_drops', lambda c: len(c['drop']))]


def make_fire(r):
    gaps = r.choice([0, 0, 0.3, 1])
    pixels = [[r.choice([1, 100_000, 500_000, 600_000, 10**6, 10**6, 1_000 * r.randint(1, 1_000)]), maybe(r, gaps, r.choice([0, 800, 21, r.randint(0, 600_000_000)])),
               maybe(r, gaps, r.choice([0, 7, 800, r.randint(0, 10**7)])), maybe(r, gaps, r.choice([0, 0, 1, 2, 21, 21_960]))] for _ in range(r.choice([0, 1, 2, 3, 6]))]
    s = sum(part * days for part, _, _, days in pixels if days is not None)
    return dict(Y=r.choice([1, 2, 4, 16, 21, 60, r.randint(1, 60)]), pixels=pixels, least=r.choice([0, 1_000, 1_000, min(10**6, s // 1_000), min(10**6, s // 1_000), min(10**6, s // 1_000 + 1), 10**6]))


FIRE = [Range('Years', 'Y', 1, 60, argument('Y')), Range('Least', 'least', 0, 10**6, argument('least')), Range('Part', 'part', 1, 10**6, field('pixels', 0)), Range('Value', 'power', 0, 600_000_000, field('pixels', 1)),
        Range('Value', 'peak', 0, 10**7, field('pixels', 2)), Range('Value', 'days', 0, 21_960, field('pixels', 3)), Size('Long', 'most_pixels', lambda c: len(c['pixels']))]


def make_text(r):
    whole = r.random() < 0.6
    blank = lambda: r.choice(['', '', '', ' ', '  '])  # noqa: E731

    def number():
        n = r.choice([-1, 1, 1]) * r.randint(0, 12)
        return (n, str(n)) if whole else (lambda text: (Fraction(text), text))(f"{n}.{r.choice(['0', '5', '50', '000001', '999999', '25'])}")
    pieces = []
    for _ in range(r.choice([1, 1, 2, 3, 5])):
        form = r.choice('<>---')
        a, b = number(), number()
        if form == '-':
            while a[0] == b[0]:
                b = number()
            a, b = sorted((a, b))
            pieces.append(f'{blank()}{a[1]}{blank()}-{blank()}{b[1]}{blank()}')
        else:
            pieces.append(f'{blank()}{form}{blank()}{a[1]}{blank()}')
    return dict(text=','.join(pieces))


def bad_piece(*those):
    def put(r, case):
        pieces = case['text'].split(',')
        pieces.insert(r.randint(0, len(pieces)), r.choice(those))
        case['text'] = ','.join(pieces)
    return put


TEXT = [Fault('Text', 'an empty piece', bad_piece('', ' ')), Fault('Text', 'a long dash', bad_piece('5\u201310', '5\u20137')), Fault('Text', 'another blank', bad_piece('\t5-7', '5-\u00a07', '5-7\n')),
        Fault('Text', 'seven digits', bad_piece('1.1234567-5', '<0.0000001')), Fault('Text', 'other digits', bad_piece('\u0665-7', '<\u0967')),
        Fault('Text', 'a sign or a point too many', bad_piece('5---7', '- 5-7', '+5-7', '5.-7', '.5-7', '5-7-9', '<<5', '>', '<5-7')), Fault('Text', 'words', bad_piece('x', '5 to 7', '1e3-1e4')),
        Fault('Number', 'one above the largest', bad_piece('5-1000000001', '>1000000001', '<1000000000.000001')), Fault('Number', 'one below the least', bad_piece('-1000000001-5', '<-1000000000.000001')),
        Fault('Number', 'also one number alone', bad_piece('1000000001', '-1000000000.000001')), Fault('Number', 'also from high to low', bad_piece('1000000001-5', '5--1000000001')),
        Fault('Single', 'one number alone', bad_piece('7', '-5', ' 5.5 ', '1000000000')), Fault('Order', 'from high to low', bad_piece('10-5', '-1--3', '0.000001-0')), Fault('Order', 'twice the same', bad_piece('5-5', '5-5.0', '0--0')),
        Range('Number', 'number', -10**9, 10**9, lambda r, c, v: bad_piece(f'<{v}', f'>{v}')(r, c)), Size('Long', 'most_characters', lambda c: len(c['text']))]


def make_curve(r):
    return dict(C=r.choice([None, 0, 1, 2, 700, 5_500, 7_500, 10_000, *(r.randint(0, 10_000) for _ in range(15))]))


CURVE = [Range('Number', 'C', 0, 10_000, argument('C'))]


def make_gradient(r):
    form = r.choice(['half', 'half', 'half', 'square', 'any', 'any', 'small', 'missing', 'finest'])
    d = r.choice([0, 1, 2, r.randint(1, 10**6), r.randint(1, 15_556_349_186)])
    beside = Fraction(r.choice([-1, 0, 1]), r.choice([10**24, 10**25, 4 * 10**12]))
    T = {'half': Fraction(max(0, 2 * d - 1)**2, 4 * 10**12) + beside, 'square': Fraction(d * d, 10**12) + beside, 'any': Fraction(r.randint(0, 10**9), r.randint(5, 10**12)),
         'small': Fraction(r.randint(0, 9), r.randint(10**12, 10**13)), 'missing': None, 'finest': Fraction(2 * r.randint(0, 10**24) * 5 + 1, 16 * 10**24)}[form]
    if T is not None and not (0 <= T <= 242_000_000 and T.denominator <= 16 * 10**24):
        T = Fraction(1, 3)
    tag('2.12: a half', T is not None and T.denominator > 1 and form == 'half' and beside == 0)
    tag('2.12: just below a half', form == 'half' and beside < 0)
    tag('2.12: the largest denominator', T is not None and T.denominator == 16 * 10**24)
    return dict(T=T)


GRADIENT = [Range('Slope', 'T', 0, 242_000_000, argument('T')), Fault('Slope', 'a denominator of one too much', lambda r, c: c.update(T=Fraction(r.choice([1, 2]), 16 * 10**24 + 1))),
            Fault('Slope', 'a little above the largest', lambda r, c: c.update(T=242_000_000 + Fraction(1, 7))), Fault('Slope', 'a little below 0', lambda r, c: c.update(T=Fraction(-1, 10**20)))]

# ================================================================ all kinds

MARKS = {'fill': one.FILLS, 'source': ('column', 'each', 'drawn'), 'take': ('centre', 'touched'), 'meet': ('touch', 'area'), 'noarea': ('zero', 'only'), 'keep': ('closest', 'first'), 'join': ('groups', 'each', 'inner', 'left'),
         'by': ('whole', 'parts'), 'holes': ('keep', 'fill'), 'twice': ('refuse', 'all'), 'clash': ('last', 'first'), 'gaps': ('skip', 'vote'), 'tie': ('low', 'middle', 'late', 'none'), 'end': ('with', 'without')}

# name, maker, answer, the reasons of the words, the ways to them
KINDS = [
    ('1.2 repaired', make_repaired, one.repaired, 'Long, Scale, Corner, Point', REPAIRED),
    ('1.3 remaining', make_remaining, one.remaining, 'Long, Least, Area', REMAINING),
    ('1.4 largest', make_largest, one.largest_at, 'Long, Scale, Area, Corner, Margin, Grid, Map, Value', LARGEST),
    ('1.5 identifiers', make_identifiers, one.identifiers, 'Long, Corner, Number', IDENTIFIERS),
    ('1.6 census', make_census, one.census, 'Long, Reach, Scale, Corner, Point, Area, Names, Fields', CENSUS),
    ('1.7 merged', make_merged, one.merged, 'Long, Corner', MERGED),
    ('2.2 cells', make_cells, two.grid_cells, 'Long, Side, Least, Corner, Large', CELLS),
    ('2.3 share', make_share, two.crop_share, 'Long, Over, Crops, Code', SHARE),
    ('2.4 joined', make_joined, two.joined, 'Long, Names, Fields, Twice, Large', JOINED),
    ('2.5 pixel', make_pixel, two.pixel_area, 'Grid, Flat', PIXEL),
    ('2.6 frequent', make_frequent, two.most_frequent, 'Years, Code', FREQUENT),
    ('2.7 soil', make_soil, two.soil_on_land, 'Long, Map, Land, Code, Value', SOIL),
    ('2.8 greenness', make_green, two.greenness, 'Long, Window, Day, Value, Weight', GREEN),
    ('2.9 fire', make_fire, two.fire, 'Long, Years, Least, Part, Value', FIRE),
    ('2.10 intervals', make_text, two.intervals, 'Long, Text, Number, Single, Order', TEXT),
    ('2.11 curve', make_curve, two.dry_curve_number, 'Number', CURVE),
    ('2.12 gradient', make_gradient, two.gradient, 'Slope', GRADIENT),
]


def reasons_in(kind, answer, case):
    """All reasons that hold in a case."""
    before, one.heard = one.seen.copy(), set()
    try:
        answer(**case)
    except one.Refused as e:
        one.heard.add(e.reason)
        if kind == '2.10 intervals':      # it stops at the first piece with a fault
            for piece in case['text'].split(','):
                try:
                    answer(piece)
                except one.Refused as e:
                    one.heard.add(e.reason)
    found, one.heard = one.heard, None
    one.seen.clear()
    one.seen.update(before)
    return found


def spoiled(r, kind, make, answer, ways, reasons):
    """A case in which all these reasons hold."""
    global tags
    for _ in range(200):
        before, labels = tags.copy(), []
        case = make(r)
        try:
            picked = [r.choice([way for way in ways if way.reason == reason]) for reason in reasons]
            for way in sorted(picked[::-1], key=lambda way: isinstance(way, Size)):      # sizes are counted last
                if isinstance(way, Size):
                    case[way.name] = way.count(case) - 1
                    labels.append(f'{kind}: {way.name}, one too many')
                elif isinstance(way, Range):
                    labels.append(f'{kind}: ' + way.set(r, case, 'one below the least', 'one above the largest'))
                else:
                    way.put(r, case)
                    labels.append(f'{kind}: {way.label}')
        except (IndexError, ValueError):  # the case has no room for a fault
            tags = before
            continue
        if set(reasons) <= reasons_in(kind, answer, case):
            for label in labels:
                tag(label)
            return case
        tags = before
    raise AssertionError(f'{kind}: no case with {reasons}')


def at_a_limit(r, kind, make, ways):
    """A case that is often at a limit, and is not refused for it."""
    case = make(r)
    if r.random() < 0.35:
        way = r.choice([way for way in ways if not isinstance(way, Fault)])
        try:
            if isinstance(way, Size):
                case[way.name] = way.count(case)
                tag(f'{kind}: {way.name}, just enough')
            else:
                tag(f'{kind}: ' + way.set(r, case, 'the least', 'the largest'))
        except (IndexError, ValueError):
            pass
    return case


def with_plans(seed, count):
    """Gives (kind, case, answer, reasons that were planned)."""
    for number in range(count):
        for i, (kind, make, answer, reasons, ways) in enumerate(KINDS):
            r = random.Random(f'{seed} {number} {i}')                  # no kind changes another
            reasons, plan = reasons.split(', '), ()
            if number % 4 == 3:
                plans = [(reason,) for reason in reasons] + list(combinations(reasons, 2))
                plan = plans[number // 4 % len(plans)]
                case = spoiled(r, kind, make, answer, ways, plan)
            else:
                case = at_a_limit(r, kind, make, ways)
            try:
                got = answer(**case)
            except one.Refused as e:
                got = {'refused': e.reason, **({} if e.place is None else {'place': e.place})}
            yield kind, case, got, plan


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    for kind, case, got, _ in with_plans(seed, count):
        yield kind, case, got


def is_refused(got):
    return isinstance(got, dict) and 'refused' in got


def another_answer(answer, case, got, name, others):
    """Whether another value of one argument gives another answer. A refusal counts for `twice` only."""
    for other in others:
        if other != case[name]:
            try:
                if answer(**{**case, name: other}) != got:
                    return True
            except one.Refused:           # `twice` does nothing but refuse
                if name == 'twice':
                    return True
            except ValueError:
                pass
    return False


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    answers = {kind: answer for kind, _, answer, _, _ in KINDS}
    answered, first_reason, planned, matters, values = Counter(), Counter(), Counter(), Counter(), Counter()
    kept = {kind: [] for kind in answers}
    for kind, case, got, plan in with_plans(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': got}, default=str) + '\n')
        planned[kind, plan] += 1
        if is_refused(got):
            first_reason[kind, got['refused']] += 1
            tag(f'{kind}: refused without a plan', False)
            continue
        answered[kind] += 1
        values.update(f'{kind}, {name} = {case[name]}' for name in case if name in MARKS)
        kept[kind].append((case, got))
    if out:
        out.close()
    seen = one.seen.copy()                # what follows runs the programs again and is not counted
    arguments = []
    for kind, those in kept.items():
        few = {'most_cells': 400} if kind == '2.2 cells' else {}         # an outline of another case can have very many
        for name in [name for name in those[0][0] if not name.startswith('most_') and (kind, name) != ('2.6 frequent', 'Y')]:
            arguments.append(f'{kind}, {name}')
            for n, (case, got) in enumerate(those[:120]):
                others = MARKS.get(name) or [other[name] for other, _ in those[n + 1:n + 6]]
                others = [v for v in others if name != 'join' or (v in ('groups', 'each')) == (kind == '1.7 merged')]
                matters[arguments[-1]] += another_answer(answers[kind], {**{k: v for k, v in case.items() if not k.startswith('most_')}, **few}, got, name, others)
    never = 0

    def show(title, names, table):
        nonlocal never
        print(title)
        for name in names:
            never += not table[name]
            print(f"{table[name]:9}  {name if isinstance(name, str) else ': '.join(map(str, name))}" + ('' if table[name] else '   NOT REACHED'))
    here = Path(__file__).resolve().parent
    text = (here / 'rule_1.py').read_text() + (here / 'rule_2.py').read_text()
    for kind, _, _, _, ways in KINDS:     # the names that the ways can give
        for way in ways:
            if isinstance(way, Size):
                named.update(f'{kind}: {way.name}, {end}' for end in ('just enough', 'one too many'))
            elif isinstance(way, Range):
                named.update(f'{kind}: {way.label}, {name}' for name in way.values)
            else:
                named.add(f'{kind}: {way.label}')
    show('Branches, ties and halves', dict.fromkeys(re.findall(r"(?:note\(|, |heard\()'(\d\.\d+ [^']+)'", text)), seen)
    show('Special inputs and limits', sorted(name for name in named if not name.endswith('without a plan')), tags)
    show('Answered', list(answers), answered)
    show('Refused, by the reason that is given', [(kind, why) for kind, _, _, reasons, _ in KINDS for why in reasons.split(', ')], first_reason)
    show('Two reasons in one input', [(kind, pair) for kind, _, _, reasons, _ in KINDS for pair in combinations(reasons.split(', '), 2)], planned)
    show('Arguments with a mark', sorted(values), values)
    show('Another value of the argument gives another answer, among 120 cases', arguments, matters)
    print(f'{never} names of these lists are not reached')


if __name__ == '__main__':
    main()
