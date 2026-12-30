"""Made-up questions for the waters, forests and places that are named, each with an answer from a second way that takes nothing from named_features.py.

made_up.py [SEED [COUNT]] [--write]. It ends with an error when the two ways differ or a case of the list comes too seldom.
With --write it prints one line of JSON for each question and its answer. made_up.py SEED 1 large asks for the largest sizes.
The geometry of the second way and the shapes are those of ../shape_chains/made_up.py.
"""
import importlib.util
import json
import os
import random
import sys
from collections import Counter
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from itertools import product

spec = importlib.util.spec_from_file_location('shape_questions', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'shape_chains', 'made_up.py'))
second = importlib.util.module_from_spec(spec)
spec.loader.exec_module(second)
D, half_up, laid, rect, turned = second.D, second.half_up, second.laid, second.rect, second.turned
A17 = 10**17
MOST = 10**13


# ================================================ the second way

def direction(v):
    """Which half of the turn, then the slope: an order of vectors against the clock from the east on."""
    return 0 if v[1] > 0 or v[1] == 0 and v[0] > 0 else 1


def by_direction(a, b):
    if direction(a) != direction(b):
        return direction(a) - direction(b)
    cross = a[0] * b[1] - a[1] * b[0]
    return -1 if cross > 0 else 1 if cross < 0 else 0


@lru_cache(None)
def steps_of_disc(m, n):
    """The corners of D that are at the edge in some direction, found for each two corners, as steps from one to the next against the clock."""
    quarter = [(half_up(Fraction(m * (n * n - j * j), n * n + j * j)), half_up(Fraction(2 * m * n * j, n * n + j * j))) for j in range(n)]
    points = [*dict.fromkeys([*quarter, *((-y, x) for x, y in quarter), *((-x, -y) for x, y in quarter), *((y, -x) for x, y in quarter)])]
    here = min(points, key=lambda p: (p[1], p[0]))
    start, steps = here, []
    while True:
        # the next corner has no point to the right of the way to it, and is the farthest of those in line
        there = None
        for p in points:
            if p == here:
                continue
            if there is None:
                there = p
                continue
            cross = (there[0] - here[0]) * (p[1] - here[1]) - (there[1] - here[1]) * (p[0] - here[0])
            if cross < 0 or cross == 0 and abs(p[0] - here[0]) + abs(p[1] - here[1]) > abs(there[0] - here[0]) + abs(there[1] - here[1]):
                there = p
        steps.append((there[0] - here[0], there[1] - here[1]))
        here = there
        if here == start:
            return start, tuple(steps)


def moved_along(a, b, m, n):
    """D moved from a to b: the steps of D and the way there and back, put in order by their direction."""
    (x, y), steps = steps_of_disc(m, n)
    way = b[0] - a[0], b[1] - a[1]
    low = min(a, b, key=lambda p: (p[1], p[0]))
    every = [*steps] + ([way, (-way[0], -way[1])] if way != (0, 0) else [])
    x, y, ring, last = x + low[0], y + low[1], [], None
    for v in sorted(every, key=cmp_to_key(by_direction)):
        if last is None or by_direction(last, v):
            ring.append([x, y])
        x, y, last = x + v[0], y + v[1], v
    return ring


def halves(ring):
    """For each side the numbers p, q, r with p·x + q·y >= r on the inner side."""
    return [(a[1] - b[1], b[0] - a[0], (a[1] - b[1]) * a[0] + (b[0] - a[0]) * a[1]) for a, b in second.sides(ring)]


def length_within(a, b, sides):
    """The part of the way from a to b that no side cuts off."""
    first, last = Fraction(0), Fraction(1)
    for p, q, r in sides:
        start, more = p * a[0] + q * a[1] - r, p * (b[0] - a[0]) + q * (b[1] - a[1])
        if more == 0:
            if start < 0:
                return Fraction(0)
            continue
        at = Fraction(-start, more)
        if more > 0:
            first = max(first, at)
        else:
            last = min(last, at)
    return max(Fraction(0), last - first)


def beside(a, b):
    """Whether two lists of corners are parted by a line along an axis."""
    return any(max(p[i] for p in a) <= min(p[i] for p in b) or max(p[i] for p in b) <= min(p[i] for p in a) for i in (0, 1))


def expected(q):
    outline, m, n = q['outline'], q['margin'], q['round']
    rings = [moved_along(a, b, m, n) for a, b in second.sides_of(outline)] if m else []
    rings = [ring for i, ring in enumerate(rings) if ring not in rings[:i]]
    walls = [halves(ring) for ring in rings]
    areas = []
    for polygon in q['polygons']:
        corners = [corner for part in polygon for ring in part for corner in ring]
        near = [[ring] for ring in rings if corners and not beside(corners, ring)]
        areas.append(second.ground(polygon, outline + near) if corners else Fraction(0))
    left = [i for i, area in enumerate(areas) if area >= q['least']]
    large, chosen = len(left), []
    while left and len(chosen) < q['top']:
        i = left[0] if q['order'] == 'list' else max(left, key=lambda i: (areas[i], -i))
        chosen.append(i)
        left.remove(i)
    cut = q['order'] == 'area' and bool(chosen) and any(areas[i] == areas[chosen[-1]] for i in left)
    lines = []
    for parts in q['lines']:
        edges = [(a, b) for part in parts for a, b in zip(part, part[1:]) if a != b]
        lines.append([sum((second.part_inside(a, b, outline) for a, b in edges), Fraction(0)), sum((length_within(a, b, sides) for a, b in edges for sides in walls), Fraction(0))])
    places = [None if place is None else [second.within(*place, outline), any(all(p * place[0] + s * place[1] >= r for p, s, r in sides) for sides in walls)] for place in q['places']]
    return {'chosen': [[i + 1, half_up(areas[i]), half_up(areas[i] / q['unit'])] for i in chosen], 'large': large, 'cut': int(cut), 'areas': [half_up(v) for v in areas], 'lines': [int(any(v)) for v in lines],
            'places': [None if v is None else int(any(v)) for v in places]}, {'areas': areas, 'lines': lines, 'places': places, 'rings': rings, 'walls': walls}


# ================================================ what is asked

SMALL = [name for name in second.WITH_CENTRE if name != 'rings that nearly cancel']


def a_polygon(r, frame, outline, margin):
    """A shape on the net of the outline, on its border, in the margin, or the outline itself."""
    x, y, u, v = frame
    way = r.random()
    if way < .1:
        return outline
    if way < .16:
        return laid(second.shape(r, r.choice([*second.EMPTY])), frame)
    if way < .22:
        return laid(turned(r, second.many_parts(r, r.choice([2, 3]))), frame)
    if way < .4:
        its = turned(r, second.shape(r, r.choice(SMALL)))
        return laid(its, (x + r.choice([-2, 0, 3, 7]) * u, y + r.choice([-2, 0, 3]) * v, max(1, u // 2), max(1, v // 2)))
    w, s = x + r.randint(-3, 9) * u + r.choice([0, 0, margin, -margin]), y + r.randint(-3, 9) * v + r.choice([0, 0, margin])
    return [[second.moved([[rect(0, 0, r.randint(1, 4) * u, r.randint(1, 3) * v)]], w, s)[0][0]]]


def a_line(r, frame, outline, rings):
    x, y, u, v = frame

    def spot():
        return [x + r.randint(-4, 12) * u, y + r.randint(-4, 12) * v]
    edges = [(a, b) for ring in rings + [ring for part in outline for ring in part] if ring for a, b in second.sides(ring) if a != b]
    parts = []
    for _ in range(r.choice([0, 1, 1, 1, 2])):
        way = r.random()
        if way < .35 or not edges:
            parts.append([spot() for _ in range(r.choice([0, 1, 2, 2, 3]))])
            continue
        a, b = r.choice(edges)
        dx, dy = b[0] - a[0], b[1] - a[1]
        if way < .55:
            parts.append([[*a], [*b]])
        elif way < .7:
            # beside the side, by one unit
            k = r.choice([1, -1])
            parts.append([[a[0] + k * (dy > 0) - k * (dy < 0), a[1] - k * (dx > 0) + k * (dx < 0)], [b[0] + k * (dy > 0) - k * (dy < 0), b[1] - k * (dx > 0) + k * (dx < 0)]])
        elif way < .85:
            # from a corner outward or inward: one point in common, or more
            parts.append([[*a], [a[0] + r.choice([-1, 0, 1]) * u, a[1] + r.choice([-1, 0, 1]) * v]])
        elif way < .89:
            # round the whole outline, from the west side to the east
            parts.append([[x + a * u, y + b * v] for a, b in ((-5, 4), (-5, 13), (13, 13), (13, 4))])
        elif way < .94:
            parts.append([[*b], [b[0] + dx, b[1] + dy]])
        else:
            parts.append([[*a], [*a], [*b]][:r.choice([2, 3])])
    return parts


def a_place(r, frame, outline, rings):
    x, y, u, v = frame
    way = r.random()
    if way < .1:
        return None
    corners = [corner for ring in rings for corner in ring] + [corner for part in outline for ring in part for corner in ring]
    if way < .4 or not corners:
        return [x + r.randint(-4, 12) * u + r.choice([0, u // 2]), y + r.randint(-4, 12) * v + r.choice([0, v // 2])]
    if way < .7 or not rings:
        a = r.choice(corners)
    else:
        a, b = r.choice(second.sides(r.choice(rings)))
        a = [(a[0] + b[0]) // 2, (a[1] + b[1]) // 2]
    return [a[0] + r.choice([0, 0, 1, -1]), a[1] + r.choice([0, 0, 0, 1, -1])]


def make(r, turn):
    names = set()
    u = r.choice([10**12, 10**12, 2 * r.randint(10**11, 2 * 10**12), 2 * 10**12, 2 * r.randint(10**9, 10**10), 2 * r.randint(10**9, 10**10), r.choice([4, 10, 1_000])])
    frame = r.choice([78 * D, r.randint(68 * D, 96 * D), -2 * u]), r.choice([13 * D + D // 2, r.randint(-58 * D, 58 * D), -3 * u]), u, r.choice([u, u, 2 * u])
    if r.random() < .15:
        # ten squares of this net are a whole number of cm²
        u, frame = 10**12, (78 * D, 13 * D + D // 2, 10**12, 10**12)
    margin = min(MOST, r.choice([0, 0, 0, 0, u, u, 2 * u, u // 2, 3 * u, r.randint(1, 3 * u), r.choice([1, 2, 5]), MOST if u > 10**11 else u]))
    corners = r.choice([1, 2, 2, 3, 4, 5]) if r.random() < .92 else 16
    name, outline = second.drawn_shape(r, turn, second.SHAPES, 0)
    if corners == 16 and margin:
        name, outline = 'a triangle', turned(r, second.shape(r, 'a triangle'))
    elif r.random() < .12:
        name, outline = 'many parts', turned(r, second.many_parts(r, r.choice([2, 3])) if not margin else [[rect(0, 0, 2, 3)], [rect(3, 0, 5, 3), rect(4, 1, 5, 2)], [rect(6, 4, 8, 8)]])
    names.add(name)
    outline = laid(outline, frame)
    rings = [moved_along(a, b, margin, corners) for a, b in second.sides_of(outline)] if margin else []
    top = r.choice([0, 0, 1, 1, 2, 2, 3, 5, 10**6])
    polygons = [a_polygon(r, frame, outline, margin) for _ in range(r.choice([0, 1, 2, 3, 4]) if corners < 16 else 1)]
    if polygons and r.random() < .35:
        for _ in range(r.choice([1, 2])):
            polygons.insert(r.randrange(len(polygons) + 1), r.choice(polygons))
        top = r.choice([1, 1, 2, 3])
    if polygons and r.random() < .15:
        # two polygons that differ by one unit
        x, y, w, h = frame[0] + r.randint(0, 5) * u, frame[1] + r.randint(0, 5) * frame[3], 2 * u, frame[3]
        twins = [[[[[x, y], [x + w + more, y], [x + w + more, y + h], [x, y + h]]]] for more in r.choice([(0, 1), (0, 1), (1, 0)])]
        polygons[r.randrange(len(polygons)):] = twins
        top = r.choice([1, 1, 2])
    if corners < 16 and r.random() < .3:
        # a small one before a large one that comes twice
        i, j = r.randint(0, 6), r.randint(0, 6)
        polygons = [laid([[rect(i, j, i + 1, j + 1)]], frame), *[laid([[rect(0, 0, 8, 8)]], frame)] * 2]
        top = 2 if turn % 2 else r.choice([1, 3, 3, 5])
    elif turn % 2 == 0 and corners < 16 and r.random() < .2:
        # two alone that differ by one unit in the middle of the net, for `area`
        x, y, w, h = frame[0], frame[1], 4 * u, 8 * frame[3]
        polygons = [[[[[x, y], [x + w + more, y], [x + w + more, y + h], [x, y + h]]]] for more in r.choice([(0, 1), (0, 1), (1, 0)])]
        top = r.choice([1, 1, 2])
    whole = None
    if frame[1:] == (13 * D + D // 2, 10**12, 10**12) and corners < 16 and r.random() < .6:
        polygons.append(laid([[rect(1, 1, 3, 6)]], frame))
        whole = len(polygons) - 1
    lines = [a_line(r, frame, outline, rings) for _ in range(r.choice([0, 1, 2, 3, 4]))]
    places = [a_place(r, frame, outline, rings) for _ in range(r.choice([0, 1, 3, 6, 8]))]
    q = {'margin': margin, 'round': corners, 'order': ('area', 'list')[turn % 2], 'least': 1, 'top': top, 'unit': r.choice([10**7, 10**8, 1, 7, r.randint(1, 10**9), 10**9]), 'outline': outline, 'polygons': polygons, 'lines': lines, 'places': places}
    every = expected({**q, 'lines': [], 'places': []})[1]['areas']
    areas = [v for v in every if v >= 1]
    if whole is not None and every[whole] >= 1 and r.random() < .7:
        q['least'] = every[whole].numerator // every[whole].denominator
    elif areas and r.random() < .7:
        v = r.choice(areas)
        down = v.numerator // v.denominator
        q['least'] = min(A17, max(1, r.choice([down, down + 1, down + 1, half_up(v), down // 2])))
    elif r.random() < .3:
        q['least'] = r.choice([10**8, A17])
    if areas and r.random() < .8 and u < 10**11:
        q['unit'] = min(10**9, 2 * half_up(r.choice([v for v in areas if v < half_up(v)] or areas)))
    elif areas and r.random() < .2:
        # an area that is a half of the unit more than a whole number of them, or nearly
        q['unit'] = min(10**9, max(1, 2 * half_up(r.choice(areas)) // r.choice([1, 3, 5, 101])))
    return q, names


# ================================================ what is reached

def look(tags, q, found, seen):
    m, areas = q['margin'], seen['areas']

    def flags(*pairs):
        tags.update(name for name, holds in pairs if holds)
    order = q['order']
    how = 'wide' if m else 'margin 0'
    flags((how, True), (f'`{order}`', True), ('a margin of 0.01 degree', m == MOST), ('a margin of 1 to 5 units', 0 < m < 6), *((f'`round` {n}, wide', m and q['round'] == n) for n in (1, 2, 3, 4, 5, 16)), ('a corner of D is another by its rounding', m and m < 1_000),
          ('`top` 0, and large ones', q['top'] == 0 and found['large']), ('fewer large ones than `top`', 0 < found['large'] < q['top']), ('large ones are left out', found['large'] > q['top'] > 0), ('`cut` is 1', found['cut']), ('equal areas at the end of a list, no `cut`', order == 'list' and len(found['chosen']) == q['top'] > 0 and found['large'] > q['top'] and any(areas[i] == areas[found['chosen'][-1][0] - 1] for i in range(len(areas)) if i + 1 not in [c[0] for c in found['chosen']])),
          ('chosen in another order than the list', [c[0] for c in found['chosen']] != sorted(c[0] for c in found['chosen'])), ('two chosen ones with equal areas', len({areas[c[0] - 1] for c in found['chosen']}) < len(found['chosen'])),
          ('an area below `least` that is rounded to it', any(v < q['least'] == half_up(v) for v in areas)), ('an area at least `least`, and only the exact one shows it', any(v >= q['least'] == half_up(v) and v != q['least'] for v in areas)), ('an area just at `least`', any(v == q['least'] for v in areas)),
          ('two areas that differ and are equal when rounded', any(a != b and half_up(a) == half_up(b) for a in areas for b in areas)), ('the area in units is another one when it is made from the rounded area', any(half_up(areas[c[0] - 1] / q['unit']) != half_up(Fraction(half_up(areas[c[0] - 1]), q['unit'])) for c in found['chosen'])),
          ('a chosen area of 0 units', any(c[2] == 0 for c in found['chosen'])), ('no polygon', not q['polygons']), ('no line', not q['lines']), ('no place', not q['places']), ('an outline without a corner', not second.rings_of([q['outline']]) or not any(second.rings_of([q['outline']]))),
          ('an outline without area, wide', m and second.area_by_border([q['outline']], False) == 0 and seen['rings']))
    for polygon, area in zip(q['polygons'], areas):
        whole = second.ground(polygon)
        flags((f'a polygon outside, {how}', whole and not area), (f'a polygon wholly inside, {how}', whole and area == whole), (f'a polygon partly inside, {how}', 0 < area < whole), ('a polygon without area', not whole))
    for (own, wide), parts in zip(seen['lines'], q['lines']):
        edges = [(a, b) for part in parts for a, b in zip(part, part[1:])]
        # the walls with an edge along them, and what of it is on the piece
        along = [(p < 0 or p == 0 and s < 0, length_within(a, b, sides)) for a, b in edges if a != b for sides in seen['walls'] for p, s, r in sides if p * a[0] + s * a[1] == r == p * b[0] + s * b[1] and length_within(a, b, sides)]
        # more of an edge than a point is strictly within a piece
        deep = any(length_within(a, b, sides) and not any(p * a[0] + s * a[1] == r == p * b[0] + s * b[1] for p, s, r in sides) for a, b in edges if a != b for sides in seen['walls'])
        touches = any(length_within(a, a, sides) == 1 or length_within(b, b, sides) == 1 for a, b in edges for sides in seen['walls'])
        flags((f'a line inside, {how}', own or wide), (f'a line outside, {how}', not own and not wide and edges), ('a line inside only by the margin', wide and not own), ('a line that has only points in common with the wide outline', touches and not own and not wide),
              ('a line along the border of a piece of the margin', along), ('a line inside only along the border of a piece', along and not own and wide == sum(v for _, v in along) and not deep), ('a line along the border of a piece that is inside another piece', along and deep), ('a line along the border of a piece, on its east or north side', any(low for low, _ in along)),
              ('a line without an edge', not edges), ('an edge of length 0', any(a == b for a, b in edges)), ('a line of two parts or more', len(parts) > 1), ('a line along a side of the outline, in, margin 0', not m and any(a != b and (tuple(a), tuple(b)) in {(tuple(c), tuple(d)) for c, d in second.sides_of(q['outline'])} and second.part_inside(a, b, q['outline']) for a, b in edges)), ('a line along a side of the outline, not in', not own and not m and any(second.meets_edge(*a, q['outline']) and second.meets_edge(*b, q['outline']) and a != b for a, b in edges)))
    for place, its in zip(q['places'], seen['places']):
        if place is None:
            tags.add('a place that is `M`')
            continue
        own, wide = its
        on = any(p * place[0] + s * place[1] == r for sides in seen['walls'] if all(p * place[0] + s * place[1] >= r for p, s, r in sides) for p, s, r in sides)
        strictly = any(all(p * place[0] + s * place[1] > r for p, s, r in sides) for sides in seen['walls'])
        flags(('a place on the border of a piece and strictly within another', on and strictly), ('a place inside only by the border of a piece', on and not strictly and not own), ('a place on a side of the outline, in, margin 0', not m and own and second.meets_edge(*place, q['outline'])))
        flags((f'a place inside, {how}', own or wide), (f'a place outside, {how}', not own and not wide), ('a place inside only by the margin', wide and not own), ('a place on the border of a piece of the margin', on and not own),
              ('a place one unit outside a piece of the margin', not own and not wide and any(all(p * place[0] + s * place[1] >= r - abs(p) - abs(s) for p, s, r in sides) for sides in seen['walls'])), ('a place on a side of the outline, not in, margin 0', not m and not own and second.meets_edge(*place, q['outline'])))


CASES = ['wide', 'margin 0', '`area`', '`list`', 'a margin of 0.01 degree', 'a margin of 1 to 5 units', *(f'`round` {n}, wide' for n in (1, 2, 3, 4, 5, 16)), 'a corner of D is another by its rounding', '`top` 0, and large ones', 'fewer large ones than `top`', 'large ones are left out', '`cut` is 1', 'equal areas at the end of a list, no `cut`',
         'chosen in another order than the list', 'two chosen ones with equal areas', 'an area below `least` that is rounded to it', 'an area at least `least`, and only the exact one shows it', 'an area just at `least`', 'the area in units is another one when it is made from the rounded area', 'a chosen area of 0 units', 'two areas that differ and are equal when rounded', 'no polygon', 'no line', 'no place', 'an outline without a corner', 'an outline without area, wide'] + \
    [f'a polygon {name}, {how}' for name in ('outside', 'wholly inside', 'partly inside') for how in ('wide', 'margin 0')] + ['a polygon without area', *(f'a {what} {where}, {how}' for what in ('line', 'place') for where in ('inside', 'outside') for how in ('wide', 'margin 0')), 'a line inside only by the margin', 'a line that has only points in common with the wide outline',
     'a line along the border of a piece of the margin', 'a line inside only along the border of a piece', 'a line along the border of a piece that is inside another piece', 'a line along the border of a piece, on its east or north side', 'a line along a side of the outline, in, margin 0', 'a place on the border of a piece and strictly within another', 'a place inside only by the border of a piece', 'a place on a side of the outline, in, margin 0', 'a line without an edge', 'an edge of length 0', 'a line of two parts or more', 'a line along a side of the outline, not in', 'a place that is `M`', 'a place inside only by the margin', 'a place on the border of a piece of the margin', 'a place one unit outside a piece of the margin', 'a place on a side of the outline, not in, margin 0', *second.SHAPES, 'many parts']

# ================================================ what is refused


def near_the_end(i, v, sign):
    """An outline that is in range, and a margin of which only the wide outline is not."""
    def change(r, q):
        m = r.choice([1, 5, 10**12])
        corner = [78 * D, 13 * D]
        corner[i] = v - sign * (m - 1)
        other = [corner[0] - sign * 10**12 * (i == 0), corner[1] - sign * 10**12 * (i == 1)]
        q.update(margin=m, outline=[r.choice([[[corner]], [[corner, other]], [[corner, other, [other[0] + 10**12 * (i == 1), other[1] + 10**12 * (i == 0)]]]])])
    return change


FAULTS = {
    'Argument': [second.word('order'), *second.number('margin', 0, MOST), *second.number('round', 1, 64), *second.number('least', 1, A17), *second.number('top', 0, 10**6), *second.number('unit', 1, 10**9)],
    'Range': second.corner_out('the outline', lambda q: second.rings_of([q['outline']])) + second.corner_out('a polygon', lambda q: second.rings_of(q['polygons'])) + second.corner_out('a line', lambda q: [part for parts in q['lines'] for part in parts])
    + second.position_out('a place', lambda q: [(q['places'], i) for i in range(len(q['places']))]) + [('wide', f'the wide outline alone is {way}', near_the_end(i, v - (1 if v > 0 else -1), 1 if v > 0 else -1)) for way, (i, v) in second.OUT.items()],
}


def spoil(r, turn, changes):
    """A question with the changes, those of the shapes first. None when a change finds no place."""
    for _ in range(80):
        q = json.loads(json.dumps(make(r, turn * 5 + r.randrange(1, 9))[0]))
        try:
            for _, change in sorted(changes, key=lambda each: each[0] == 'Argument'):
                change(r, q)
            return q
        except IndexError:
            continue


def plans():
    """The faults alone, 20 times each, and each two of different names, twice."""
    rows = [(refusal, f'{refusal}: {name}', [(refusal, change)]) for refusal, faults in FAULTS.items() for _, name, change in faults for _ in range(20)]
    rows += [('Argument', 'Argument beside Range', [('Argument', a[2]), ('Range', b[2])]) for a, b in product(*FAULTS.values()) for _ in range(1)]
    random.Random('plans').shuffle(rows)
    return rows


def made(seed, count, kind='named'):
    """(question, cases, answer), all without named_features.py."""
    rows = plans()
    accepted = refused = 0
    for turn in range(count):
        r = random.Random(f'{seed} {turn}')
        if (turn + 1) * len(rows) // 2_000 > turn * len(rows) // 2_000:
            name, tag, changes = rows[refused % len(rows)]
            refused += 1
            yield {'question': kind, **spoil(r, turn, changes)}, {tag}, {'refused': name}
            continue
        q, names = make(r, accepted)
        accepted += 1
        found, seen = expected(q)
        tags = set(names)
        look(tags, q, found, seen)
        yield {'question': kind, **q}, tags, {'answer': found}


def large(seed):
    """(name, question, answer) for the largest sizes and the first that are refused. Most hold one list many times."""
    million, bad = 10**6, [200 * D, 0]
    box = laid([[rect(0, 0, 8, 8)]], (78 * D, 13 * D, 10**12, 10**12))
    q = {'question': 'named', 'margin': 0, 'round': 16, 'order': 'area', 'least': 1, 'top': 10**6, 'unit': 1, 'outline': box, 'polygons': [], 'lines': [], 'places': []}
    empty = {'chosen': [], 'large': 0, 'cut': 0, 'areas': [], 'lines': [], 'places': []}
    size = half_up(second.ground(box))
    yield '1,000,000 polygons', {**q, 'polygons': [[]] * (million - 1) + [box]}, {'answer': {**empty, 'chosen': [[million, size, size]], 'large': 1, 'areas': [0] * (million - 1) + [size]}}
    yield '1,000,000 lines and places', {**q, 'lines': [[]] * million, 'places': [None] * million}, {'answer': {**empty, 'lines': [0] * million, 'places': [None] * million}}
    yield '1,000,001 polygons', {**q, 'polygons': [[]] * million + [[[[bad]]]]}, {'refused': 'Size'}
    yield '1,000,001 lines', {**q, 'lines': [[]] * million + [[[bad]]]}, {'refused': 'Size'}
    yield '1,000,001 places', {**q, 'places': [None] * million + [bad]}, {'refused': 'Size'}
    ring = [bad] * million
    yield '100,000,101 things in polygons', {**q, 'polygons': [[[ring] * 50], [[ring] * 50]]}, {'refused': 'Size'}
    yield '100,000,100 things in lines', {**q, 'lines': [[ring] * 100]}, {'refused': 'Size'}
    r = random.Random(f'large {seed}')
    for n in (64, 63):
        its = {**q, 'margin': 5 * 10**12, 'round': n, 'outline': laid([[[[0, 0], [8, 1], [3, 7]]]], (78 * D, 13 * D, 10**12, 10**12)), 'polygons': [laid([[rect(7, 0, 14, 9)]], (78 * D, 13 * D, 10**12, 10**12))], 'places': [[78 * D + r.randint(-6 * 10**12, 14 * 10**12), 13 * D + r.randint(-6 * 10**12, 14 * 10**12)] for _ in range(1_000)]}
        yield f'`round` {n}', its, {'answer': expected(its)[0]}


def main():
    from named_features import answer
    write = '--write' in sys.argv
    arguments = [v for v in sys.argv[1:] if v != '--write']
    seed, count = arguments[0] if arguments else '1', int(arguments[1]) if len(arguments) > 1 else 2_000
    if arguments[2:3] == ['large']:
        for name, q, wanted in large(seed):
            if answer(q) != wanted:
                sys.exit(f'DIFFERS: {name}')
            print(f'agrees   {name}')
        return
    reached, refused = Counter(), 0
    for q, tags, wanted in made(seed, count):
        got = answer(q)
        if got != wanted:
            sys.exit(f'DIFFERS: {json.dumps(q)[:3000]}\nnamed_features.py {got}\nmade_up.py {wanted}')
        if write:
            print(json.dumps([q, got]))
        reached.update(tags)
        refused += 'refused' in got
    if write:
        return
    print(f'named: {count} questions, {refused} of them refused')
    cases = [*dict.fromkeys(CASES + [tag for _, tag, _ in sorted(plans(), key=lambda row: ('beside' in row[1], row[1]))])]
    few = 0
    for name in cases + sorted(set(reached) - set(cases)):
        low = name in cases and reached[name] * 2_000 < 20 * count
        few += low
        print(f'{reached[name]:6}  {name}' + ('  TOO FEW' if low else '' if name in cases else '  (not in the list)'))
    if few:
        sys.exit(f'{few} cases occur too seldom')


if __name__ == '__main__':
    main()
