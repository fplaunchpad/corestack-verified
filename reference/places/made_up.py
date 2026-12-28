"""Made-up inputs for rule_1.py and rule_2.py, with counts of what they reach.

    made_up.py SEED [COUNT] [FILE]

COUNT is the number of cases of each kind. FILE gets one line of JSON for each case: the kind,
the arguments by name, and the answer or {"refused": reason}. A fraction is a text, "a/b".
The same seed gives the same cases. Every fifth case of a kind is to be refused, and the reasons
that hold in it go round: each alone, each pair, and all three.

`limits`, where a case has it, lowers the limits of the size of a list, or of all shapes together.
"""
import json
import random
import re
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import floor
from pathlib import Path

import rule_1 as one
import rule_2 as two

tags = Counter()          # what the makers themselves count
NO = None                 # the mark M of rule 1, and of section 5 of rule 2
M = two.M
D = one.DEGREE
PI = Fraction(314159265358979323846264338327950288419716939937510582097, 10**56)

# ================================================================ rule 1: shapes


class Grid:
    """Corners lie on a coarse grid, so many things meet. A step is `u` units long."""
    SIZE = 8

    def __init__(self, r, steps=(1, 2, 3, 10**6, 10**13, 10**13, 7 * D // 10)):
        self.r, self.u = r, r.choice(steps)
        whole = self.SIZE * self.u
        self.x0, self.y0 = r.choice([(0, 0), (-3 * self.u, -5 * self.u), (77 * D + 123_456_789, 13 * D + 987_654_321),
                                     (180 * D - whole, 60 * D - whole), (-180 * D, -60 * D)])
        tags['shapes: at the edge of the range'] += abs(self.x0) > 100 * D

    def at(self, i, j):
        return self.x0 + i * self.u, self.y0 + j * self.u

    def some(self):
        return self.at(self.r.randint(0, self.SIZE), self.r.randint(0, self.SIZE))

    def box(self, west, south, east, north):
        return [self.at(west, south), self.at(east, south), self.at(east, north), self.at(west, north)]

    def some_box(self):
        r, n = self.r, self.SIZE
        west, south = r.randint(0, n - 1), r.randint(0, n - 1)
        ring = self.box(west, south, r.randint(west + 1, n), r.randint(south + 1, n))
        return ring[::-1] if r.random() < 0.3 else ring

    def ring(self):
        r = self.r
        form = r.choice(['box', 'box', 'box', 'three', 'many', 'many', 'bow', 'closed', 'two', 'one', 'none', 'twice', 'level'])
        tags[f'shapes: a ring, {form}'] += 1
        if form in ('three', 'many', 'two', 'one'):
            return [self.some() for _ in range({'three': 3, 'many': r.randint(4, 7), 'two': 2, 'one': 1}[form])]
        if form == 'none':
            return []
        ring = self.some_box()
        if form == 'bow':
            return [ring[0], ring[2], ring[1], ring[3]]
        if form == 'closed':
            return ring + ring[:1]
        if form == 'twice':
            return ring * 2
        if form == 'level':
            return [(x, ring[0][1]) for x, _ in ring]
        return ring

    def part(self):
        r = self.r
        rings = [self.ring() for _ in range(r.choice([1, 1, 1, 1, 2, 2, 3, 0]))]
        if r.random() < 0.2:
            tags['shapes: a hole inside'] += 1
            a, b = r.randint(1, 3), r.randint(1, 3)
            rings = [self.box(0, 0, 8, 8), self.box(a, b, r.randint(a + 1, 7), r.randint(b + 1, 7))]
        return rings

    def outline(self):
        return [self.part() for _ in range(self.r.choice([1, 1, 1, 1, 2, 2, 3, 0]))]

    def tiles(self):
        """Outlines that cover the grid and share their sides, one for each tile."""
        r, n = self.r, self.SIZE
        xs, ys = ([0, *sorted(r.sample(range(1, n), r.randint(0, 2))), n] for _ in 'xy')
        tags['shapes: neighbours that share a side'] += 1
        made = [[[self.box(w, s, e, n)]] for w, e in zip(xs, xs[1:]) for s, n in zip(ys, ys[1:])]
        r.shuffle(made)
        return made

    def outlines(self, count):
        r = self.r
        if r.random() < 0.5:
            made = self.tiles()[:count]
            return made + [self.outline() for _ in range(count - len(made))]
        return [self.outline() for _ in range(count)]

    def point(self, outlines):
        """A place on a corner or a side, one unit beside it, or anywhere."""
        r = self.r
        edges = [e for o in outlines for e in one.edges_of(o)]
        x, y = self.some()
        if edges and r.random() < 0.7:
            (x1, y1), (x2, y2) = r.choice(edges)
            k, n = r.choice([(0, 1), (0, 1), (1, 2), (1, 3)])
            x, y = x1 + (x2 - x1) * k // n, y1 + (y2 - y1) * k // n
        x, y = x + r.choice([0, 0, 0, 0, 1, -1]), y + r.choice([0, 0, 0, 0, 1, -1])
        return min(max(x, -180 * D), 180 * D), min(max(y, -60 * D), 60 * D)


def narrow(r, g):
    """Two boxes that share a small part of the first, so that shares end in a half or are near 0."""
    wide = r.choice([2_000_000, 2_000_000, 10_000_000])
    cut = r.choice([1, 3, 4, 5, 999_999, r.randint(1, wide)])
    (x, y), tall = g.at(0, 0), r.randint(1, 5)
    x, y = min(x, 179 * D), min(y, 59 * D)
    first, second = ([[[(a, y), (b, y), (b, y + tall), (a, y + tall)]]] for a, b in ((x, x + wide), (x + wide - cut, x + wide + 7)))
    return first, second


# ================================================================ rule 1: texts

NAMES = ('kota north', 'aisi', 'bb', '\u0915\u093e k', '\u00e9k')
BLANKS = ' -_\t\n\r'
LOOK_ALIKE = '\u00a0\u2013\u2014\u2010\u00ad\x0b\x0c\x1f\x85\u2003\u2028\u200b\ufeff\u3000()./\u212a\u0130\u017f\u00c9\u0301\u0410\x00'
NOTHING = (NO, '', ' ', '-', '_ \t\n\r-', '\r\n')


def spelled(r, name):
    """The same name after cleaning."""
    text = ''.join(''.join(r.choice(BLANKS) for _ in range(r.randint(1, 3))) if c == ' ' else c.upper() if c.isascii() and r.random() < 0.4 else c
                   for c in name)
    ends = [''.join(r.choice(BLANKS) for _ in range(r.choice([0, 0, 1, 2]))) for _ in 'ab']
    return ends[0] + text + ends[1]


def another(r, name):
    """A name that is not the same after cleaning, though it can look so."""
    tags['texts: a sign that looks like a blank or a letter'] += 1
    sign, i = r.choice(LOOK_ALIKE), r.randint(0, len(name))
    return name.replace('k', sign, 1) if sign == '\u212a' and 'k' in name else name[:i] + sign + name[i:]


def some_text(r, name, same=0.6):
    if '\u00e9' in name and r.random() < 0.3:
        tags['texts: a large letter with an accent'] += 1
        return name.replace('\u00e9', '\u00c9')
    luck = r.random()
    if luck < same:
        return spelled(r, name)
    if luck < same + 0.15:
        tags['texts: blank'] += 1
        return r.choice(NOTHING)
    if luck < same + 0.18:
        tags['texts: exactly 1,000 characters'] += 1
        return r.choice(['a', ' ', '\u0915', '\U0001f33e']) * 1000
    return another(r, name) if luck < same + 0.3 else r.choice(NAMES)


# ================================================================ rule 1: one maker for each section

def shares(r):
    """A least share at the limits, or beside a share that boxes on the grid can have."""
    share = Fraction(r.randint(1, 8), r.randint(1, 8))
    return r.choice([0, 0, 1, 10_000, 1_000_000, 999_999, min(1_000_000, floor(1_000_000 * share) + r.choice([0, 0, 1])),
                     min(1_000_000, floor(1_000_000 * share) + r.choice([0, 0, 1]))])


def case_tehsil(r, small):
    g = Grid(r)
    names = [r.choice(NAMES) for _ in range(3)]
    made = g.outlines(r.randint(1, 5))
    tehsils = [(*(some_text(r, n, 0.9) for n in names), g.outline() if r.random() < 0.5 else [[g.some_box()]])
               for _ in range(r.choice([0, 1, 1, 1, 2, 3]))]
    if not small and r.random() < 0.2:
        first, second = narrow(r, g)
        made.append(first)
        tehsils = [(*names, second)]
    least, apart = shares(r), []
    if not small and r.random() < 0.25:       # a share of k of n parts, against a least at or beside it
        n = r.choice([8, 3, 6, 7])
        k = r.randint(1, n)
        apart = [(77, [[g.box(0, 0, n, 3)]])]
        tehsils = [(*names, [[g.box(n - k, 0, 8, 8)]])]
        least = min(1_000_000, 1_000_000 * k // n + r.choice([-1, 0, 0, 1, 1]))
    watersheds = [(r.choice([1, 2, 3, 4, 5, 10**9]), o) for o in made] + apart
    return dict(tehsils=tehsils, asked=tuple(spelled(r, n) for n in names), watersheds=watersheds,
                meet=r.choice(['share', 'share', 'touch']), least=least)


def case_features(r, small):
    g = Grid(r)
    made = g.outlines(r.choice([0, 1, 2, 3, 4, 5]))
    features = []
    for _ in range(r.randint(1, 3)):
        form = r.choice(['point', 'point', 'point', 'outline', 'outline', 'box', 'box', 'two corners', 'nothing'])
        features.append(g.point(made) if form == 'point' else g.outline() if form == 'outline' else [[g.some_box()]] if form == 'box'
                        else [[[g.some(), g.some()]]] if form == 'two corners' else r.choice([NO, [], [[]], [[[]]]]))
    if not small and r.random() < 0.2:
        first, second = narrow(r, g)
        features.append(first)
        made.append(second)
    if not small and r.random() < 0.2:
        west, middle, east = ([[g.box(*b)]] for b in ((0, 0, 3, 8), (3, 0, 5, 8), (5, 0, 8, 8)))
        made = r.sample([west, middle, east], r.choice([2, 3]))
        features.append([[g.box(1, 2, 7, 5)]])
    numbers = r.sample([1, 2, 3, 4, 5, 6, 7, 10**9], len(made))
    if len(made) > 1 and r.random() < 0.2:
        numbers[-1] = numbers[0]
    return dict(watersheds=list(zip(numbers, made)), features=features, pick=r.choice(['largest', 'first']))


def case_works(r, small):
    g = Grid(r)
    area = g.outlines(r.choice([0, 1, 2, 3, 4]))
    if area and r.random() < 0.2:
        area.append(area[0])
    works = [NO if r.random() < 0.15 else g.point(area) for _ in range(r.randint(0, 6))]
    if works and r.random() < 0.2:
        works.append(works[0])
    return dict(area=area, works=works)


def case_facilities(r, small):
    g = Grid(r)
    made = g.outlines(r.choice([0, 1, 2, 3, 4, 5, 6]))
    villages = [(r.choice([1, 2, 3, 4, 5, 10**9, NO, NO, 0, -1, -10**9]), o) for o in made]
    facilities = [(r.choice([1, 2, 3, 4, 5, 6, 10**12]), NO if r.random() < 0.15 else g.point(made),
                   some_text(r, r.choice(NAMES))) for _ in range(r.randint(0, 6))]
    return dict(villages=villages, facilities=facilities)


def case_point(r, small):
    g = Grid(r)
    outline = r.choice(g.tiles()) if r.random() < 0.1 else g.outline()
    if not small and r.random() < 0.2:        # equal pieces, in one part or in two
        a = r.randint(1, 3)
        outline = [[g.box(0, 0, 8, 8), g.box(a, r.randint(1, 4), 8 - a, r.randint(5, 7))]]
        if r.random() < 0.6:
            outline += [[g.box(r.choice([0, 5]), 0, r.choice([5, 5, 8]), r.randint(1, 8))] for _ in range(2)]
        if r.random() < 0.3:                  # two rings side by side: two pieces with one end in common
            tags['point: two pieces that meet'] += 1
            a = r.randint(1, 7)
            outline.insert(0, [g.box(0, 0, a, 8), g.box(a, 0, 8, r.randint(5, 8))])
    return dict(outline=outline)


def limit_units(d):
    """The most units to the north whose distance is given as d metres."""
    return floor(Fraction(2 * d + 1, 2) / one.Q * 180 * D / PI)


def case_nearest(r, small):
    K = r.choice([1, 1, 2, 2, 3, 4])
    x, y = r.choice([(0, 0), (77 * D, 28 * D), (180 * D, 0), (-180 * D, -60 * D), (0, 60 * D), (r.randint(-180 * D, 180 * D), r.randint(-60 * D, 60 * D))])
    places = [(x, y)] + [NO] * (r.random() < 0.2) + [(r.randint(60 * D, 80 * D), r.randint(8 * D, 35 * D))] * (r.random() < 0.2)
    r.shuffle(places)
    positions = []
    for _ in range(r.randint(0, 4)):
        form = r.choice(['limit', 'limit', 'mirror', 'east or north', 'opposite', 'same', 'the same twice', 'date line', 'anywhere', 'near', NO])
        tags[f'nearest: a facility, {form}'] += 1
        south = -1 if y > 0 else 1
        if form == 'limit':
            d = r.choice([0, 0, 1, 2, 9, 1_000, 11_119, r.randint(0, 6_000_000)])
            for step in r.sample([0, 1, 2], r.choice([1, 2])):
                positions.append((x, y + south * (limit_units(d) + step)))
        elif form == 'mirror':
            a = r.randint(1, 10**14)
            positions += [((x + s * a + 180 * D) % (360 * D) - 180 * D, y) for s in (1, -1)]
        elif form == 'east or north':
            a = r.randint(10**12, 10**14)
            positions += [((x + a * r.randint(100, 115) // 100 + 180 * D) % (360 * D) - 180 * D, y), (x, y + south * a)]
        elif form == 'opposite':
            positions.append((x - 180 * D if x > 0 else x + 180 * D, r.choice([-y, y])))
        elif form == 'date line':
            positions += [(180 * D, y), (-180 * D, y)]
        elif form == 'near':
            positions.append((min(180 * D, max(-180 * D, x + r.randint(-10**11, 10**11))), y + south * r.randint(0, 10**11)))
        elif form == 'anywhere':
            positions.append((r.randint(-180 * D, 180 * D), r.randint(-60 * D, 60 * D)))
        else:
            positions += [NO] if form is NO else [(x, y)] * (1 + (form == 'the same twice'))
    r.shuffle(positions)
    mostly = r.randint(1, K)
    facilities = [(mostly if r.random() < 0.7 else r.randint(1, K), p) for p in positions]
    if not small and r.random() < 0.01:
        K = 1_000
        facilities.append((1_000, (x, y)))
        tags['nearest: 1,000 classes'] += 1
    return dict(places=places, K=K, facilities=facilities)


def case_groups(r, small):
    K = r.choice([1, 2, 3, 4, 5, 6])
    distances = [r.choice([NO, 0, 1, 1_000, 1_000, 3_000, one.FARTHEST]) for _ in range(K)]
    groups = [r.sample(range(1, K + 1), r.randint(0, K)) for _ in range(r.randint(0, 4))]
    if not small and r.random() < 0.01:
        K, distances, groups = 1_000, [NO] * 999 + [7], [[1_000, 1]] * 1_000
        tags['groups: 1,000 classes and 1,000 groups'] += 1
    return dict(K=K, distances=distances, groups=groups, take=r.choice(['far', 'near']), gaps=r.choice(['strict', 'skip']))


# ================================================================ rule 2

def some_layer(r, keys, *fields):
    """fields: a function for each that gives a known value. A field can be M, two lines can have one key,
    and they can differ."""
    luck = r.random()
    if luck < 0.07:
        return None
    if luck < 0.11:
        return []
    gaps = r.choice([0, 0.1, 0.3])
    lines = []
    for key in keys:
        form = r.choice(['no line', 'one', 'one', 'one', 'one', 'one', 'equal', 'differ', 'M in one'])
        values = tuple(M if r.random() < gaps else f() for f in fields)
        lines += [(key, values)] * (form != 'no line')
        if form not in ('no line', 'one'):
            if form != 'equal' and fields:
                i = r.randrange(len(fields))
                values = values[:i] + (M if form == 'M in one' else fields[i](),) + values[i + 1:]
            lines.append((key, values))
    r.shuffle(lines)
    return lines


def two_reasons(r, records, key, fields, i, j, values):
    """Two more lines, in which field i is blank and field j differs. No other line has the key."""
    if records is None or r.random() > 0.15:
        return records
    tags['two cells that are missing for two reasons'] += 1
    lines = [[1] * fields, [1] * fields]
    for line, value in zip(lines, values):
        line[i], line[j] = M, value
    return [line for line in records if line[0] != key] + [(key, tuple(line)) for line in lines]


def some_villages(r, most):
    return [r.choice([1, 1, 2, 2, 3, 4, 5, 6, 10**9, M, 0, -5, -10**9]) for _ in range(r.randint(0, most))]


def case_rows(r, small):
    F = r.choice([0, 1, 1, 2, 3])
    records = some_layer(r, [1, 2, 3, 4, 10**9, 77], *[lambda: r.choice([0, 1, 7, -10**18, 10**18, M + 1])] * F)
    rows = some_villages(r, 7)
    if not small and r.random() < 0.03:
        rows = [r.choice([1, 2, 3, *range(100, 125)]) for _ in range(128)]     # so 1,000,000 / 128 is not whole
        tags['rows: 128 rows'] += 1
    return dict(rows=rows, F=F, records=records)


def case_animals(r, small):
    return dict(records=some_layer(r, [1, 2, 10**9], *[lambda: r.choice([0, 0, 1, 12, 10**7])] * 10),
                village=r.choice([1, 1, 2, 10**9]), quiet=r.choice([0, 1]))


def case_numbers(r, small):
    top = one.MILLION**3
    lo, hi = r.choice([(0, 'none'), (0, 10**15), (0, 1), (5, 5), ('none', 0), ('none', 'none'), (-top, top), (M, M + 2), (-3, 3)])
    pool = [v for v in (0, 1, M, -top, top, *(x + s for x in (lo, hi) if x != 'none' for s in (-1, 0, 0, 0, 1))) if -top <= v <= top]
    column = None if r.random() < 0.06 else [r.choice([*pool, NO] + ['N'] * (r.random() < 0.5)) for _ in range(r.randint(0, 6))]
    return dict(column=column, lo=lo, hi=hi)


def case_names(r, small):
    pool = [*NAMES, 'high', 'medium', 'low', 'no', 'data', 'no data x', 'nodata']
    allowed = r.sample(pool, r.randint(1, 5))
    if not small and r.random() < 0.02:
        allowed += [f'{i} kinds' for i in range(100 - len(allowed))]
        tags['names: 100 allowed'] += 1
    column = None if r.random() < 0.06 else [
        r.choice([some_text(r, r.choice(allowed)), some_text(r, r.choice(allowed)), spelled(r, 'no data'), spelled(r, r.choice(pool)), r.choice(NOTHING)])
        for _ in range(r.randint(0, 6))]
    return dict(column=column, allowed=[spelled(r, name) for name in allowed])


def case_groups_of_rows(r, small):
    records = some_layer(r, [1, 2, 3, 4, 5, 10**9], lambda: r.choice([0, 1, 10, 10**8]), lambda: r.choice([0, 1, 2, 5, 999_999, 1_000_000]),
                         lambda: r.choice([0, 0, 1, 1, 2, 10**8]), lambda: r.randint(1, 3))
    records = two_reasons(r, records, 1, 4, *r.sample([1, 2], 2), (0, 1))
    groups = r.sample([1, 2, 7, 10**9, M, M], r.choice([1, 2, 3]))
    return dict(rows=[(v, r.choice(groups)) for v in some_villages(r, 8)], records=records, repeat=r.choice(['once', 'each']),
                gaps=r.choice(['skip', 'skip', 'strict']), weigh=r.choice(['equal', 'people']))


def case_large(r, small):
    top = two.LARGEST_AREA
    least = r.choice([0, 5, 40_000_000_000, 40_000_000_000, top - 1, top])
    def area():  # noqa: E306
        return min(top, max(0, r.choice([least, least, least + 1, least + 1, least - 1, 0, top])))
    W = r.randint(1, 5)
    areas = some_layer(r, [1, 2, 3, 4, 5, 6, 10**9], area, area)
    if areas and r.random() < 0.3:            # own is missing in all of 1 to W, or in all but beyond W
        areas = [(key, (M if key <= W else values[0], values[1])) for key, values in areas]
    areas = two_reasons(r, areas, 1, 2, *r.sample([0, 1], 2), (0, top))
    return dict(W=W, areas=areas, terrain=some_layer(r, [1, 2, 3, 4, 5, 6], lambda: r.randint(0, 3)),
                from_=r.choice(['own', 'shape', 'each', 'column']), least=least)


def case_heights(r, small):
    pool = r.choice([[-100_000, 1_000_000, 0], [0, 1, -1], [70_025, 70_075, 71_050], [5, -5, 4]])
    gaps = r.choice([0, 0.2, 0.2, 1])
    pixels = None if r.random() < 0.06 else [M if r.random() < gaps else r.choice(pool) for _ in range(r.choice([0, 1, 2, 3, 4, 4, 4, 8, 16, 20]))]
    return dict(pixels=pixels, gaps=r.choice(['skip', 'strict']))


# ================================================================ faults

def fault(text):
    def named(f):
        f.__doc__ = text
        return f
    return named


def setting(name, *values):
    """A fault: another value for one argument."""
    @fault(f'{name} is wrong')
    def change(r, case):
        case[name] = r.choice(values)
    return change


def add(r, case, name, line):
    lines = list(case[name] or [])
    lines.insert(r.randint(0, len(lines)), line)
    case[name] = lines


def adding(name, text, *makers):
    """A fault: one more line, at any place of a list. makers: functions of (r, case)."""
    @fault(f'{name}: {text}')
    def change(r, case):
        add(r, case, name, r.choice(makers)(r, case))
    return change


def too_long(name, line):
    """A fault: a list with one line more than allowed. `line` is a good line, for an empty list."""
    @fault(f'{name}: one line too many')
    def change(r, case):
        if not case[name]:
            case[name] = [line(r, case)]
        limits = case.setdefault('limits', {})
        which = 'heights' if name == 'pixels' else 'lines'
        limits[which] = min(limits.get(which, 10**9), len(case[name]) - 1)
    return change


def too_large(name, line):
    """A fault: parts, rings and corners together are one more than allowed."""
    @fault(f'{name}: shapes too large')
    def change(r, case):
        case[name] = list(case[name]) + [line(r, case)]
        case.setdefault('limits', {})['shapes'] = r.choice([5, shapes_in(case) - 1])
    return change


def shapes_in(case):
    """Parts, rings and corners of all outlines of a case."""
    outlines = [line[-1] for name in ('tehsils', 'watersheds', 'villages') for line in case.get(name, [])]
    outlines += [f for f in case.get('features', []) if f is not NO and not one.is_position(f)]
    outlines += [*case.get('area', []), *([case['outline']] if 'outline' in case else [])]
    return sum(1 for o in outlines for _ in o) + sum(1 for o in outlines for p in o for _ in p) + sum(len(ring) for o in outlines for p in o for ring in p)


ONE_BOX = [[[(0, 0), (1, 0), (1, 1), (0, 1)]]]


def beyond(r, case=None):
    s = r.choice([1, -1])
    return r.choice([(s * (180 * D + 1), 0), (0, s * (60 * D + 1)), (s * (180 * D + 1), s * (60 * D + 1))])


def bad_shape(r, case=None):
    corner = beyond(r)
    return r.choice([[[[corner]]], ONE_BOX + [[ONE_BOX[0][0], [(0, 0), corner]]]])


def row_of_f(r, case, bad=None):
    F = len(case['records'][0][1]) if case['records'] else case['F']
    F = F if type(F) is int and 0 <= F <= 1000 else 0
    return (5,) * F if bad is None or not F else (5,) * (F - 1) + (bad,)


LONG = ('a' * 1001, ' ' * 1001, '\u0915' * 1001)
WRONG = ('', 'none', 'Skip', 'both')
HALF = Fraction(3, 2)
BAD_KEYS = (0, -1, M, 10**9 + 1, HALF)


def bad_layer(name, *fields):
    """Faults of a layer. fields: (a good value, bad values)."""
    good = tuple(g for g, _ in fields)
    faults = [adding(name, 'a key out of range', lambda r, c: (r.choice(BAD_KEYS), good))]
    for i, (_, bad) in enumerate(fields):
        faults.append(adding(name, f'field {i + 1} out of range',
                             lambda r, c, i=i, bad=bad: (r.choice([1, 10**9, 88]), good[:i] + (r.choice(bad),) + good[i + 1:])))
    return faults


BAD_VILLAGE = (10**9 + 1, -10**9 - 1, HALF)
FAULTS = {
    '1.3 tehsil': {
        'Argument': [setting('meet', *WRONG), setting('least', -1, 1_000_001), setting('asked', *[('bb', 'bb', t) for t in (*NOTHING, ' ' * 1001)], ('bb', NO, 'bb'), ('bb', '-', 'bb'))],
        'Size': [too_long('tehsils', lambda r, c: ('a', 'b', 'c', [])), too_long('watersheds', lambda r, c: (1, [])),
                 too_large('watersheds', lambda r, c: (1, ONE_BOX)), too_large('tehsils', lambda r, c: ('a', 'b', NO, ONE_BOX)),
                 adding('tehsils', 'a long text', lambda r, c: tuple(r.sample([r.choice(LONG), NO, 'b'], 3)) + ([],)),
                 fault('asked: a long text')(lambda r, c: c.update(asked=(r.choice(['a', '\u0915']) * 1001, *c['asked'][1:])))],
        'Range': [adding('watersheds', 'a number out of range', lambda r, c: (r.choice([0, -1, 10**9 + 1]), [])),
                  adding('watersheds', 'a corner out of range', lambda r, c: (1, bad_shape(r))),
                  adding('tehsils', 'a corner out of range', lambda r, c: (NO, 'b', 'c', bad_shape(r)))]},
    '1.4 features': {
        'Argument': [setting('pick', *WRONG)],
        'Size': [too_long('watersheds', lambda r, c: (1, [])), too_long('features', lambda r, c: NO),
                 too_large('watersheds', lambda r, c: (1, ONE_BOX)), too_large('features', lambda r, c: ONE_BOX)],
        'Range': [adding('watersheds', 'a number out of range', lambda r, c: (r.choice([0, -1, 10**9 + 1]), [])),
                  adding('watersheds', 'a corner out of range', lambda r, c: (1, bad_shape(r))),
                  adding('features', 'a position out of range', beyond), adding('features', 'a corner out of range', bad_shape)]},
    '1.5 works': {
        'Size': [too_long('area', lambda r, c: []), too_long('works', lambda r, c: NO), too_large('area', lambda r, c: ONE_BOX)],
        'Range': [adding('area', 'a corner out of range', bad_shape), adding('works', 'a position out of range', beyond)]},
    '1.6 facilities': {
        'Size': [too_long('villages', lambda r, c: (1, [])), too_long('facilities', lambda r, c: (1, NO, NO)),
                 too_large('villages', lambda r, c: (NO, ONE_BOX)), adding('facilities', 'a long name', lambda r, c: (1, NO, r.choice(LONG)))],
        'Range': [adding('villages', 'a number out of range', lambda r, c: (r.choice([10**9 + 1, -10**9 - 1]), [])),
                  adding('villages', 'a corner out of range', lambda r, c: (NO, bad_shape(r))),
                  adding('facilities', 'a number out of range', lambda r, c: (r.choice([0, -1, 10**12 + 1]), NO, NO)),
                  adding('facilities', 'a position out of range', lambda r, c: (r.choice([1, *(line[0] for line in c['facilities'])]), beyond(r), 'f'))]},
    '1.7 point': {
        'Size': [too_large('outline', lambda r, c: ONE_BOX[0])],
        'Range': [adding('outline', 'a corner out of range', lambda r, c: bad_shape(r)[-1])]},
    '1.8 nearest': {
        'Argument': [setting('K', 0, -1, 1_001)],
        'Size': [too_long('places', lambda r, c: NO), too_long('facilities', lambda r, c: (1, NO))],
        'Range': [adding('places', 'a position out of range', beyond), adding('facilities', 'a position out of range', lambda r, c: (1, beyond(r))),
                  adding('facilities', 'a class out of range', lambda r, c: (r.choice([0, -1, max(c['K'], 0) + 1]), NO))]},
    '1.9 groups': {
        'Argument': [setting('K', 0, 1_001), setting('take', *WRONG), setting('gaps', *WRONG)],
        'Size': [adding('distances', 'one too many', lambda r, c: r.choice([NO, 5])), adding('groups', 'a class twice', lambda r, c: r.choice([[1, 1], [2, 1, 2], [0, 0]])),
                 fault('groups: more than 1,000')(lambda r, c: c.update(groups=c['groups'] + [[1]] * 1001))],
        'Range': [adding('groups', 'a class out of range', lambda r, c: [r.choice([0, -1, max(c['K'], 0) + 1])]),
                  fault('distances: out of range')(lambda r, c: c.update(distances=[r.choice([-1, one.FARTHEST + 1])] + c['distances'][1:]))]},
    '2.3 rows': {
        'Argument': [setting('F', -1, 1_001, HALF)],
        'Size': [too_long('rows', lambda r, c: M), too_long('records', lambda r, c: (1, row_of_f(r, c))),
                 adding('records', 'a line with another number of fields', lambda r, c: (1, row_of_f(r, c) + (5,)))],
        'Range': [adding('rows', 'a number out of range', lambda r, c: r.choice(BAD_VILLAGE)),
                  adding('records', 'a key out of range', lambda r, c: (r.choice(BAD_KEYS), row_of_f(r, c))),
                  fault('records: a value out of range')(lambda r, c: add(r, c, 'records', (77, row_of_f(r, c, r.choice([10**18 + 1, -10**18 - 1, HALF]))))
                                                       if row_of_f(r, c) else add(r, c, 'rows', 10**9 + 1))]},
    '2.4 animals': {
        'Argument': [setting('village', 0, M, 10**9 + 1, HALF), setting('quiet', 2, -1, HALF)],
        'Size': [too_long('records', lambda r, c: (1, (0,) * 10))],
        'Range': bad_layer('records', *[(3, (-1, 10**7 + 1, HALF))] * 10)},
    '2.5 numbers': {
        'Argument': [setting('lo', 10**18 + 1, -10**18 - 1, HALF), setting('hi', 10**18 + 1, -10**18 - 1, HALF),
                     fault('lo is above hi')(lambda r, c: c.update(lo=2, hi=1, column=r.choice([None, c['column'], c['column']])))],
        'Size': [too_long('column', lambda r, c: NO)],
        'Range': [adding('column', 'an entry out of range', lambda r, c: r.choice([10**18 + 1, -10**18 - 1, HALF]))]},
    '2.5 names': {
        'Argument': [setting('allowed', [], ['a', 'A '], ['b', '--'], [' ' * 1001], ['No_Data'], [NO], [f'n{i}' for i in range(101)])],
        'Size': [too_long('column', lambda r, c: NO), adding('column', 'a long text', lambda r, c: r.choice(LONG)),
                 fault('allowed: a long name')(lambda r, c: c.update(allowed=c['allowed'] + ['a' * 1001]) if c['allowed'] else add(r, c, 'column', 'a' * 1001))]},
    '2.6 groups': {
        'Argument': [setting('repeat', *WRONG), setting('gaps', *WRONG), setting('weigh', *WRONG)],
        'Size': [too_long('rows', lambda r, c: (1, 1)), too_long('records', lambda r, c: (1, (1, 1, 1, 1)))],
        'Range': [adding('rows', 'a number out of range', lambda r, c: (r.choice(BAD_VILLAGE), 1)),
                  adding('rows', 'a group out of range', lambda r, c: (1, r.choice([0, -1, 10**9 + 1, HALF]))),
                  *bad_layer('records', (1, (-1, 10**8 + 1)), (1, (-1, 1_000_001)), (1, (-1, 10**8 + 1)), (1, (0, 4, HALF)))]},
    '2.7 large': {
        'Argument': [setting('W', 0, 100_001, HALF), setting('from_', *WRONG), setting('least', -1, 10**14 + 1, HALF)],
        'Size': [too_long('areas', lambda r, c: (1, (1, 1))), too_long('terrain', lambda r, c: (1, (1,)))],
        'Range': [*bad_layer('areas', (1, (-1, 10**14 + 1)), (1, (-1, 10**14 + 1, HALF))), *bad_layer('terrain', (1, (-1, 4)))]},
    '2.8 heights': {
        'Argument': [setting('gaps', *WRONG)],
        'Size': [too_long('pixels', lambda r, c: M)],
        'Range': [adding('pixels', 'a height out of range', lambda r, c: r.choice([-100_001, 1_000_001, HALF]))]},
}

# ================================================================ the cases

# name, maker, answer, the lists whose lines are limited, and for arguments other values that are tried
KINDS = [
    ('1.3 tehsil', case_tehsil, one.watersheds_of_tehsil, ('tehsils', 'watersheds'), dict(
        asked=[('zz', 'zz', 'zz')], meet=['share', 'touch'], least=[0, 500_000, 1_000_000])),
    ('1.4 features', case_features, one.watershed_of_features, ('watersheds', 'features'), dict(pick=['largest', 'first'])),
    ('1.5 works', case_works, one.works_in_area, ('area', 'works'), {}),
    ('1.6 facilities', case_facilities, one.facilities_in_villages, ('villages', 'facilities'), {}),
    ('1.7 point', case_point, one.point_of_village, (), {}),
    ('1.8 nearest', case_nearest, one.nearest_facilities, ('places', 'facilities'), dict(K=[5])),
    ('1.9 groups', case_groups, one.group_distances, (), dict(take=['far', 'near'], gaps=['strict', 'skip'])),
    ('2.3 rows', case_rows, two.records_of_rows, ('rows', 'records'), {}),
    ('2.4 animals', case_animals, two.animals_of_village, ('records',), dict(village=[1, 2, 10**9], quiet=[0, 1])),
    ('2.5 numbers', case_numbers, two.numbers_allowed, ('column',), dict(lo=['none', -10**18], hi=['none', 10**18])),
    ('2.5 names', case_names, two.names_allowed, ('column',), dict(allowed=[['bb'], ['high']])),
    ('2.6 groups', case_groups_of_rows, two.summary_of_groups, ('rows', 'records'), dict(
        repeat=['once', 'each'], gaps=['skip', 'strict'], weigh=['equal', 'people'])),
    ('2.7 large', case_large, two.large_watersheds, ('areas', 'terrain'), dict(
        W=[1, 6], from_=['own', 'shape', 'each', 'column'], least=[0, 10**14])),
    ('2.8 heights', case_heights, two.heights_of_watershed, ('pixels',), dict(gaps=['skip', 'strict']))]
MAKERS = {kind: maker for kind, maker, *_ in KINDS}


def good_case(kind, r, small=False):
    """A case that is not refused. A small one has no narrow or long parts."""
    return MAKERS[kind](r, small)


def subsets(kind):
    reasons = list(FAULTS[kind])
    return [set_ for n in range(1, len(reasons) + 1) for set_ in combinations(reasons, n)]


def spoil(r, kind, case, reasons):
    """One fault for each of the reasons. A wrong argument comes first, as it takes the place of the good
    one. The others add something, so none of them takes another back."""
    for reason in sorted(r.sample(reasons, len(reasons)), key=lambda reason: reason != 'Argument'):
        chosen = r.choice(FAULTS[kind][reason])
        tags[f'{kind}: {reason}, {chosen.__doc__}'] += 1
        chosen(r, case)
    tags[f'{kind}: ' + ' and '.join(reasons)] += 1


def at_the_limits(kind, case, lists):
    """Limits that the case just does not pass."""
    tags[f'{kind}: exactly at a lowered limit'] += 1
    longest = max((len(case[name] or []) for name in lists), default=0)
    case['limits'] = {'heights' if kind == '2.8 heights' else 'lines': longest} if lists else {}
    if kind in ('1.3 tehsil', '1.4 features', '1.5 works', '1.6 facilities', '1.7 point'):
        case['limits']['shapes'] = shapes_in(case)


def planned(seed, count):
    """Gives (kind, case, the reasons that hold in it)."""
    for number in range(count):
        for i, (kind, _, _, lists, _) in enumerate(KINDS):
            r = random.Random(f'{seed} {number} {i}')               # no kind changes another
            reasons = ()
            case = good_case(kind, r)
            if number % 5 == 4:
                reasons = subsets(kind)[number // 5 % len(subsets(kind))]
                case = good_case(kind, r, small=True)
                spoil(r, kind, case, reasons)
            elif number % 40 == 0 and (lists or kind == '1.7 point'):
                at_the_limits(kind, case, lists)
            yield kind, case, reasons


ANSWERS = {kind: answer for kind, _, answer, _, _ in KINDS}


def answer_of(kind, case):
    try:
        return ANSWERS[kind](**case)
    except one.Refused as e:
        return {'refused': str(e)}


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    for kind, case, _ in planned(seed, count):
        yield kind, case, answer_of(kind, case)


def results(kind, got):
    """The values of the answer that are worth a count."""
    if kind == '1.3 tehsil':
        return [f"{min(got['found'], 2)} lines found", 'watersheds chosen' if got['chosen'] else 'no watershed chosen',
                *['a watershed without area'] * (got['without_area'] > 0), *['a line with a blank'] * (got['blank'] > 0)]
    if kind == '1.4 features':
        return [f'state {g[0]}, others {min(g[3], 2)}, share ' + ('M' if g[2] is NO else str(g[2]) if g[2] in (0, 10**6) else 'between') for g in got]
    if kind == '1.5 works':
        return [f'a work, {v}' for v in got['works']]
    if kind == '1.6 facilities':
        return [name for name in ('inside', 'in_two', 'repeats', 'without_place') if got[name]] + [f'title {p[2]}' for p in got['pairs']]
    if kind == '1.7 point':
        return ['M' if got is NO else 'a point']
    if kind == '1.8 nearest':
        return [f'state {c[0]}, tie {c[3]}' for place in got for c in place]
    if kind == '1.9 groups':
        return ['M' if g[0] is NO else 'a distance' for g in got]
    if kind == '2.3 rows':
        return [f'a row, state {row[0]}' for row in got['rows']] + [f'a value, reason {v[1]}' for row in got['rows'] for v in row[1]] + [
            f'coverage of {of}, reason {got["of_" + of][-1][1]}' for of in ('rows', 'villages')]
    if kind == '2.4 animals':
        return [f'reason {f[1]}' for f in got['figures']]
    if kind in ('2.5 numbers', '2.5 names'):
        return ['ok ' + ('M' if got['ok'][1] else str(got['ok'][0]))]
    if kind == '2.6 groups':
        return [f'{name}, reason {g[name][1]}' for g in got for name in ('animals', 'mean')] + ['group M' if g['group'] == M else 'a group' for g in got]
    if kind == '2.7 large':
        return [f'area, reason {w[0][1]}' for w in got] + ['flags ' + (f'M, reason {w[1][1]}' if w[1][1] else f'{w[1][0]} {w[2][0]}') for w in got]
    return [f"mean, reason {got['mean'][1]}"]


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    answered, refused, values = Counter(), Counter(), Counter()
    others = {kind: names for kind, *_, names in KINDS}
    matters = Counter({f'{kind}, {name}': 0 for kind, names in others.items() for name in names})
    unplanned = 0
    one.seen.clear()
    for kind, case, reasons in planned(seed, count):
        got = answer_of(kind, case)
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': got}, default=str) + '\n')
        reason = got.get('refused') if isinstance(got, dict) else None
        unplanned += reason != (reasons[0] if reasons else None)
        if reason:
            refused[kind, reason] += 1
            continue
        answered[kind] += 1
        before = one.seen.copy()              # the branches of these runs are not counted
        for name, tried in others[kind].items():
            again = [answer_of(kind, {**case, name: other}) for other in tried]
            matters[f'{kind}, {name}'] += any(a != got and not (isinstance(a, dict) and 'refused' in a) for a in again)
        one.seen.clear()
        one.seen.update(before)
        values.update(f'{kind}: {v}' for v in results(kind, got))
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
    for kind, faults in FAULTS.items():
        for reason, those in faults.items():
            for f in those:
                tags[f'{kind}: {reason}, {f.__doc__}'] += 0
        for reasons in subsets(kind):
            tags[f'{kind}: ' + ' and '.join(reasons)] += 0
    show('Branches, limits and ties', dict.fromkeys(re.findall(r"note\('([^']+)'", text)), one.seen)
    show('Special inputs, faults, and reasons in one input', sorted(tags), tags)
    show('Answered', [kind for kind, *_ in KINDS], answered)
    show('Refused', [(kind, reason) for kind in FAULTS for reason in FAULTS[kind]], refused)
    show('Another value of the argument gives another answer', list(matters), matters)
    show('Answers', sorted(values), values)
    print(f'{never} names of these lists are not reached')
    print(f'{unplanned} cases have another reason, or none, than was planned')


if __name__ == '__main__':
    main()
