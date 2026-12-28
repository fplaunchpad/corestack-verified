"""Made-up inputs for rule_1.py and rule_2.py, with counts of what they reach.

    made_up.py SEED [COUNT] [FILE]

COUNT is the number of cases of each kind. FILE gets one line of JSON for each case: the kind,
the arguments by name, and the answer or {"refused": reason, "place": place or null}. A fraction
is a text, "a/b", and a list that only claims its length is {"claimed length": n}. The same seed
gives the same cases.
"""
import json
import random
import re
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import rule_1 as one
import rule_2 as two

D = one.DEGREE
BIG = 'largest numbers'
tags = Counter()          # what the makers themselves count


class Claimed(list):
    """A list that says it has `claims` entries, for lengths that are too large to make."""

    def __init__(self, claims, entries=()):
        super().__init__(entries)
        self.claims = claims

    def __len__(self):
        return self.claims


def for_json(v):
    if isinstance(v, Claimed):
        return {'claimed length': v.claims}
    if isinstance(v, (list, tuple)):
        return [for_json(w) for w in v]
    return {key: for_json(w) for key, w in v.items()} if isinstance(v, dict) else v


def spoil(r, case, faults, share=0.25):
    """With some luck, one fault that the words refuse, or two in one input."""
    if r.random() < share:
        fault = r.choice(faults)
        case.update(fault(case))
        if r.random() < 0.5:
            k = faults.index(fault)       # half of the time the next one, often the next reason too
            case.update(r.choice([faults[(k + 1) % len(faults)], r.choice(faults)])(case))
            tags['two faults in one input'] += 1
    return case


def with_one(r, values, v):
    """One value more, somewhere."""
    values = list(values)
    values.insert(r.randint(0, len(values)), v)
    return values


# ================================================================ rule 1

def ring_near(r, x1, y1, x2, y2, step):
    """A box, or any ring, with corners in steps between the limits."""
    x = lambda: x1 + step * r.randint(0, (x2 - x1) // step)  # noqa: E731
    y = lambda: y1 + step * r.randint(0, (y2 - y1) // step)  # noqa: E731
    form = r.choice(['box', 'box', 'box', 'any', 'any', 'short'])
    if form == 'box':
        (a, c), (b, d) = sorted([x(), x()]), sorted([y(), y()])
        ring = [(a, b), (c, b), (c, d), (a, d)]
        return ring if r.random() < 0.5 else ring[::-1]
    return [(x(), y()) for _ in range(r.randint(3, 6) if form == 'any' else r.randint(0, 2))]


def outline_near(r, *limits):
    return [[ring_near(r, *limits) for _ in range(r.choice([1, 1, 1, 2, 3]))]
            for _ in range(r.choice([1, 1, 1, 1, 2, 3, 0]))]


def bad_corner(r):
    return r.choice([(180 * D + 1, 0), (-180 * D - 1, 0), (0, 60 * D + 1), (0, -60 * D - 1)])


MANY = 10**8                              # with its part it is over the limit


def case_streams(r):
    form = r.random()
    if form < 0.05:
        tags['streams: ' + BIG] += 1
        west, south, step, n = -180 * D, -60 * D, 20 * D, 6
        kx = ky = 120_000_000
        area = r.choice([1, 10**17])
    elif form < 0.25:                     # so short that lengths are at a half
        west, south, step, n = r.randint(-170, 170) * D, r.randint(-50, 50) * D, r.choice([D // 2000, D // 10_000]), 8
        kx, ky = r.choice([(1, 1), (1, 2), (3, 4)])
        area = r.choice([1, 2, 7])
    else:
        west, south = r.randint(-170 * D, 170 * D), r.randint(-50 * D, 50 * D)
        step, n = r.choice([D // 1000, D // 997, 1]), 8
        kx, ky = r.randint(90_000_000, 120_000_000), r.randint(110_000_000, 112_000_000)
        area = r.choice([0, 1, 10**10, r.randint(1, 10**12)])
    limits = (west, south, west + n * step, south + n * step, step)
    outline = outline_near(r, *limits)
    if r.random() < 0.35:                 # so that lines of many orders have a length in it
        outline = [[[(west, south), (west + n * step, south), (west + n * step, south + n * step), (west, south + n * step)]]]

    def corner():
        known = one.corners_of(outline)
        if known and r.random() < 0.3:
            return r.choice(known)
        return tuple(low + step * r.randint(0, n) for low in (west, south))
    lines = [(r.choice([1, 2, 3, 11, r.randint(1, 11), 0, 12, -1, 10**6, -10**6]),
              [[corner() for _ in range(r.choice([0, 1, 2, 2, 3, 4]))] for _ in range(r.choice([0, 1, 1, 2]))])
             for _ in range(r.choice([0, 1, 2, 4, 6]))]
    if r.random() < 0.1:
        lines += lines[:1]
    case = dict(outline=outline, kx=kx, ky=ky, area=area, lines=lines, times=r.choice([1, 100]))
    return spoil(r, case, [
        lambda c: {r.choice(['kx', 'ky']): r.choice([0, -1, 120_000_001])}, lambda c: dict(area=r.choice([-1, 10**17 + 1])),
        lambda c: dict(outline=with_one(r, c['outline'], [[bad_corner(r)]])),
        lambda c: dict(lines=with_one(r, c['lines'], (1, [[bad_corner(r)]]))), lambda c: dict(times=r.choice([0, 2, 99, 101])),
        lambda c: dict(lines=with_one(r, c['lines'], (r.choice([10**6 + 1, -10**6 - 1]), []))),
        lambda c: dict(outline=with_one(r, c['outline'], [Claimed(MANY)])), lambda c: dict(lines=with_one(r, c['lines'], (1, [Claimed(MANY)])))])


def case_pixels(r):
    big = r.random() < 0.04
    if big:
        tags['pixels: ' + BIG] += 1
        west, south, side, n = -180 * D, -60 * D, D, 4
    else:
        side, n = r.choice([1, 2, 3, 10, 10, 10, 278_000_000_000]), r.randint(1, 5)
        west, south = r.randint(-170 * D, 170 * D), r.randint(-50 * D, 50 * D)
    step = r.choice([max(1, side // 2), max(1, side // 2), side, max(1, side // 5)])
    limits = (west, south, west + n * side, south + n * side, step)
    value = lambda: r.choice([None, 0, 1, 2, r.randint(-99, 99), 10**15, -10**15])  # noqa: E731
    outlines = [(outline_near(r, *limits), value()) for _ in range(r.choice([0, 1, 2, 2, 3, 4]))]
    if outlines and r.random() < 0.2:     # neighbours with a common side
        x = west + step * r.randint(1, max(1, n * side // step))
        y, e = south + n * side, max(x + side, west + n * side)
        outlines = [([[[(a, south), (b, south), (b, y), (a, y)]]], v) for a, b, v in ((west, x, 1), (x, e, 2))]
        r.shuffle(outlines)
    case = dict(outlines=outlines, side=side, edge=r.choice(['cut', 'whole']), take=r.choice(['centre', 'touched']))
    many = [[[(0, 0), (100_000 * side, 0), (0, 10_001 * side)]]]
    faults = [lambda c: dict(side=r.choice([0, -1, D + 1])), lambda c: dict(outlines=with_one(r, c['outlines'], ([[Claimed(MANY)]], 1))),
              lambda c: dict(outlines=with_one(r, c['outlines'], ([[[bad_corner(r)]]], 1))),
              lambda c: dict(outlines=with_one(r, c['outlines'], ([], r.choice([10**15 + 1, -10**15 - 1])))),
              lambda c: dict(outlines=[([[], [[]]], v) for _, v in c['outlines']])]
    if side <= 10:
        faults.append(lambda c: dict(outlines=[(many, 1)]))
    return spoil(r, case, faults)


WORDS = ['sand', 'Sandstone', 'shale', 'AND', 'of', 'in', 'with', 'or', 'to', 'lime', 'Limestone', 'granite', 'stone', '\u00c4lter']


def some_text(r):
    if r.random() < 0.1:
        return r.choice([None, '', ' - '])
    text = ''
    for _ in range(r.choice([1, 1, 2, 2, 3, 4])):
        w = r.choice(WORDS)
        text += r.choice([w, w, w.upper(), w.lower(), 'sand']) + r.choice([' ', ', ', '/', '\\', ' (', ') ', '&', '*', '-', ' - ', '.', '\u00a0'])
    return text if r.random() < 0.3 else text[:-1]


def some_factor(r):
    return r.choice([None, 0, 999, 1000, 1001, 1499, 1500, 1501, 10_000, r.randint(0, 10_000)])


def filled(r, n):
    """A text of n characters, mostly blanks."""
    return r.choice(['sand', '', 'Limestone']).ljust(n)


def case_rock(r):
    ages = ['Eocene', 'EOCENE', 'Jurassic', 'Upper Jurassic', None, 'middle to upper Eocene', 'sand']
    aquifers = [(some_text(r), some_text(r), r.choice(ages), some_factor(r)) for _ in range(r.choice([0, 1, 2, 3, 4, 5]))]
    if aquifers and r.random() < 0.3:     # one that fits as well
        aquifers.append((*r.choice(aquifers)[:3], some_factor(r)))
    numbers = list(range(1, len(aquifers) + 1))
    may = numbers if r.random() < 0.6 else [k for k in numbers if r.random() < 0.6]
    case = dict(rock=(some_text(r), some_text(r), r.choice(ages)), aquifers=aquifers, may=may, how=r.choice(['word', 'part']),
                skip=r.randint(0, 1), once=r.randint(0, 1))
    if r.random() < 0.05:                 # numbers that no aquifer has
        case['may'] = may + may[:1] + [r.choice([0, -1, 99, 10**6, -10**6])]
        tags['rock: a number without an aquifer'] += 1
    if r.random() < 0.02:
        k = r.randrange(3)
        case['rock'] = tuple(filled(r, 10_000) if j == k else t for j, t in enumerate(case['rock']))
        tags['rock: a text of 10,000'] += 1
    if r.random() < 0.003:
        case['may'] = [1] * 1_000_000
        tags['rock: 1,000,000 numbers'] += 1
    return spoil(r, case, [lambda c: dict(aquifers=[*c['aquifers'], ('sand', None, None, r.choice([-1, 10_001]))]),
                           lambda c: dict(may=with_one(r, c['may'], r.choice([10**6 + 1, -10**6 - 1]))),
                           lambda c: dict(may=Claimed(10**6 + 1)), lambda c: dict(aquifers=Claimed(10**6 + 1)),
                           lambda c: dict(rock=(filled(r, 10_001), None, None)),
                           lambda c: dict(aquifers=[*c['aquifers'], (None, filled(r, 10_001), None, 5)])])


def case_potential(r):
    big = r.random() < 0.05
    tags['potential: ' + BIG] += big
    lo = -10**15 if big else r.choice([0, -500, 7])
    width = 2 * 10**15 if big else r.choice([1000, 1000, 2000, 3, 0])
    exact = [lo, lo + width, lo + 334 * width // 1000, lo + 667 * width // 1000]
    density = lambda: r.choice([*exact, *(min(v + 1, 10**15) for v in exact), None, r.randint(lo, lo + width)])  # noqa: E731
    pixels = [(int(r.random() < 0.8), density(), r.choice([0, 0, 0, 1, None]), r.choice([1, 2, 3, 1, 2, 3, None]))
              for _ in range(r.choice([0, 1, 4, 8]))]
    if r.random() < 0.6:                  # so that the own limits are lo and hi
        pixels += [(1, lo, 0, r.randint(1, 3)), (1, lo + width, None, 1)]
    if r.random() < 0.4:                  # one outside the region that would set other limits
        pixels.append((0, max(lo - width, -10**15), 0, 1))
    return spoil(r, dict(pixels=pixels, limits=r.choice(['own', (lo, lo + width)])), [
        lambda c: dict(limits=(1, 0)), lambda c: dict(limits=r.choice([(10**15 + 1, 0), (-10**15 - 1, 0), (0, 10**15 + 1), (5, -10**15 - 1)])),
        lambda c: dict(pixels=with_one(r, c['pixels'], (r.randint(0, 1), r.choice([10**15 + 1, -10**15 - 1]), None, None))),
        lambda c: dict(pixels=Claimed(10**9 + 1))])


def case_clart(r):
    steepest = r.choice([F(0), F(1), F(313, 100)**2, F(1, 3), F(4, 25)])
    if r.random() < 0.05:
        steepest = F(242_000_000)
        tags['clart: ' + BIG] += 1
    tiny = F(1, 10**9)
    limits = [steepest * share for share in (F(1, 25), F(1, 16), F(9, 100))]
    square = lambda: r.choice([None, F(0), steepest, *limits, *limits, *(v + tiny for v in limits),  # noqa: E731
                               *(max(F(0), v - tiny) for v in limits), steepest * F(r.randint(0, 100), 100)])
    pixels = [(int(r.random() < 0.85), r.choice([1, 2, 3, 1, 2, 3, None]), square()) for _ in range(r.choice([0, 1, 5, 9]))]
    if r.random() < 0.7:
        pixels.append((1, r.choice([1, None]), steepest))
    if r.random() < 0.05:
        pixels.append((1, 3, F(1, 16 * 10**24)))
        tags['clart: the largest denominator'] += 1
    case = dict(pixels=pixels, gap=r.choice(['leave', 'fill']), top=r.choice(['own', 'own', 0, 4000, 10_000, 31_300, 1_000_000]))
    return spoil(r, case, [
        lambda c: dict(top=r.choice([-1, 1_000_001])), lambda c: dict(pixels=Claimed(10**9 + 1)),
        lambda c: dict(pixels=with_one(r, c['pixels'], (r.randint(0, 1), None, r.choice([
            F(-1, 10**9), 242_000_001, 242_000_000 + F(1, 10**9)])))),
        lambda c: dict(pixels=with_one(r, c['pixels'], (r.randint(0, 1), 1, F(1, 16 * 10**24 + 1))))])


def heights_near(r):
    H, W = r.choice([(1, 1), (1, 3), (3, 1), (2, 2), (3, 3), (3, 4), (2, 5)])
    form = r.random()
    if form < 0.1:
        tags['heights: ' + BIG] += 1
        values = [-100_000, 1_000_000]
    else:
        values = [0, 100, 200, 300] if form < 0.7 else [r.randint(-100_000, 1_000_000) for _ in range(6)]
    heights = [[None if r.random() < 0.12 else r.choice(values) for _ in range(W)] for _ in range(H)]
    size = lambda: r.choice([1000, 30_000, 30_000, 29_300, 1_000_000, r.randint(1000, 1_000_000)])  # noqa: E731
    same = size()
    east, south = ([same] * H if r.random() < 0.5 else [size() for _ in range(H)] for _ in range(2))
    return H, W, heights, east, south


def heights_faults(r, W):
    return [
        lambda c: {r.choice('HW'): r.choice([0, -1, 40_001])},
        lambda c: {r.choice(['east', 'south']): c['east'] + [1000]},
        lambda c: {r.choice(['east', 'south']): c['east'][:-1] + [r.choice([999, 1_000_001])]},
        lambda c: dict(heights=r.choice([c['heights'] + [[0] * W], c['heights'][:-1], c['heights'][:-1] + [[0] * (W + 1)]])),
        lambda c: dict(heights=c['heights'][:-1] + [[r.choice([-100_001, 1_000_001])] * W])]


def case_squares(r):
    H, W, heights, east, south = heights_near(r)
    if r.random() < 0.05:
        H, W, heights, east, south = 2, 2, [[10**6, -10**5], [-10**5, -10**5]], [1000] * 2, [1000] * 2
        tags['squares: the largest T'] += 1
    return spoil(r, dict(H=H, W=W, heights=heights, east=east, south=south), heights_faults(r, W), 0.2)


def case_yields(r):
    def text():
        t = r.choice(list(one.YIELDS))
        return r.choice([t, t, f' {t}  ', None])
    texts = [text() for _ in range(r.choice([0, 1, 3, 6]))]
    if r.random() < 0.02:
        texts = with_one(r, texts, r.choice([' ' * 10_000, 'Upto 2%'.rjust(10_000)]))
        tags['yields: a text of 10,000'] += 1
    if r.random() < 0.003:
        texts = [r.choice([None, '2-3%'])] * 1_000_000
        tags['yields: 1,000,000 texts'] += 1
    return spoil(r, dict(texts=texts, take=r.choice(['top', 'middle'])), [
        lambda c: dict(texts=with_one(r, c['texts'], r.choice(['2 - 3%', 'upto 2%', 'x', '6-8%', 'Upto 2 %', '\t', 'Upto 2%\t']))),
        lambda c: dict(texts=with_one(r, c['texts'], ' ' * 10_001)), lambda c: dict(texts=Claimed(10**6 + 1)),
        lambda c: dict(texts=with_one(r, c['texts'], r.choice(['y', 'not explored', '--', '8%'])))])


# ================================================================ rule 2

def case_aspect(r):
    H, W, heights, east, south = heights_near(r)
    if r.random() < 0.05:                 # just west of north
        H, W, heights, east, south = 2, 2, [[0, 1], [10**6, 10**6]], [1_000_000] * 2, [1000] * 2
    elif r.random() < 0.08:               # beside the half step between 0 and 1, by example 6 of the words
        X, Y = r.choice([(1, 114_591), (1, 114_592), (2, 229_183), (-1, 114_591), (-1, 114_592)])
        H, W, heights, east, south = 2, 2, [[0, -X], [Y, Y]], [1000] * 2, [1000] * 2
        tags['aspect: beside a half step'] += 1
    return spoil(r, dict(H=H, W=W, heights=heights, east=east, south=south), heights_faults(r, W), 0.2)


def some_weights(r, n):
    form = r.random()
    if form < 0.4:
        return [1] * n
    return [r.choice([1, 2, 3, 5] if form < 0.8 else [1, 10**12, r.randint(1, 10**12)]) for _ in range(n)]


def some_values(r, n):
    form = r.random()
    if form < 0.1:
        return [r.choice([10**13, -10**13, None, 0]) for _ in range(n)]
    if form < 0.4:                        # halves of the ten-thousandths
        return [r.choice([0, 50, 100, 150, -50, -100, 1, 99, 49, None]) for _ in range(n)]
    return [r.choice([None, 0, 1_000_000 * r.randint(-3, 9), r.randint(0, 10**7), r.randint(-10**13, 10**13)]) for _ in range(n)]


TOO_MANY = Claimed(10**9 + 1)


def add_pixel(r, case, name, v, w=1):
    """A pixel more, in `name` and in `weights`."""
    k = r.randint(0, len(case[name]))
    return {name: case[name][:k] + [v] + case[name][k:], 'weights': case['weights'][:k] + [w] + case['weights'][k:]}


def case_figures(r):
    n = r.choice([0, 1, 1, 2, 3, 4, 5, 9, 21])
    case = dict(values=some_values(r, n), weights=some_weights(r, n), zero=r.choice(['value', 'missing']),
                percents=[r.choice([0, 100, 50, 25, r.randint(0, 100)]) for _ in range(r.choice([0, 1, 4]))])
    if r.random() < 0.02:
        case['values'] = [None] * n
    return spoil(r, case, [lambda c: add_pixel(r, c, 'values', 1, r.choice([0, -1, 10**12 + 1])),
                           lambda c: add_pixel(r, c, 'values', r.choice([10**13 + 1, -10**13 - 1])),
                           lambda c: dict(percents=with_one(r, c['percents'], r.choice([-1, 101]))),
                           lambda c: dict(values=TOO_MANY, weights=TOO_MANY)])


def some_codes(r, n):
    return [r.choice([None, 0, 0, 1, 1, 2, 3, 4, 7, 9, r.randint(1, 13), r.choice([-10**6, 10**6])]) for _ in range(n)]


def case_class(r):
    n = r.choice([0, 1, 2, 4, 4, 8])
    case = dict(codes=some_codes(r, n), weights=some_weights(r, n), table=r.choice([[1, 2, 3], [0, 1, 2, 3], [5, 1], [], list(range(14))]),
                zero=r.choice(['value', 'missing']), listed=r.choice(['before', 'after']))
    return spoil(r, case, [lambda c: add_pixel(r, c, 'codes', 1, r.choice([0, 10**12 + 1])),
                           lambda c: add_pixel(r, c, 'codes', r.choice([10**6 + 1, -10**6 - 1])),
                           lambda c: dict(codes=TOO_MANY, weights=TOO_MANY)])


def too_many(r, case):
    return dict(maps={**case['maps'], r.choice(list(case['maps'])): TOO_MANY})


def case_soil(r):
    maps = {name: some_values(r, r.choice([0, 1, 3])) for name in two.SOIL_MEANS}
    maps.update((name, some_codes(r, r.choice([0, 1, 3, 6]))) for name in two.SOIL_CLASSES)
    if r.random() < 0.05:
        maps = {name: [] for name in maps}
        tags['soil: no pixel on all maps'] += 1

    def fault(c):
        name = r.choice(list(maps))
        return dict(maps={**c['maps'], name: with_one(r, c['maps'][name], two.largest_of(name) + 1)})
    return spoil(r, dict(maps=maps, drains=r.choice(list(two.DRAINAGE)), listed=r.choice(['before', 'after'])), [fault, lambda c: too_many(r, c)], 0.1)


def case_nutrients(r):
    maps = {name: some_values(r, r.choice([0, 1, 2, 5, 12])) for name in two.NUTRIENTS}

    def fault(c):
        name = r.choice(list(maps))
        return dict(maps={**c['maps'], name: with_one(r, c['maps'][name], -10**13 - 1)})
    return spoil(r, dict(maps=maps), [fault, lambda c: too_many(r, c)], 0.1)


def case_site(r):
    def pixels(make):
        n = r.choice([0, 1, 2, 4])
        return list(zip(make(r, n), some_weights(r, n)))

    def sectors(r, n):
        some = r.choice([[None, 'flat'], [None, 'flat', *range(8)], [0, 7, 1, 'flat'], [None]])
        return [r.choice(some) for _ in range(n)]

    def distances(r, n):
        return [r.choice([None, 0, 499, 500, 1500, r.randint(0, 10**9), 10**13]) for _ in range(n)]
    maps = {name: pixels(some_values) for name in two.SITE_MEANS + two.SOIL_MEANS}
    maps.update((name, pixels(some_codes)) for name in two.SOIL_CLASSES)
    maps['direction'] = pixels(sectors)
    maps.update((name, pixels(distances)) for name in two.DISTANCES)

    def fault(c, weight):
        name = r.choice([name for name in maps if name != 'direction' or weight != 1])
        pixel = (two.largest_of(name) + 1, 1) if weight == 1 else (None, weight)
        return dict(maps={**c['maps'], name: with_one(r, c['maps'][name], pixel)})
    return spoil(r, dict(maps=maps, drains=r.choice(list(two.DRAINAGE))), [lambda c: fault(c, 1), lambda c: fault(c, r.choice([0, 10**12 + 1])),
        lambda c: dict(maps={**c['maps'], 'direction': with_one(r, c['maps']['direction'], (r.choice([-1, 8]), 1))}), lambda c: too_many(r, c)])


def case_profile(r):
    variable = r.choice(['topsoil', 'subsoil', 'water', 'drainage', 'drainage', 'land', 'aspect'])
    names = {'topsoil': two.TOPSOIL.values(), 'subsoil': two.SUBSOIL.values(), 'water': map(str, two.WATER.values()),
             'drainage': two.DRAINED, 'land': two.LAND, 'aspect': two.ASPECT}[variable]
    names = list(names)
    pieces = [r.choice(['', ' ', '  ']) + r.choice(names) + r.choice(['', ' ']) for _ in range(r.choice([1, 1, 2, 3, 4]))]
    if r.random() < 0.4:
        pieces = with_one(r, pieces, r.choice(['', '  ']))
    if variable == 'land' and r.random() < 0.2:
        pieces = ['Snow and ice']
    if r.random() < 0.02:
        pieces[-1] = pieces[-1].ljust(10_000 - len(','.join(pieces[:-1])) - (len(pieces) > 1))
        tags['profile: a text of 10,000'] += len(','.join(pieces)) == 10_000
    return spoil(r, dict(variable=variable, text=','.join(pieces), drains=r.choice(list(two.DRAINAGE))), [
        lambda c: dict(variable=r.choice(['slope', 'Topsoil', ''])), lambda c: dict(text=c['text'].ljust(10_001)), lambda c: dict(text=r.choice(['', ' , ', ',,'])),
        lambda c: dict(text=','.join(with_one(r, c['text'].split(','), r.choice(['coarse', 'North-east', 'Clay  (heavy)', '1', 'x', 'Forest\t']))))])


# name, maker, answer, the reasons of the words, the arguments whose values are counted
KINDS = [
    ('1.2 streams', case_streams, one.streams, 'Long, Scale, Area, Corner, Times, Order', ('times',)),
    ('1.3 pixels', case_pixels, one.map_of_numbers, 'Long, Side, Corner, Value, Empty, Small, Large', ('edge', 'take')),
    ('1.4 rock', case_rock, one.class_of_rock, 'Long, May, Factor', ('how', 'skip', 'once')),
    ('1.5 potential', case_potential, one.potential, 'Long, Bounds, Limits, Density', ()),
    ('1.6 clart', case_clart, one.clart, 'Long, Top, Slope', ('gap',)),
    ('1.6 squares', case_squares, one.slope_squares, 'Size, Lists, Ground, Map, Height', ()),
    ('1.7 yields', case_yields, one.yields, 'Long, Text', ('take',)),
    ('2.2 aspect', case_aspect, two.directions, 'Size, Lists, Ground, Map, Height', ()),
    ('2.3 figures', case_figures, two.figures, 'Size, Weight, Value, Percent', ('zero',)),
    ('2.3 class', case_class, two.most_frequent, 'Size, Weight, Value', ('zero', 'listed')),
    ('2.4 soil', case_soil, two.soil, 'Size, Value', ('drains', 'listed')),
    ('2.5 nutrients', case_nutrients, two.nutrients, 'Size, Value', ()),
    ('2.6 site', case_site, two.site, 'Size, Weight, Value', ('drains',)),
    ('2.7 profile', case_profile, two.profile, 'Long, Variable, Empty, Name', ('drains',))]

CHOICES = {'times': (1, 100), 'edge': ('cut', 'whole'), 'take': ('centre', 'touched'), 'how': ('word', 'part'), 'skip': (0, 1), 'once': (0, 1),
           'gap': ('leave', 'fill'), 'zero': ('value', 'missing'), 'listed': ('before', 'after'), 'drains': ('from0', 'from1', 'turned')}
TWO_WAYS = {'1.7 yields, take': ('top', 'middle')}


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    r = random.Random(seed)
    for _ in range(count):
        for kind, make, answer, _, _ in KINDS:
            case = make(r)
            try:
                got = answer(**case)
            except one.Refused as e:
                got = {'refused': str(e), 'place': e.place}
            yield kind, case, got


def flat_list(v):
    return [w for u in v for w in flat_list(u)] if isinstance(v, list) else [v]


def results(kind, got):
    """The values of the answer that are worth a count."""
    if kind == '1.4 rock':
        return [f"class {got['rock_class']}", f"open {got['open']}"]
    if kind in ('1.5 potential', '1.6 clart'):
        return [f'class {v}' for v in got]
    if kind == '1.3 pixels':
        return ['missing' if v is None else 'a value' for v in flat_list(got['values'])]
    if kind == '2.2 aspect':
        return [f'{v}' if v in (None, 'flat') else f'sector {v[0]}, sure {v[2]}' for v in flat_list(got)]
    if kind == '2.4 soil':
        return [f'{name}: {got[name]}' for name in two.SOIL_CLASSES]
    if kind == '2.6 site':
        return [f"direction {got['direction']}"]
    return []


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    answered, refused, values, given = Counter(), Counter(), Counter(), Counter()
    counted = {kind: names for kind, _, _, _, names in KINDS}
    answers = {kind: answer for kind, _, answer, _, _ in KINDS}
    matters = Counter({f'{kind}, {name}': 0 for kind, names in counted.items() for name in names})
    for kind, case, got in cases(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': for_json(case), 'answer': got}, default=str) + '\n')
        if isinstance(got, dict) and 'refused' in got:
            refused[kind, got['refused']] += 1
            continue
        answered[kind] += 1
        for name in ('limits', 'top'):
            if name in case:
                values[f"{kind}, {name} = {'own' if case[name] == 'own' else 'given'}"] += 1
        before = one.seen.copy()          # the branches of these runs are not counted
        for name in counted[kind]:
            values[f'{kind}, {name} = {case[name]}'] += 1
            for other in TWO_WAYS.get(f'{kind}, {name}') or CHOICES[name]:
                try:
                    if answers[kind](**{**case, name: other}) != got:
                        matters[f'{kind}, {name}'] += 1
                        break
                except one.Refused:       # `cut` can leave no column
                    pass
        one.seen.clear()
        one.seen.update(before)
        given.update(f'{kind}, {v}' for v in results(kind, got))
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
    branches = [*re.findall(r"note\('([^']+)'", text), *(f'potential: product {k}' for k in (1, 2, 3, 4, 6, 9)),
                *(f'yields: {k} numbers' for k in (0, 1, 2)), *(f'aspect: {name}' for name in two.SECTORS)]
    show('Branches, limits and ties', dict.fromkeys(branches), one.seen)
    show('Large inputs, and two faults', sorted(tags), tags)
    show('Answered', [kind for kind, *_ in KINDS], answered)
    show('Refused', [(kind, why) for kind, _, _, reasons, _ in KINDS for why in reasons.split(', ') if why], refused)
    show('Values of the arguments', [f'{kind}, {name} = {v}' for kind, names in counted.items() for name in names
                                     for v in TWO_WAYS.get(f'{kind}, {name}') or CHOICES[name]]
         + [f'{name} = {v}' for name in ('1.5 potential, limits', '1.6 clart, top') for v in ('own', 'given')], values)
    show('Another value of the argument gives another answer', list(matters), matters)
    show('Answers', sorted(given), given)
    print(f'{never} names of these lists are not reached')


if __name__ == '__main__':
    main()
