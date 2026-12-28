"""Made-up inputs for rule_1.py and rule_2.py, with counts of what they reach.

    made_up.py SEED [COUNT] [FILE]

COUNT is the number of cases of each kind. FILE gets one line of JSON for each case: the kind,
the arguments by name, and the answer or {"refused": reason}. A fraction is a text, "a/b".
The same seed gives the same cases.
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

BIG = 'largest numbers'
tags = Counter()          # what the makers themselves count


def few(r, low, high):
    """A size that is small as often as not."""
    return r.choice([low, r.randint(low, high)])


def ring_near(r, x1, y1, x2, y2, step):
    """A box, a triangle, or any ring, with corners in steps between the limits."""
    x = lambda: x1 + step * r.randint(0, int((x2 - x1) / step))  # noqa: E731
    y = lambda: y1 + step * r.randint(0, int((y2 - y1) / step))  # noqa: E731
    form = r.choice(['box', 'box', 'box', 'any', 'any', 'short'])
    if form == 'box':
        (a, c), (b, d) = sorted([x(), x()]), sorted([y(), y()])
        ring = [(a, b), (c, b), (c, d), (a, d)]
        return ring if r.random() < 0.5 else ring[::-1]
    return [(x(), y()) for _ in range(r.randint(3, 6) if form == 'any' else r.randint(0, 2))]


def outline_near(r, *limits):
    return [[ring_near(r, *limits) for _ in range(r.choice([1, 1, 1, 2, 3]))]
            for _ in range(r.choice([1, 1, 1, 1, 2, 3, 0]))]


def spoil(r, case, faults, share=0.12):
    """With some luck, one fault that the words refuse, or two in one input."""
    if r.random() < share:
        case.update(r.choice(faults)(case))
        if r.random() < 0.3:
            try:
                case.update(r.choice(faults)(case))
                tags['two faults in one input'] += 1
            except IndexError:            # the first one left nothing to change
                pass
    return case


def with_one(values, k, v):
    values = list(values)
    if values:
        values[k % len(values)] = v
    return values


# ================================================================ rule 1

PLACE_FAULTS = [lambda c: dict(row=-1), lambda c: dict(col=-1), lambda c: dict(down=0),
                lambda c: dict(across=1001), lambda c: dict(row=4000 - c['down'] + 1),
                lambda c: dict(col=7200 - c['across'] + 1)]


def case_regions(r):
    down, across = r.randint(1, 5), r.randint(1, 5)
    if r.random() < 0.01:
        down, across = r.choice([(1, 1000), (1000, 1)])
        tags['regions: 1,000 rows or columns'] += 1
    # Rows from 2,800 on lie south of the pole, where no area can be.
    row = r.choice([0, 2800 - down, r.randint(700, 900), r.randint(700, 900)] + [4000 - down] * (r.random() < 0.1))
    col = r.choice([0, 7200 - across, r.randint(5000, 5200)])
    west, north = F(col, 20) - 180, 50 - F(row, 20)
    step = r.choice([F(1, 40), F(1, 40), F(1, 20), F(1, 77)])
    limits = (west, north - F(min(down, 6), 20), west + F(min(across, 6), 20), north, step)
    areas = [(outline_near(r, *limits), r.randint(0, 7)) for _ in range(r.randint(0, 4))]
    if r.random() < 0.6:
        areas += [([[[(west, north), (west + F(1, 20), north), (west + F(1, 20), north - F(1, 20)),
                      (west, north - F(1, 20))]]], r.randint(1, 7))]
        r.shuffle(areas)
    if r.random() < 0.3:                  # two single cells, to have equal distances
        areas = []
        for _ in range(r.randint(2, 3)):
            a, b = west + F(r.randrange(across), 20), north - F(r.randrange(down), 20)
            areas.append(([[[(a, b), (a, b - F(1, 20)), (a + F(1, 20), b - F(1, 20)),
                             (a + F(1, 20), b)]]], r.randint(1, 7)))
    case = dict(row=row, col=col, down=down, across=across,
                land=[int(r.random() < 0.85) for _ in range(down * across)], areas=areas,
                mainland=[outline_near(r, *limits) for _ in range(r.choice([0, 1, 1, 2]))])
    far = [[[(F(-18001, 100), F(0))]]]
    return spoil(r, case, PLACE_FAULTS + [
        lambda c: dict(land=c['land'][1:]), lambda c: dict(land=with_one(c['land'], 0, 2)),
        lambda c: dict(areas=c['areas'] + [([], 8)]), lambda c: dict(areas=c['areas'] + [([], -1)]),
        lambda c: dict(areas=c['areas'] + [(far, r.randint(0, 1))]),
        lambda c: dict(mainland=[[[[(F(0), F(9001, 100))]]]]), lambda c: dict(areas=[])], 0.2)


def case_onset(r):
    down, across = r.choice([(1, 1), (1, 1), (1, 3), (2, 2), (1, 13), (12, 1), (2, 12)])
    Y = r.choice([1, 2, 3, 4, 5])
    if r.random() < 0.01:
        Y, down, across = 120, 1, 1
        tags['onset: 120 years'] += 1
    n = down * across
    row = r.choice([r.randint(300, 820), r.randint(790, 805), r.randint(740, 760), 4000 - down, 0])
    table = list(one.SETTINGS)
    if r.random() < 0.3:
        table = [(r.choice([None, 1, 500, 2000]), r.randint(1, 40), r.randint(0, 60)) for _ in range(7)]
    big = r.random() < 0.03
    if big:
        table = [(1_000_000, 40, 60)] * 7
        tags['onset: ' + BIG] += 1
    region = [r.choice([0, 1, 2, 3, 4, 5, 6, 7, 4]) for _ in range(n)]
    india = [int(v > 0 and r.random() < 0.8) for v in region]
    limit = table[max(region[0], 1) - 1][0] or 500

    def kerala():
        first = r.choice([13, 14, 15, 20, 30, 40, 112, r.randint(14, 115)])
        length = r.choice([1, 2, 2, 5, 100])
        again = r.randint(20, 115)
        year = []
        for d in range(117):
            wet = first <= d < first + length or d in (again, again + 1)
            count = r.choice([6, 7, 12]) if wet else r.choice([0, 3, 5])
            day = [15_000] * count + [r.choice([14_999, 0, -1]) for _ in range(12 - count)]
            r.shuffle(day)
            year.append(day)
        return year

    def rain():
        start, length = r.choice([(r.randint(10, 116), r.choice([1, 2, 3, 117])), (115, 2), (0, 117), (0, 0)])
        year = []
        for d in range(117):
            v = r.choice([limit, limit, limit + 1, limit - 1]) if start <= d < start + length else 0
            day = [v] * n
            if n > 1 and r.random() < 0.5:        # the same sum, moved between two cells
                a, b = r.randrange(n), r.randrange(n)
                if a != b:
                    day[a], day[b] = 2 * v, r.choice([0, -1])
            if r.random() < 0.05:
                day[r.randrange(n)] = r.choice([-1, one.MOST_RAIN if big else 40 * limit])
            year.append(day)
        return year
    case = dict(row=row, col=r.choice([0, 7200 - across, 5140]), down=down, across=across,
                region=region, india=india, Y=Y, season=1981 + r.choice([0, Y - 1, Y - 1, Y - 1, r.randrange(Y)]),
                rain=[rain() for _ in range(Y)], stations=[kerala() for _ in range(Y)], table=table)
    return spoil(r, case, PLACE_FAULTS + [
        lambda c: dict(Y=0), lambda c: dict(Y=121), lambda c: dict(season=1980),
        lambda c: dict(season=1981 + c['Y']), lambda c: dict(region=with_one(c['region'], 0, 8)),
        lambda c: dict(region=c['region'][1:]), lambda c: dict(india=with_one(c['india'], 0, 2)),
        lambda c: dict(region=[0] * n, india=[1] * n), lambda c: dict(table=table[1:]),
        lambda c: dict(table=with_one(table, 1, (0, 1, 1))), lambda c: dict(table=with_one(table, 1, (1, 41, 1))),
        lambda c: dict(table=with_one(table, 1, (None, 1, 61))), lambda c: dict(rain=c['rain'][1:]),
        lambda c: dict(rain=with_one(c['rain'], 0, c['rain'][0][1:])),
        lambda c: dict(stations=with_one(c['stations'], 0, [[0] * 11] * 117)),
        lambda c: dict(rain=with_one(c['rain'], 0, [[-2] * n] * 117)),
        lambda c: dict(stations=with_one(c['stations'], 0, [[2_000_001] * 12] * 117)),
        lambda c: dict(stations=with_one(c['stations'], -1, [[0] * 12] * 117)),
        lambda c: dict(stations=c['stations'][:-1] + [[[0] * 12] * 117], season=1981)])


def case_deviation(r):
    P, n = r.choice([1, 1, 2, 3, 4]), r.choice([1, 1, 2, 3, 4])
    if r.random() < 0.01:
        P, n = 120, r.randint(1, 2)
        tags['deviation: 120 past years'] += 1
    big = r.random() < 0.05
    tags['deviation: ' + BIG] += big
    size = 20_000 if big else r.choice([1, 100, 100, 1000])
    part = r.choice([81, 41, 40, 80, 0, 100, 250, F(405, 10), r.randint(0, 300)])
    cells = []
    for _ in range(n):
        normal = [r.choice([0, size, size, size * r.randint(0, 3)]) for _ in range(28)]
        if r.random() < 0.15:
            normal = [0] * 28
        season = [min(int(part * v / 100), one.MOST_RAIN) for v in normal]
        if big:
            normal, season = [100 * v for v in normal], [min(100 * v, one.MOST_RAIN) for v in season]
            normal = [min(v, one.MOST_RAIN) for v in normal]
        if r.random() < 0.3:              # just beside the limit
            k = r.randrange(28)
            season[k] = max(0, min(season[k] + r.choice([-1, 1]), one.MOST_RAIN))
        past = [list(normal) for _ in range(P)]
        if P > 1 and r.random() < 0.6:    # the same mean, with years that differ
            for k in range(28):
                move = r.randint(0, normal[k])
                if normal[k] + move <= one.MOST_RAIN:
                    past[0][k] -= move
                    past[-1][k] += move
            if r.random() < 0.3:
                past[0][r.randrange(28)] += r.choice([0, 1])
        for days in [season, *past]:
            if r.random() < 0.12:
                days[r.randrange(28)] = -1
        past = [[min(v, one.MOST_RAIN) for v in days] for days in past]
        cells.append((r.choice([1, 1, 2, 7, 1_000_000]), season, past))
    case = dict(P=P, cells=cells, mean=r.choice(['totals', 'ratios']), gaps=r.choice(['skip', 'strict']))
    w, season, past = cells[0]
    return spoil(r, case, [
        lambda c: dict(P=0), lambda c: dict(P=121), lambda c: dict(cells=[]),
        lambda c: dict(cells=[(0, season, past)]), lambda c: dict(cells=[(1_000_001, season, past)]),
        lambda c: dict(P=P % 120 + 1), lambda c: dict(cells=[(1, season[1:], past)]),
        lambda c: dict(cells=[(1, [-2] * 28, past)]), lambda c: dict(cells=[(1, [2_000_001] * 28, past)])])


def case_class(r):
    q = r.choice([None, F(r.choice([-19, -59, -60]) * 1000 + r.choice([-1, 0, 1]), 1000),
                  F(r.randint(-1000, 1500), 10)])
    return dict(q=q, limits=r.choice(['manual', 'older']))


def case_zone(r):
    if r.random() < 0.5:                  # around a corner of a real box
        w, s, e, n, _ = r.choice(one.ZONES)
        x, y = r.choice([w, e, (w + e) / 2]), r.choice([s, n, (s + n) / 2])
        step = r.choice([F(1, 100), F(1, 10), F(1)])
        case = dict(outline=outline_near(r, x - 4 * step, y - 4 * step, x + 4 * step, y + 4 * step, step),
                    table=one.ZONES)
    else:
        lines = []
        for _ in range(r.choice([1, 2, 3, 4, 20])):
            a, b = r.randint(0, 5), r.randint(0, 5)
            lines.append((a, b, a + r.randint(1, 3), b + r.randint(1, 3), r.randint(0, 100)))
        case = dict(outline=outline_near(r, F(0), F(0), F(6), F(6), r.choice([F(1), F(1, 2)])), table=lines)
    case['pick'] = r.choice(['first', 'largest'])
    if r.random() < 0.03:
        case['outline'] = [[[(-180, -90), (180, -90), (180, 90), (-180, 90)]]]
        tags['zone: ' + BIG] += 1
    return spoil(r, case, [
        lambda c: dict(outline=[[[(0, -91)]]]), lambda c: dict(table=[]), lambda c: dict(table=[(0, 0, 1, 1, 1)] * 21),
        lambda c: dict(table=[(1, 0, 1, 1, 1)]), lambda c: dict(table=[(0, 2, 1, 1, 1)]),
        lambda c: dict(table=[(0, 0, 1, 1, 101)])])


def case_older(r):
    Y = r.choice([1, 2, 2, 3, 4])
    if r.random() < 0.01:
        Y = 120
        tags['older: 120 years'] += 1
    big = r.random() < 0.05
    tags['older: ' + BIG] += big
    top = 10**12 if big else r.choice([1, 2, 3, 1000])
    shape = r.choice(['season', 'season', 'season', 'none', 'early', 'late', 'steps'])
    years = []
    for y in range(Y):
        year = [0] * (366 if one.leap(1981 + y) else 365)
        if shape == 'season':
            start, end = r.randint(120, 200), r.randint(210, 330)
            for d in range(start, end):
                year[d] = r.randint(0, top)
        elif shape == 'early':
            for d in range(r.randint(10, 120)):
                year[d] = top
            if r.random() < 0.5:
                year[r.randint(125, 135)] = top
        elif shape == 'late':
            for d in range(r.choice([357, 358, 363]), len(year)):
                year[d] = top
        elif shape == 'steps':
            for i in range(52):
                v = r.randint(0, min(top, 6))
                for d in range(7 * i, 7 * i + 7):
                    year[d] = v
            if r.random() < 0.5:
                year[r.randrange(365)] = top
        years.append(year)
    case = dict(years=years, percent=r.choice([0, 50, 65, 69, 75, 100, r.randint(0, 100)]),
                bins=r.choice(['eight', 'seven']), rank=r.choice(['line', 'step']), day=r.choice(['before', 'on']),
                own=1 if Y == 1 else r.choice([0, 1]))
    return spoil(r, case, [
        lambda c: dict(years=[]), lambda c: dict(years=[years[0]] * 121), lambda c: dict(years=years[:1], own=0),
        lambda c: dict(percent=-1), lambda c: dict(percent=101), lambda c: dict(years=with_one(years, 0, years[0] + [0])),
        lambda c: dict(years=[years[0]] * 4), lambda c: dict(years=with_one(years, 0, with_one(years[0], 9, -1))),
        lambda c: dict(years=with_one(years, 0, with_one(years[0], 9, 10**12 + 1)))])


# ================================================================ rule 2

def case_pixels(r):
    s, down, across = r.choice([2, 4, 10]), r.randint(1, 5), r.randint(1, 5)
    x0, y0, step = r.randint(-9, 9), r.randint(-9, 9), 1
    kind = r.choice(['small'] * 8 + ['modis', 'far', 'wide'])
    if kind == 'modis':
        s = 463_312_716_527_777_750
        step = s // 10
        x0, y0 = -20_015_109_354 * 10**12, 10_007_554_677 * 10**12
    elif kind == 'far':
        s, step = 10**20, 10**19
        x0, y0 = r.choice([-1, 1]) * (10**23 - 6 * s), r.choice([-1, 1]) * (10**23 - 6 * s)
        tags['pixels: ' + BIG] += 1
    elif kind == 'wide':
        down = across = 100_000
        tags['pixels: 100,000 rows and columns'] += 1
    limits = (x0 - s, y0 - min(down, 5) * s - s, x0 + min(across, 5) * s + s, y0 + s, step)
    near_one = (x0, y0 - s, x0 + s, y0, step)
    sheds = [outline_near(r, *(near_one if r.random() < 0.3 else limits)) for _ in range(r.randint(1, 4))]
    if r.random() < 0.3:
        sheds.append(r.choice(sheds))
    case = dict(x0=x0, y0=y0, s=s, down=down, across=across, watersheds=sheds, claim=r.choice(['each', 'last']))
    return spoil(r, case, [
        lambda c: dict(s=3), lambda c: dict(s=0), lambda c: dict(s=10**20 + 2), lambda c: dict(down=0),
        lambda c: dict(across=100_001), lambda c: dict(x0=10**23 + 1), lambda c: dict(y0=-10**23 - 1),
        lambda c: dict(watersheds=[[[[(0, 10**23 + 1)]]]]), lambda c: dict(watersheds=[])])


def case_figures(r):
    n, G = r.choice([0, 1, 5, 10, 20]), r.randint(1, 5)
    big = r.random() < 0.05
    tags['figures: ' + BIG] += big
    top = 10**12 if big else r.choice([3, 10])
    v = lambda: None if r.random() < 0.2 else r.choice([-top, top, r.randint(-top, top), r.randint(0, top)])  # noqa: E731
    figure = r.choice(['mean', 'ratio', 'median'])
    case = dict(figure=figure, G=1_000_000 if r.random() < 0.0005 else G, group=[r.randint(1, G) for _ in range(n)], value=[v() for _ in range(n)],
                second=[v() for _ in range(n)] if figure == 'ratio' else None,
                weight=[1_000_000 if big else r.randint(1, 3) for _ in range(n)],
                times=1_000_000 if big else r.choice([1, 1, 2, 100, 10_000]), turn=r.choice(['nearest', 'down', 'up']))
    return spoil(r, case, [
        lambda c: dict(G=0), lambda c: dict(G=1_000_001), lambda c: dict(group=with_one(c['group'], 0, 0)),
        lambda c: dict(group=with_one(c['group'], 0, G + 1)), lambda c: dict(weight=with_one(c['weight'], 0, 0)),
        lambda c: dict(weight=with_one(c['weight'], 0, 1_000_001)), lambda c: dict(value=with_one(c['value'], 0, 10**12 + 1)),
        lambda c: dict(value=with_one(c['value'], 0, -10**12 - 1)), lambda c: dict(times=0), lambda c: dict(times=1_000_001)])


def case_stored(r):
    scale, kind = r.choice([1, 10, 100, 10_000, 1_000_000]), r.choice(['int16', 'uint16'])
    lowest, highest, missing = two.KINDS[kind]
    k = r.choice([r.randint(-5, 5), lowest, highest, missing, r.randint(lowest, highest), 10**9, -10**9])
    v = (k + r.choice([F(0), F(1, 2), F(-1, 2), F(1, 1000), F(-501, 1000), F(499, 1000), F(501, 1000)])) / scale
    limit = r.choice([None, v, F(k, scale), v + F(1, 7 * scale), v - F(1, 7 * scale), F(k + 1, scale), F(k - 1, scale)])
    case = dict(v=None if r.random() < 0.05 else v, scale=scale, kind=kind, half=r.choice(['even', 'up']),
                limit=limit, side=r.choice(['below', 'upto']))
    return spoil(r, case, [lambda c: dict(scale=0), lambda c: dict(scale=1_000_001)], 0.04)


def case_mask(r):
    s = r.choice([2, 10, 10, 10])
    x0, y0 = r.randint(-20, 20), r.randint(-20, 20)
    outline = outline_near(r, x0 - 2 * s, y0 - 5 * s, x0 + 3 * s, y0 + s, r.choice([1, 1, s // 2]))
    reach = r.choice([0, 0, 1, 5, 5, 10, 13, 15, 3])
    if r.random() < 0.03:                 # one large pixel square, far away
        s, reach = 10**20, r.choice([10**20, 5 * 10**19])
        x0 = y0 = 0
        x, y = r.choice([-1, 1]) * 10**23, r.choice([-1, 1]) * 10**23
        outline = [[[(x, y), (x - x // 1000, y), (x, y - y // 500)]]]
        tags['mask: ' + BIG] += 1
    elif r.random() < 0.003:
        s, reach, outline = 2, 0, [[[(x0, y0), (x0 + 200_000, y0 + 1)]]]
        tags['mask: 100,000 columns'] += 1
    elif r.random() < 0.02:               # along a line of the grid
        reach, outline = 0, [[[(x0 + s, y0), (x0 + s, y0 - 3 * s)]]]
    case = dict(outline=outline, reach=reach, x0=x0, y0=y0, s=s)
    return spoil(r, case, [
        lambda c: dict(s=5), lambda c: dict(s=10**20 + 2), lambda c: dict(outline=[[[(10**23 + 1, 0)]]]),
        lambda c: dict(reach=-1), lambda c: dict(reach=10**20 + 1), lambda c: dict(outline=[[], [[]]]),
        lambda c: dict(outline=[[[(0, 0), (0, 10**7)]]], s=2)])


def case_tiles(r):
    size = r.choice([1, 2, 2, 3])
    row0, col0 = r.choice([0, 1, -3, 7]), r.choice([0, 1, -3, 7])
    down, across = r.randint(1, 5), r.randint(1, 5)
    h0, v0 = col0 // size, row0 // size
    big = r.random() < 0.03
    if big:
        row0, col0 = r.choice([-10**9, 10**9]), r.choice([-10**9, 10**9])
        h0, v0 = col0 // size, row0 // size
        tags['tiles: ' + BIG] += 1
    gap = r.choice([-9, 0, -2**31, 2**31 - 1])
    tiles = [(h0 + r.randint(-1, 2), v0 + r.randint(-1, 2), r.choice([1, 2, 3, 10**18]),
              [[r.choice([gap, r.randint(-99, 99), -2**31, 2**31 - 1]) for _ in range(size)] for _ in range(size)])
             for _ in range(r.randint(0, 9))]
    case = dict(size=size, tiles=tiles, row0=row0, col0=col0, down=down, across=across,
                mask=[int(r.random() < 0.8) for _ in range(down * across)], gap=gap)
    return spoil(r, case, [
        lambda c: dict(size=0), lambda c: dict(size=10_001), lambda c: dict(down=0), lambda c: dict(across=100_001),
        lambda c: dict(row0=-10**9 - 1), lambda c: dict(col0=10**9 + 1), lambda c: dict(mask=c['mask'][1:]),
        lambda c: dict(mask=with_one(c['mask'], 0, 2)), lambda c: dict(gap=2**31),
        lambda c: dict(tiles=tiles + [(10**6, 0, 1, [[0] * size] * (size - 1))]),
        lambda c: dict(tiles=tiles + [(10**6, 0, 1, [[0] * (size + 1)] * size)]),
        lambda c: dict(tiles=tiles + [(10**18 + 1, 0, 1, [[0] * size] * size)]),
        lambda c: dict(tiles=tiles + [(0, 0, 1, [[2**31] * size] * size)])])


def case_weeks(r):
    onset = r.choice([-1, 19, 43, 28, r.randint(19, 43), r.randint(19, 43)])
    likely = r.choice([[0], [0, 0, 0, 0, 1], [0, 1, 2, 3], [3], [0, 3]])
    case = dict(labels=[r.choice(likely) for _ in range(25)], onset=onset, crop=int(r.random() < 0.9),
                empty=r.choice(['missing', 'zero']))
    return spoil(r, case, [
        lambda c: dict(labels=c['labels'][1:]), lambda c: dict(labels=with_one(c['labels'], 3, 4)),
        lambda c: dict(onset=18), lambda c: dict(onset=44), lambda c: dict(onset=0), lambda c: dict(crop=2)])


LIMITS = {'VCI': [0, 4000, 6000, 10_000], 'MAI': [0, 2500, 5000, 7500, 10_000, 100_000],
          'SPI': [-100_000, -2000, -1500, -1000, 0, 1000, 1500, 2000, 100_000]}


def case_index(r):
    index = r.choice(list(LIMITS))
    n = r.choice([1, 2, 3, 6, 22, 60])
    v = lambda: r.choice(LIMITS[index]) + r.choice([-1, 0, 1])  # noqa: E731
    missing = -1_000_000 if index == 'SPI' else -1
    share = r.choice([0, 0.3, 1])
    case = dict(index=index, values=[missing if r.random() < share else v() for _ in range(n)],
                limits=r.choice(['script', 'manual']), empty=r.choice(['missing', 'worst']))
    return spoil(r, case, [lambda c: dict(values=[]), lambda c: dict(values=[0] * 61)], 0.05)


def case_causes(r):
    likely = r.choice([0.1, 0.5, 0.9])
    flag = lambda: int(r.random() < likely)  # noqa: E731
    onset = r.choice([-1, 19, 19, 19, 25, 40, 41, r.randint(19, 43)])
    usual = r.choice([100, 100, 100, 0, -1, 1, 10**17])
    sown = r.choice([75, 76, 74, 84, 85, 86, 100, 0, -1]) * (10**15 if usual == 10**17 else 1)
    sown = -1 if sown < 0 else sown
    tags['causes: ' + BIG] += usual == 10**17
    vci, mai = [[r.choice(x) for _ in range(r.choice([1, 3]))]
                for x in ([-1, 0, 3999, 4000, 5999, 6000, 10_000], [-1, 0, 5000, 5001, 7500, 7501, 100_000])]
    case = dict(onset=onset, crop=int(r.random() < 0.95), dry=[flag() for _ in range(22)],
                scanty=[flag() for _ in range(22)],
                spi=[r.choice([-1501, -100_000]) if flag() else r.choice([-1500, 0, 100_000, -1_000_000]) for _ in range(22)],
                vci=[r.choice(vci) for _ in range(22)], mai=[r.choice(mai) for _ in range(22)], sown=sown, usual=usual,
                least=r.choice([0, 5, 6, 6, 25, r.randint(0, 25)]), top=r.choice([1, 3, 3, 22, r.randint(1, 22)]))
    return spoil(r, case, [
        lambda c: dict(dry=c['dry'][1:]), lambda c: dict(onset=18), lambda c: dict(onset=44), lambda c: dict(crop=2),
        lambda c: dict(dry=with_one(c['dry'], 5, 2)), lambda c: dict(scanty=with_one(c['scanty'], 5, -1)),
        lambda c: dict(spi=with_one(c['spi'], 5, 100_001)), lambda c: dict(vci=with_one(c['vci'], 5, 10_001)),
        lambda c: dict(mai=with_one(c['mai'], 5, 100_001)), lambda c: dict(sown=10**17 + 1), lambda c: dict(usual=-2),
        lambda c: dict(least=26), lambda c: dict(least=-1), lambda c: dict(top=0), lambda c: dict(top=23)])


CHOICES = {'mean': ('totals', 'ratios'), 'gaps': ('skip', 'strict'), 'pick': ('first', 'largest'),
           'bins': ('eight', 'seven'), 'rank': ('line', 'step'), 'day': ('before', 'on'), 'own': (0, 1),
           'claim': ('each', 'last'), 'figure': ('mean', 'median'), 'turn': ('nearest', 'down', 'up'),
           'kind': ('int16', 'uint16'), 'half': ('even', 'up'), 'side': ('below', 'upto'),
           'empty': ('missing', 'zero'), 'crop': (0, 1), 'index': ('VCI', 'MAI', 'SPI')}
TWO_WAYS = {'1.5 class, limits': ('manual', 'older'), '2.8 index, limits': ('script', 'manual'),
            '2.8 index, empty': ('missing', 'worst')}

# name, maker, answer, the reasons of the words, the arguments whose values are counted
KINDS = [
    ('1.2 regions', case_regions, one.regions, 'Place, Land, Code, Corner, No region', ()),
    ('1.3 onset', case_onset, one.onset, 'Years, Place, Cells, Table, Days, Values, Kerala', ()),
    ('1.4 deviation', case_deviation, one.deviation, 'Years, Cells, Days, Values', ('mean', 'gaps')),
    ('1.5 class', case_class, one.class_of_deviation, '', ('limits',)),
    ('1.6 zone', case_zone, one.zone, 'Corner, Table, No zone', ('pick',)),
    ('1.6 onset', case_older, one.older_onset, 'Years, Percent, Days, Values', ('bins', 'rank', 'day', 'own')),
    ('2.2 pixels', case_pixels, two.pixels_of, 'Grid, Corner, List', ('claim',)),
    ('2.3 figures', case_figures, two.figures, 'Size, Group, Weight, Value, Times', ('figure', 'turn')),
    ('2.4 stored', case_stored, two.stored, 'Scale', ('kind', 'half', 'side')),
    ('2.5 mask', case_mask, two.mask_of, 'Grid, Corner, Reach, No outline, Size', ()),
    ('2.6 tiles', case_tiles, two.map_from_tiles, 'Size, Mask, Tile', ()),
    ('2.7 weeks', case_weeks, two.weeks_of_classes, 'Labels, Onset, Crop', ('empty', 'crop')),
    ('2.8 index', case_index, two.most_frequent, 'Windows', ('index', 'limits', 'empty')),
    ('2.9 causes', case_causes, two.causes, 'Windows, Onset, Flag, Value, Least, Top', ('crop',))]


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
    """The values of the answer that are worth a count."""
    if kind == '1.2 regions':
        return [f'region {v}' for v in got['region']]
    if kind == '1.3 onset':
        return [f'mark {c[3]}' for c in got['cells'] if c]
    if kind == '1.5 class':
        return [f'class {got}']
    if kind == '1.6 zone':
        return [f"box {min(got['zone'], 6)}"]
    if kind == '2.4 stored':
        return [got['word']]
    if kind == '2.8 index':
        return [f'class {got[0]}']
    if kind == '2.9 causes' and got != 'not known':
        return [f'label {v}' for v in got['labels']]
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
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': got}, default=str) + '\n')
        if isinstance(got, dict) and 'refused' in got:
            refused[kind, got['refused']] += 1
            continue
        answered[kind] += 1
        for name in counted[kind]:
            values[f'{kind}, {name} = {case[name]}'] += 1
            before = one.seen.copy()      # the branches of these runs are not counted
            for other in TWO_WAYS.get(f'{kind}, {name}') or CHOICES[name]:
                try:
                    if answers[kind](**{**case, name: other}) != got:
                        matters[f'{kind}, {name}'] += 1
                        break
                except one.Refused:       # own = 0 with one year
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
    show('Branches, limits and ties', dict.fromkeys(re.findall(r"note\('([^']+)'", text)), one.seen)
    show('Large inputs', sorted(tags), tags)
    show('Answered', [kind for kind, *_ in KINDS], answered)
    show('Refused', [(kind, why) for kind, _, _, reasons, _ in KINDS for why in reasons.split(', ') if why], refused)
    show('Arguments', sorted(values), values)
    show('Another value of the argument gives another answer', list(matters), matters)
    show('Answers', sorted(given), given)
    print(f'{never} names of these lists are not reached')


if __name__ == '__main__':
    main()
