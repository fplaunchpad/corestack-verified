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
from pathlib import Path

import rule_1 as one
import rule_2 as two

M = one.M
BIG = 'largest numbers'
tags = Counter()          # what the makers themselves count


def spoil(r, kind, case, faults, share=0.15):
    """With some luck, one fault that the words refuse, or two in one input. A fault gets a copy
    of the case and changes it."""
    if r.random() < share:
        r.choice(faults)(case)
        if r.random() < 0.4:
            try:
                r.choice(faults)(case)
                tags[f'{kind}: two faults in one input'] += 1
            except (IndexError, ValueError):   # the first one left nothing to change
                pass
    return case


def put(r, name, *values):
    """A fault: another value for one argument."""
    def change(case):
        case[name] = r.choice(values)
    return change


def put_in(r, name, field, *values):
    """A fault: another value for one field of one record."""
    def change(case):
        records = case[name] = list(case[name])
        i = r.randrange(len(records)) if records else 0
        records[i] = records[i][:field] + type(records[i])([r.choice(values)]) + records[i][field + 1:]
    return change


# ================================================================ rule 1

EAST, NORTH = one.MOST_X, one.MOST_Y


def box(x1, y1, x2, y2):
    return [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]


def case_tehsil(r):
    t = r.choice([0, 1, 2, 10**10, 10**10, 10**10, 10**12, r.randint(1, 10**12)])
    u = t or 10**10                       # lengths are in steps of u
    x0, y0 = r.choice([(0, 0), (77 * 10**15 + 123_456_789, 13 * 10**15 + 987_654_321)])
    just = r.choice([-1, 0, 0, 1])        # one unit less, exact, one unit more
    points = []

    def near(x, y):
        points.append((x0 + x, y0 + y))
    form = r.choice(['gap', 'slanted', 'notch', 'hole', 'random', 'random', 'grid', 'edge of the earth'])
    if form == 'gap':
        g = 2 * u + just
        sheds = [[[box(0, 0, 8 * u, 6 * u)]], [[box(8 * u + g, r.choice([0, u]), 16 * u, 6 * u)]]]
        for y in (3 * u, 6 * u, 6 * u + 1, 0, -1, r.randint(-u, 7 * u)):
            near(8 * u + r.choice([u, 1, g, r.randint(0, g)]), y)
        tags['tehsil: a gap of 2 t ' + ('and one unit' if just > 0 else 'less one unit' if just else 'exactly')] += 1
    elif form == 'slanted':
        h = r.choice([4, 4, 4, 3, 5]) * u + just
        sheds = [[[[(0, 0), (10 * u, 0), (10 * u, 10 * u)]]], [[[(0, h), (10 * u, 10 * u + h), (0, 10 * u + h)]]]]
        for _ in range(3):
            x = r.randint(0, 10 * u)
            near(x, x + r.choice([h // 2, 1, h, r.randint(0, h)]))
        tags['tehsil: a slanted gap ' + ('at the limit' if h == 4 * u else 'near it')] += 1
    elif form == 'notch':
        sheds = [[[[(0, 0), (20 * u, 0), (20 * u, 15 * u), (10 * u, 5 * u), (0, 15 * u)]]]]
        for y in (5 * u, 6 * u, 6 * u + 1, 7 * u, r.randint(5 * u, 8 * u)):
            near(10 * u + r.choice([0, 0, r.randint(-u, u)]), y)
    elif form == 'hole':
        w, h = (r.choice([2, 2, 1, 3, 4]) * u + just for _ in 'xy')
        part = [box(0, 0, 10 * u, 10 * u), box(4 * u, 4 * u, 4 * u + w, 4 * u + h)]
        sheds = [[part]]
        if r.random() < 0.4:              # land in the hole
            a, b = 4 * u + r.randint(0, w), 4 * u + r.randint(0, h)
            sheds.append([[[(a, b), (a, b), (a + r.choice([0, u // 2]), b + r.choice([0, u // 2]))]]])
            tags['tehsil: land in a hole'] += 1
        for _ in range(4):
            near(4 * u + r.choice([0, 1, w // 2, w - 1, r.randint(0, w)]), 4 * u + r.choice([0, 1, h // 2, h, r.randint(0, h)]))
    elif form == 'edge of the earth':
        x0 = y0 = 0
        sheds = [[[box(EAST - 6 * u, NORTH - 6 * u, EAST, NORTH), box(EAST - 4 * u, NORTH - 4 * u, EAST - 2 * u + just, NORTH - 2 * u)]],
                 [[box(-EAST, -NORTH, r.choice([EAST, -EAST + 5 * u]), -NORTH + 5 * u)]]]
        points = [(EAST, NORTH), (EAST - 3 * u, NORTH - 3 * u), (-EAST, NORTH), (EAST, -NORTH), (EAST, NORTH - 7 * u)]
        tags['tehsil: ' + BIG] += t == 10**12
    else:                                 # corners on a coarse grid, so many things meet
        step = u if form == 'grid' else r.choice([u, max(1, u // 3)])
        size = r.choice([5, 9])
        some = lambda: step * r.randint(0, size)  # noqa: E731
        sheds = [[[box(some(), some(), some(), some()) if form == 'grid' or r.random() < 0.3 else
                   [(some(), some()) for _ in range(r.randint(3, 6))] for _ in range(r.choice([1, 1, 2, 3]))]
                  for _ in range(r.choice([1, 1, 2]))] for _ in range(r.choice([1, 2, 2, 3]))]
        for _ in range(5):
            near(some() + r.choice([0, 0, step // 2, 1, -1]), some() + r.choice([0, 0, step // 2, 1, -1]))
    sheds = [[[[(x0 + x, y0 + y) for x, y in ring] for ring in part] for part in shed] for shed in sheds]
    if r.random() < 0.03:
        points = []
        tags['tehsil: no point asked for'] += 1

    def another(shed):
        return lambda case: case.update(watersheds=case['watersheds'] + [shed])

    def point(*p):
        return lambda case: case.update(points=case['points'] + [p])
    return spoil(r, 'tehsil', dict(watersheds=sheds, t=t, points=points), [
        put(r, 't', -1, 10**12 + 1, M), put(r, 'watersheds', []), another([]), another([[]]), another([[[(0, 0), (1, 1)]]]), another([[box(0, 0, 1, 1), []]]),
        another([[[(0, 0), (1, 1), (EAST + 1, 0)]]]), another([[[(0, 0), (1, 1), (0, -NORTH - 1)]]]), another([[[(0, 0), (1, 1), (-EAST - 1, 0)]]]),
        point(EAST + 1, 0), point(-EAST - 1, 0), point(0, NORTH + 1), point(0, -NORTH - 1)], 0.12)


def case_farms(r):
    big = r.random() < 0.05
    few = r.choice([1, 2, 5])
    numbers = [0, 10**9 - 1, 10**9] if big else [0] + list(range(1, few + 1))
    times = [M, -10**12, 10**12] if big else [M, -1, 0, 100, 200][:r.choice([1, 3, 5])]
    others = [M, 0, 10**18] if big else [M, 0, 5, 6][:r.choice([1, 2, 4])]
    records = [(r.choice(numbers), int(r.random() < 0.75), r.choice(times), r.choice(others), r.choice(others))
               for _ in range(r.choice([0, 1, 2, 4, 8, 12]))]
    tags['farms: ' + BIG] += big and len(records) > 0
    tags['farms: no record'] += not records
    return spoil(r, 'farms', dict(records=records, cut=r.choice([0, 1]), blank=r.choice(['drop', 'one'])), [
        put_in(r, 'records', 0, -1, 10**9 + 1, M), put_in(r, 'records', 1, -1, 2, M), put_in(r, 'records', 2, -10**12 - 1, 10**12 + 1),
        put_in(r, 'records', 3, -1, 10**18 + 1), put_in(r, 'records', 4, -1, 10**18 + 1)] if records else [lambda case: None])


def some_period(r, shift):
    y = r.choice([1900, 2098, 2099, 2015, 2018, 2019, 2019, 2019, 2020])
    begin = one.begin_of(y, shift)
    form = r.choice(['around', 'around', 'inside', 'years', 'any', 'edge', 'short', 'none', 'limits'])
    if form == 'around':                  # the same on both sides of 1 July, or a second more
        n = r.choice([1, 100, 86_400 * r.randint(1, 180)])
        start, end = begin - n - r.choice([0, 0, 1]), begin + n + r.choice([0, 0, 1])
    elif form == 'inside':
        start = begin + 86_400 * r.randint(0, 200)
        end = start + 86_400 * r.randint(1, 160)
    elif form == 'years':
        start, end = begin + r.choice([0, 0, -5]), one.begin_of(min(y + r.randint(1, 4), 2101), shift) + r.choice([0, 0, 1])
    elif form == 'any':
        start = begin + r.randint(-10**7, 3 * 10**7)
        end = start + r.randint(1, 3 * 10**7)
    elif form == 'edge':
        start = begin + r.choice([-1, 0])
        end = start + r.choice([1, 2])
    elif form == 'short':
        start = begin + r.randint(0, 200) * 86_400 - r.choice([0, 1])
        end = start + r.choice([1, 86_399, 86_400])
    elif form == 'none':
        start = begin
        end = start - r.choice([0, 0, 1, 1000])
    else:
        start, end = r.choice([(one.FIRST_TIME, one.LAST_TIME), (one.FIRST_TIME, one.FIRST_TIME + 1), (one.LAST_TIME - 1, one.LAST_TIME)])
        tags['periods: the first or the last time'] += 1
    return max(start, one.FIRST_TIME), max(one.FIRST_TIME, min(end, one.LAST_TIME))


SHIFTS = [0, 0, 19_800, 19_800, -50_400, 50_400, 1]
WRONG_SHIFTS = 50_401, -50_401, M
WRONG_TIMES = one.FIRST_TIME - 1, one.LAST_TIME + 1, M


def case_year(r):
    shift = r.choice(SHIFTS)
    start, end = some_period(r, shift)
    return spoil(r, 'crop year', dict(start=start, end=end, shift=shift),
                 [put(r, 'shift', *WRONG_SHIFTS), put(r, 'start', *WRONG_TIMES), put(r, 'end', *WRONG_TIMES)])


def case_crops(r):
    shift = r.choice(SHIFTS)
    big = r.random() < 0.05
    farms = [10**9, 10**9 - 1] if big else [0, 7, 7, 7, 7, 8]
    sure = [M, 0, 10**18] if big else r.choice([[M], [5], [M, 5, 6], [M, 5, 5, 0]])
    crop = [0, 10**9] if big else [0, 1, 1, 2, 3]
    predictions, periods = [], [some_period(r, shift) for _ in range(r.choice([1, 2, 3]))]
    contest = r.random() < 0.4            # usable predictions for one farm and year
    if contest and not big:
        farms, crop = [7], [1, 2]
        begin = one.begin_of(2019, shift)
        periods = [(begin + 86_400 * a, begin + 86_400 * (a + n)) for a, n in ((r.randint(1, 100), r.choice([90, 90, 120])) for _ in 'abc')]
    for _ in range(r.choice([2, 3, 5]) if contest else r.choice([0, 1, 2, 3, 5, 8])):
        start, end = r.choice(periods)
        if r.random() < 0.5:              # the same length or the same overlap, moved a little
            move = r.choice([-10, 10, 86_400])
            if one.FIRST_TIME <= start + move and end + move <= one.LAST_TIME:
                start, end = start + move, end + move
        predictions.append((r.choice(farms), start, end, r.choice(crop), r.choice(crop), r.choice(crop), r.choice(sure), r.choice(sure), r.choice(sure)))
    tags['crops: ' + BIG] += big and len(predictions) > 0
    tags['crops: no prediction'] += not predictions
    faults = [put(r, 'shift', *WRONG_SHIFTS)]
    if predictions:
        faults += [put_in(r, 'predictions', 0, -1, 10**9 + 1), put_in(r, 'predictions', 1, *WRONG_TIMES), put_in(r, 'predictions', 2, *WRONG_TIMES)]
        faults += [put_in(r, 'predictions', i, -1, 10**9 + 1, M) for i in (3, 4, 5)] + [put_in(r, 'predictions', i, -1, 10**18 + 1) for i in (6, 7, 8)]
    return spoil(r, 'crops', dict(predictions=predictions, shift=shift, first=r.choice(['long', 'sure'])), faults, 0.2)


def case_windows(r):
    first = r.choice([one.FIRST_DAY, 0, 17_348, 17_348, r.randint(one.FIRST_DAY, one.LAST_DAY), one.LAST_DAY, one.LAST_DAY - 364, one.LAST_DAY - 363])
    last = first + r.choice([364 * r.randint(0, 9) + r.choice([-1, 0, 0, 1]), r.randint(-400, 4000), -1, 0])
    if r.random() < 0.02:
        first, last = one.FIRST_DAY, one.LAST_DAY
        tags['windows: the longest series'] += 1
    return spoil(r, 'windows', dict(first=first, last=max(one.FIRST_DAY, min(last, one.LAST_DAY))), [
        put(r, 'first', one.FIRST_DAY - 1, one.LAST_DAY + 1, M), put(r, 'last', one.FIRST_DAY - 1, one.LAST_DAY + 1, M)])


# ================================================================ rule 2

def case_maps(r):
    K, B, P = r.choice([1, 2, 2, 3, 4]), r.choice([1, 2, 2, 3]), r.choice([1, 2, 4, 6])
    if r.random() < 0.02:
        K, B, P = r.choice([(100, 1, 2), (1, 100, 2), (2, 1, 3000)])
        tags['map: 100 maps, 100 bands or 3,000 pixels'] += 1
    values = [M, M, M, two.MARK, two.MARK, two.MARK - 1, two.MARK + 1, -1, 0, 5, r.randint(0, 10**7), 10**12, -10**12]
    maps = [[[r.choice(values) for _ in range(P)] for _ in range(B)] for _ in range(K)]

    def value(case):
        k, b, p = (r.randrange(n) for n in (len(case['maps']), len(case['maps'][0]), P))
        case['maps'] = [[list(band) for band in m] for m in case['maps']]
        case['maps'][k][b % len(case['maps'][k])][p] = r.choice([10**12 + 1, -10**12 - 1])

    def short(case):
        maps = [[list(band) for band in m] for m in case['maps']]
        k = r.randrange(len(maps))
        maps[k][-1:] = r.choice([[], [maps[k][-1], maps[k][-1]], [maps[k][-1] + [0]], [maps[k][-1][1:]]])
        case['maps'] = maps
    return spoil(r, 'map', dict(maps=maps, B=B, P=P, low=r.choice(['mark', 'zero']), by=r.choice(['band', 'pixel'])), [
        put(r, 'maps', []), put(r, 'maps', [[[1]]] * 101), put(r, 'B', 0, 101), put(r, 'P', 0, 10**8 + 1), short, short, value, value, value])


def twelve(r, values, gaps):
    return [M if r.random() < gaps else r.choice(values) for _ in range(12)]


def wrong(r, name, *values):
    """A fault: one of the 12 values."""
    def change(case):
        case[name] = list(case[name])
        case[name][r.randrange(len(case[name]))] = r.choice(values)
    return change


def not_twelve(r, name):
    return lambda case: case.update({name: r.choice([case[name][1:], case[name] + [1], []])})


def case_corrected(r):
    aet = twelve(r, r.choice([[0], [10**6], [0, 1, 10_000, r.randint(0, 80_000), r.randint(0, 80_000), 10**6]]), r.choice([0, 0, 0.3, 0.9, 1]))
    x = r.choice([M, 0, 25, 75, 10_000, r.randint(0, 30_000), r.randint(0, 30_000), 30_000])
    tags['corrected: ' + BIG] += aet == [10**6] * 12 and x == 30_000
    return spoil(r, 'corrected', dict(year=r.choice([1900, 1999, 2098, 2018, 2019, 2020, r.randint(1900, 2098)]), aet=aet, x=x,
                                      gaps=r.choice(['skip', 'empty', 'scale'])),
                 [put(r, 'year', 1899, 2099, M), not_twelve(r, 'aet'), wrong(r, 'aet', -1, 10**6 + 1), put(r, 'x', -1, 30_001)])


def case_adequacy(r):
    gaps = r.choice([0, 0, 0.3, 0.8, 1])
    pet = twelve(r, [40_000, 40_000, 30_000, r.randint(1, 80_000), 0, 10**6], gaps / 2)

    def beside(e):
        """AET at a limit of the ratio, a little above or below, or anywhere."""
        if e in (M, 0) or r.random() < 0.3:
            return r.randint(0, 80_000)
        return max(0, min(10**6, r.choice([e // 4, e // 2, e]) + r.choice([-1, 0, 0, 1, 2])))
    aet = [M if r.random() < gaps else beside(e) for e in pet]
    x = r.choice([M, 0, 0, 10_000, r.randint(0, 30_000)])
    made = two.corrected(r.choice([2018, 2019]), aet, x, r.choice(['skip', 'empty', 'scale']))
    W, W_year = made['W'], made['W_year']
    if r.random() < 0.3:                  # W that need not come from section 3
        W = [M if r.random() < 0.3 else r.choice([0, 1, e * 10**10 // 4 if e != M else 5, e * 10**10 // 2 + 1 if e != M else 5, 5 * 10**16]) for e in pet]
    petyear = r.choice([M, 0, 8_000_000, r.randint(1, 10**7), 10**9])
    aetyear = r.choice([M, 0, 6_000_000, r.randint(0, 10**7), 10**9, petyear, petyear // 2 if petyear != M else 1])
    if r.random() < 0.2:
        W_year = r.choice([0, 2 * 10**19, petyear * 10**10 if petyear != M else 1, 6_000_000 * 10**10])
        tags['adequacy: ' + BIG] += W_year == 2 * 10**19
    return spoil(r, 'adequacy', dict(aet=aet, pet=pet, W=W, W_year=W_year, aetyear=aetyear, petyear=petyear, water=r.choice(['raw', 'only', 'mixed']),
                                     annual=r.choice(['band', 'corrected']), decide=r.choice(['exact', 'rounded'])),
                 [not_twelve(r, name) for name in ('aet', 'pet', 'W')] + [wrong(r, name, -1, 10**6 + 1) for name in ('aet', 'pet')]
                 + [wrong(r, 'W', -1, 5 * 10**16 + 1)] * 2 + [put(r, 'W_year', -1, 2 * 10**19 + 1), put(r, 'aetyear', -1, 10**9 + 1), put(r, 'petyear', -1, 10**9 + 1)], 0.2)


def some_years(r):
    gaps = r.choice([0, 0, 0.3, 0.6, 1])
    share = r.choice([[0, 1, 2], [0, 0, 1], [0, 0, 0, 0, 1, 2], [0], [1, 2]])
    many = 1000 if r.random() < 0.01 else r.choice([0, 1, 2, 4, 9, 9, 16])
    tags['years: 1,000 years'] += many == 1000
    tags['years: no year'] += many == 0
    years = []
    for _ in range(many):
        mai, classes = [], []
        for _ in range(4):
            there = r.random() >= gaps
            c = r.choice(share)
            fits = r.choice([(5001, 10_000), (2501, 5000), (0, 2500)][c]) if r.random() < 0.5 else r.randint(0, 10_000)
            mai.append(fits if there else M)
            classes.append(c if there else M)
        years.append((mai, classes))
    return years


def year_faults(r):
    def change_year(what):
        def change(case):
            years = [(list(mai), list(classes)) for mai, classes in case['years']]
            what(*years[r.randrange(len(years))] if years else [][0])
            case['years'] = years
        return change

    def value(mai, classes):
        r.choice([lambda: mai.__setitem__(-1, r.choice([-1, 10_001])), lambda: classes.__setitem__(-1, r.choice([-1, 3]))])()

    def pair(mai, classes):
        i = r.randrange(len(mai))
        if mai[i] == M:
            mai[i] = 7
        else:
            classes[i % len(classes)] = M
    return [put(r, 'need', 0, 5), change_year(lambda mai, classes: r.choice([mai, classes]).pop()),
            change_year(lambda mai, classes: r.choice([mai, classes]).append(0)), change_year(value), change_year(value), change_year(pair),
            change_year(pair), lambda case: case.update(years=(case['years'] or [[][0]]) * 1001)]


def spoil_years(r, kind, case, faults):
    kept = dict(case)
    try:
        return spoil(r, kind, case, faults)
    except IndexError:                    # there is no year that could be spoiled
        return kept


def case_droughts(r):
    return spoil_years(r, 'droughts', dict(years=some_years(r), need=r.randint(1, 4), dry=r.randint(1, 4)), year_faults(r) + [put(r, 'dry', 0, 5)])


def case_types(r):
    return spoil_years(r, 'types', dict(years=some_years(r), need=r.randint(1, 4), kind=r.choice(['mode', 'worst'])), year_faults(r))


CHOICES = {'cut': (0, 1), 'blank': ('drop', 'one'), 'shift': (0, 19_800), 'first': ('long', 'sure'), 'low': ('mark', 'zero'),
           'by': ('band', 'pixel'), 'gaps': ('skip', 'empty', 'scale'), 'water': ('raw', 'only', 'mixed'), 'annual': ('band', 'corrected'),
           'decide': ('exact', 'rounded'), 'need': (1, 2, 3, 4), 'dry': (1, 2, 3, 4), 'kind': ('mode', 'worst')}

# name, maker, answer, the reasons of the words, the arguments whose values are counted
KINDS = [
    ('1.2 tehsil', case_tehsil, one.tehsil, 'Width, Empty, Shape, Corner, Point', ()),
    ('1.3 farms', case_farms, one.farms, 'Farm, Inside, Value', ('cut', 'blank')),
    ('1.4 year', case_year, one.crop_year, 'Time, Shift', ('shift',)),
    ('1.5 crops', case_crops, one.crops, 'Shift, Farm, Time, Crop, Sure', ('first', 'shift')),
    ('1.6 windows', case_windows, one.windows, 'Day', ()),
    ('2.2 map', case_maps, two.one_map, 'Size, Map, Value', ('low', 'by')),
    ('2.3 corrected', case_corrected, two.corrected, 'Year, Months, AET, Intensity', ('gaps',)),
    ('2.4 adequacy', case_adequacy, two.adequacy, 'Months, Rate, Corrected, Year', ('water', 'annual', 'decide')),
    ('2.5 droughts', case_droughts, two.droughts, 'Need, Dry, Years, Months, Value, Pair', ('need', 'dry')),
    ('2.6 types', case_types, two.moderate_and_severe, 'Need, Years, Months, Value, Pair', ('need', 'kind'))]


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    for number in range(count):
        for i, (kind, make, answer, _, _) in enumerate(KINDS):
            case = make(random.Random(f'{seed} {number} {i}'))      # no kind changes another
            try:
                got = answer(**case)
            except one.Refused as e:
                got = {'refused': str(e)}
            yield kind, case, got


def results(kind, got):
    """The values of the answer that are worth a count."""
    if kind == '1.2 tehsil':
        return [f'{v}' for v in got]
    if kind == '1.4 year':
        return ['no year' if got is None else 'a year']
    if kind == '1.5 crops':
        return ['no line' if not got else 'lines']
    if kind == '1.6 windows':
        return [f"{min(len(got['windows']), 10)} windows" + ' or more' * (len(got['windows']) >= 10)]
    if kind == '2.3 corrected':
        return [f"{got['count']} months"]
    if kind == '2.4 adequacy':
        return [f'class {v}' for v in got['class']] + ['above 1'] * (got['above'] > 0)
    if kind == '2.5 droughts':
        return [got[0]]
    if kind == '2.6 types':
        return [f'{name}, {got[name][0]}' for name in got]
    return []


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    answered, refused, values, given = Counter(), Counter(), Counter(), Counter()
    counted = {kind: names for kind, _, _, _, names in KINDS}
    answers = {kind: answer for kind, _, answer, _, _ in KINDS}
    matters = Counter({f'{kind}, {name}': 0 for kind, names in counted.items() for name in names})
    one.seen.clear()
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
            matters[f'{kind}, {name}'] += any(answers[kind](**{**case, name: other}) != got for other in CHOICES[name])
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
    show('Special inputs', sorted(tags), tags)
    show('Answered', [kind for kind, *_ in KINDS], answered)
    show('Refused', [(kind, why) for kind, _, _, reasons, _ in KINDS for why in reasons.split(', ')], refused)
    show('Arguments', sorted(values), values)
    show('Another value of the argument gives another answer', list(matters), matters)
    show('Answers', sorted(given), given)
    print(f'{never} names of these lists are not reached')


if __name__ == '__main__':
    main()
