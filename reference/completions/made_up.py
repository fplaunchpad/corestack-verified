"""Made-up inputs for completions.py.

    python made_up.py SEED [COUNT [ENTRY]]

Makes COUNT cases (default 300) of each of the eight calculations and prints how often each
branch, limit, tie and refusal is reached. A name with count 0 was not reached. A case
depends only on the seed, the calculation and its number. The first cases of a calculation
are the ones that chance seldom makes, such as maps with too many rows. With ENTRY, such as
58, only that calculation is made, and only the names that it reaches are printed.
"""
import random
import sys
from collections import Counter

import completions as c

TOP = c.LARGEST_AREA


def table(r, h, w, values):
    return [[r.choice(values) for _ in range(w)] for _ in range(h)]


def size(r, most=5):
    return r.randint(1, most), r.randint(1, most)


def ragged(rows):
    return rows + [rows[0] + rows[0][:1]]


def ground_areas(r, h):
    kind = r.choice(['pixels', 'any', 'small', 'top'])
    return [{'pixels': 9_000_000 + 400 * y, 'any': r.randint(1, TOP), 'small': r.choice([1, 2, 1250, 2500, 4999, 5000]),
             'top': TOP - r.randint(0, 1)}[kind] for y in range(h)]


def spoiled(r, rows, ground):
    """A map of land, or its ground areas, that has to be refused."""
    how = r.choice(['ragged', 'below', 'number', 'number', 'zero', 'negative', 'top'])
    if how == 'ragged':
        return ragged(rows), ground + ground[:1]
    if how == 'below':
        rows = [list(row) for row in rows]
        rows[-1][-1] = r.choice([-2, -99])
    if how == 'number':
        ground = r.choice([ground[:-1], ground + [1]])
    if how in ('zero', 'negative', 'top'):
        ground = ground[:-1] + [{'zero': 0, 'negative': -5, 'top': TOP + 1}[how]]
    return rows, ground


def land(first):
    def make(r, i):
        if i < 6:
            h, w = ((0, 0), (3, 0), (40_001, 1), (1, 40_001), (40_000, 1), (1, 40_000))[i]
            return [[first] * w for _ in range(h)], [TOP] * h
        h, w = size(r)
        values = r.choice([range(-1, 16), (-1, 0, first, 13, 14, 99), (first,), (1, 2, 3, 4, 5)])
        rows, ground = table(r, h, w, values), ground_areas(r, h)
        return spoiled(r, rows, ground) if r.random() < 0.15 else (rows, ground)
    return make


CROPS, OTHERS, NO_DATA = (8, 10, 11), (1, 6, 7, 9, 12, 13), (0, 14, 77)      # for entry 58


def near_the_limit(r, k):
    """Areas sown at 5,000 square kilometres and beside it: 100 rows of 250 of the largest
    pixels are the limit, and row 101 has one pixel more, of any area."""
    count = r.choice([9, 10])
    season = r.randrange(8, count) if k % 2 else r.randrange(count)
    year = season if k % 2 else r.randrange(8)
    how = ('one below', 'exactly', 'one above', 'a pixel above', 'above, not on the common land')[k // 2 % 5]
    nothing, all_sown = [7] * 250, [r.choice(CROPS)] * 250
    last = [-1] * 249
    few = r.choice([1, 40]) if k // 10 % 2 else 0     # rows sown in the other years
    maps = [[all_sown] * few + [nothing] * (100 - few) + [last + [7]] for _ in range(count)]
    maps[year] = [all_sown] * 100 + [last + [7 if how == 'exactly' else 8]]
    if how == 'one below':
        maps[year][r.randrange(100)] = [7] + all_sown[1:]
    if how == 'above, not on the common land':
        j = r.choice([j for j in [*range(8), season] if j != year])
        maps[j] = list(maps[j])
        y = r.randrange(101)
        maps[j][y] = maps[j][y][:-1] + [r.choice(NO_DATA)]
    elif 'above' in how and count == 10 and season != 9:   # a gap in a year that is not looked at
        maps[9] = [[0] * 250] * 100 + [last + [0]]
    c.note('asked: 5,000 square kilometres, ' + how)
    return maps, [TOP] * 100 + [{'one below': TOP - 1, 'one above': 1}.get(how, TOP)], season


def near_a_percent(r, k):
    """Percents at 75, 85 and 100 and beside them. In the first row `usual` pixels are sown
    in the other years and `now` in the season. The one pixel of the second row is small and
    moves the percent a little. The third row is not common land."""
    later = r.random() < 0.5
    limit = (75, 85, 100)[k % 3]
    usual, now = {75: (20, 15) if later else (29, 21), 85: (20, 17) if later else (143, 119), 100: (20, 20)}[limit]
    how = ('at', 'just below', 'just above')[k // 3 % 3]
    count = r.choice([9, 10]) if later else r.choice([8, 9])
    season = r.randrange(8, count) if later else r.randrange(8)
    years = [*range(8), season]
    small = {'at': (7, 7), 'just below': (8, 7), 'just above': (7, 8)}[how]
    maps = []
    for j in range(count):
        n = now if j == season else usual
        row = [r.choice(CROPS)] * n + [r.choice(OTHERS)] * (usual + 1 - n)
        maps.append([row, [small[j == season]] + [-1] * usual, [r.choice(CROPS + OTHERS) for _ in row]])
    for x in range(usual + 1):
        maps[r.choice(years)][2][x] = r.choice(NO_DATA)
    c.note(f'asked: {how} {limit} percent')
    return maps, [r.randint(1000, 10**9), 1, r.randint(1, TOP)], season


def many_gaps(r):
    """Small maps in which most pixels are missing in some year."""
    count = r.choice([8, 9, 10, 12])
    season = r.randrange(8, count) if count > 8 and r.random() < 0.7 else r.randrange(8)
    years = [*range(8), season] if season >= 8 else [*range(8)]
    unused = [j for j in range(count) if j not in years]
    h, w = size(r, 4)
    maps = [[[-1] * w for _ in range(h)] for _ in range(count)]
    places = [(y, x) for y in range(h) for x in range(w)]
    r.shuffle(places)
    places = places[:len(places) if r.random() < 0.6 else r.randint(0, len(places))]
    common = r.choice([0, 1, 1, 2, 2, len(places), r.randint(0, len(places))])
    share, never = r.choice([0.3, 0.7, 0.9, 1]), r.random() < 0.2
    asked = set()
    for n, (y, x) in enumerate(places):
        for j in range(count):
            crop = r.random() < share and not (never and n < common and j < 8)
            maps[j][y][x] = r.choice(CROPS if crop else OTHERS)
        if n < common:
            missing = unused if r.random() < 0.3 else []
            if missing:
                asked.add('only in later years that are not the season')
        else:
            kind = r.choice(['one', 'one', 'season', 'some', 'all'])
            if kind == 'season' and season >= 8:
                missing = [season]
                asked.add('only in the season, a later year')
            elif kind == 'all':
                missing = range(count)
                asked.add('in all years')
            elif kind == 'some':
                missing = r.sample(years, r.randint(2, 7))
                asked.add('in two to seven years')
            else:
                missing = [season if kind == 'season' else r.randrange(8)]
                asked.add('in one of the eight, ' + ('the season' if missing == [season] else 'not the season'))
        if not missing:
            asked.add('in no year')
        for j in missing:
            maps[j][y][x] = r.choice(NO_DATA)
    for name in asked:
        c.note('asked: a pixel missing ' + name)
    return maps, ground_areas(r, h), season


def refused_years(r, k):
    maps, ground, season = many_gaps(r)
    year = r.randrange(len(maps))
    how = k % 10
    if how == 0:
        maps, season = maps[:r.choice([0, 1, 7, 7])], 0
    elif how == 1:
        season = r.choice([-1, len(maps)])
    elif how == 2:
        row = r.choice(maps[year])
        x = r.randrange(len(row))
        row[x] = 7 if row[x] == -1 else -1
    elif how == 3:
        maps[year], ground = ragged(maps[year]), ground + ground[:1]
        maps = [m if j == year else m + m[:1] for j, m in enumerate(maps)]
    elif how == 4:
        maps[0], ground = [[7]] * 40_001, [5] * 40_001
    elif how == 5:
        maps, ground = [[[7]] for _ in maps], [5]
        maps[year] = [[7] * 40_001]
    elif how == 6:
        maps[year][-1][-1] = r.choice([-2, -99])
    elif how == 7:
        ground = r.choice([ground[:-1], ground + [1]])
    else:
        ground[r.randrange(len(ground))] = r.choice([0, -5]) if how == 8 else TOP + 1
    return maps, ground, season


def years_of_land(r, i):
    """Of 16 questions two are near the limit, three are near a percent and two are refused."""
    k, slot = divmod(i, 16)
    if i in (4, 5):
        return [[[], []] if i == 4 else []] * 9, [5, 5] if i == 4 else [], 8
    if slot in (0, 8):
        return near_the_limit(r, 2 * k + (slot == 8))
    if slot in (1, 6, 12):
        return near_a_percent(r, 3 * k + (1, 6, 12).index(slot))
    if slot in (3, 11):
        return refused_years(r, 2 * k + (slot == 11))
    return many_gaps(r)


SOILS = (0, 1, 2, 3, 4, 11, 12, 13, 14)
BAD_SOILS = (-1, 5, 10, 15, 255)


def soil(r):
    return r.choice(BAD_SOILS if r.random() < 0.1 else SOILS)


def curve_number(r, i):
    """336 numbers with every label on every soil, 2,380 with every class, season and soil,
    and lists of units. The first six lists have every class on every soil."""
    labels = [('label', a, None, s, w) for a in range(-1, 11) for s in SOILS + BAD_SOILS for w in (True, False)]
    lands = [('class', a, t, s, w) for a in range(-1, 16) for t in range(-1, 4) for s in SOILS + BAD_SOILS
             for w in (True, False)]
    if i % 4 < 2:
        return labels[(i // 4 * 2 + i % 4) * 97 % len(labels)]
    if i % 4 == 2:
        return lands[i // 4 * 1009 % len(lands)]
    if i < 24:
        pairs = [(a, s) for a in range(-1, 16) for s in SOILS + BAD_SOILS]
        return 'units', [a for a, _ in pairs], i // 4 % 3, [s for _, s in pairs], i // 4 < 3
    n = r.randint(0, 6)
    lands = [r.randint(0, 14) if r.random() < 0.95 else r.choice([-1, 99]) for _ in range(n)]
    soils = [soil(r) for _ in range(n + (r.random() < 0.1))]
    return 'units', lands, r.choice([0, 1, 2]) if r.random() < 0.9 else r.choice([-1, 3]), soils, r.random() < 0.5


def forest(r, i):
    lattice = r.choice([(25, 35, 50, 55, 70, 75, 100), (25, 26, 27, 28, 30, 36, 37), (30,), (30, 41, 42, 43, 100),
                        (25, 125, 500, 1000, 100_000), range(25, 140)])
    divisions = r.choice([(1,), (1, 2), (0, 1, 2, 999)])
    never_known = i % 10 == 3                              # nothing is counted in the test

    def pixel(states=None, ds=None):
        s = list(states or (r.choice([1, 1, 1, 1, 0, -1]), r.choice([1, 1, 0, -1]), r.choice([1, 1, 0, 0, -1])))
        if never_known and s[0] == 1:
            s[1] = -1
        d = [r.choice(ds or lattice) if a == 1 else 0 if a == 0 else r.choice([-7, 0, 60]) for a in s]
        inside = r.random() < 0.95
        return (1, r.choice(divisions), tuple(s), tuple(d)) if inside else \
            (0, r.choice([-3, 1, 5000]), (r.choice([-4, 1]),) * 3, (r.choice([-1, 3, 60]),) * 3)

    pixels = [pixel() for _ in range(r.choice([1, 3, 8, 20, 40]))]
    if i % 10 == 0:                                        # losses at 99.5 percent and beside it
        far = r.choice([1, 1, 2])
        pixels = [(1, 1, (1, 0, 0), (25, 0, 0))] * r.choice([198, 199, 199, 398]) \
            + [(1, 1, (1, 1, 0), (r.choice([49, 50, 74, 75, 100]), 25, 0))] * far + [(1, 1, (1, 1, 1), (62, 36, 37))]
    if i % 10 in (1, 2):                                   # classes apart, and pixels between and beyond them
        n = r.randint(1, 3)
        pixels = [(1, r.choice(divisions), (1, 0, 0), (100, 0, 0))] + \
            [pixel((1, r.randint(0, 1), 1), r.sample(range(25, 112), n)) for _ in range(4)] + \
            [pixel((-1, 1, 1), range(25, 115)) for _ in range(12)]
    first = r.choice([2005, 0, -3])
    years, gap, ahead = (first, first + 5, first + r.choice([6, 10, 100])), r.choice([0, 1, 1, 2, 2]), r.choice([1, 6, 100])
    if r.random() < 0.2:
        how = r.randrange(11)
        good = (1, 1, (1, 1, 0), (30, 30, 0))
        extra = {0: (1, 1000, *good[2:]), 1: (1, -1, *good[2:]), 2: (2, *good[1:]), 3: (1, 1, (1, 2, 0), good[3]),
                 4: (1, 1, good[2], (24, 30, 0)), 5: (1, 1, good[2], (30, 100_001, 0)),
                 6: (1, 1, good[2], (30, 30, 25))}.get(how)
        if extra:
            pixels = pixels + [extra]
        elif how == 7:
            years = r.choice([(first, first, first + 1), (first, first + 2, first + 2), (first + 3, first, first + 5)])
        elif how == 8:
            years = first, first + 5, first + 101
        elif how == 9:
            gap = r.choice([-1, 3])
        else:
            ahead, pixels = (r.choice([0, 101]), pixels) if r.random() < 0.6 else (1, [])
    return pixels, years, gap, ahead


def by_length(r, i, value):
    """Maps with as many rows or columns as there can be, and with one more."""
    n = c.LONGEST + i % 2
    return [[value] + [9] * (n - 1)] if i < 2 else [[9] for _ in range(n - 1)] + [[value]]


def to_value(r, i):
    if i < 4:
        return by_length(r, i, 1), 1, None, 1_000_000
    if i < 6:
        return ([], [[], []])[i - 4], 1, None, 5
    h, w = size(r, 7)
    value, no_data = r.choice([0, 1, -9999]), r.choice([None, None, 0, 5, -9999])
    rows = table(r, h, w, r.choice([(value, 9), (value, 9, 9, 9, 9, 9, 0), (9, 5), (value, 9, 5, 0, -9999)]))
    width = r.choice([1, 7, 1000, 30_000, 999_999, 1_000_000, r.randint(1, 1_000_000)])
    how = r.random()
    if how < 0.04:
        rows = ragged(rows)
    elif how < 0.12:
        width = r.choice([0, -1, 1_000_001])
    return rows, value, no_data, width


def to_feature(r, i):
    if i < 4:
        rows = by_length(r, i, 1)
        return 'roads', [rows], [TOP] * len(rows), 'lowest'
    if i < 6:
        rows = ([], [[], []])[i - 4]
        return 'roads', [rows], [5] * len(rows), 'lowest'
    h, w = size(r, 6)
    feature = r.choice(['roads', 'drainage', 'settlements', 'settlements'])
    values = {'roads': (1, 0, 0, 0, 0, 2, -1), 'drainage': r.choice([range(-1, 10), (0, 1, 2, 8)]),
              'settlements': r.choice([(1, 6, 8), (1, 6, 7, 8, 0, -1, 14), (1, 0), (-1, 0, 14, 99)])}[feature]
    maps = [table(r, h, w, values) for _ in range(3 if feature == 'settlements' else 1)]
    ground = ground_areas(r, h)
    if r.random() < 0.3:
        ground = [r.choice([1, 100, 1_000_000, 4_000_000]) for _ in range(h)]
    how = r.random()
    if how < 0.10 and feature == 'settlements':
        maps = r.choice([maps[:2], maps + maps[:1], [], [maps[0], maps[1], maps[2] + maps[2][:1]],
                         [maps[0], [row + [1] for row in maps[1]], maps[2]]])
    elif how < 0.04:
        maps, ground = [ragged(m) for m in maps], ground + [1]
    elif 0.10 < how < 0.20:
        ground = r.choice([ground[:-1], ground + [1], [0] + ground[1:], ground[:-1] + [TOP + 1]])
    return feature, maps, ground, r.choice(['lowest', 'latest', 'none'])


def relief(r, i):
    rings = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 5), (5, 10), (62, 67)]
    small, large = r.choice(rings), r.choice(rings)
    if i < 3:                                              # the rings of CoRE Stack
        (h, w), small, large = ((1, 140), (2, 75), (12, 12))[i], (5, 10), (62, 67)
    elif i % 10 == 3:                                      # 32 heights on a ring, so that halves occur
        (h, w), small, large = (r.randint(1, 2), 40), (0, 16), (1, 17)
    else:
        h, w = size(r, 7)
    if i in (4, 5):
        h, w = (0, 0) if i == 4 else (2, 0)
    base = r.choice([0, 80_000, -99_999, 999_990])
    values = r.choice([(base, base + 1), (base,), range(base, base + 11), (0, 0, 0, 0, 100),
                       (c.LOWEST, c.HIGHEST), range(-1000, 1000)])
    heights = table(r, h, w, values)
    if r.random() < 0.4:
        heights = [[v if r.random() < 0.8 else r.choice([c.LOWEST - 1, c.HIGHEST + 1, -2**31]) for v in row]
                   for row in heights]
    zone = table(r, h, w, r.choice([(1,), (1, 1, 1, 0), (1, 0, 2, -1), (0,)] if r.random() < 0.7 else [(1,)]))
    sizes = [(r.choice([1, 30_000]), r.choice([1, 30_000])) for _ in range(h)]
    how = r.random()
    if how < 0.12 and h and w:
        kind = r.randrange(6)
        if kind == 0:
            zone = zone[:-1]
        elif kind == 1:
            zone = [row + [1] for row in zone]
        elif kind == 2:
            heights, zone = ragged(heights), ragged(zone)
            sizes = sizes + sizes[:1]
        elif kind == 3:
            sizes = r.choice([sizes[:-1], sizes + sizes[:1]])
        else:
            bad = r.choice([0, -1])
            sizes = sizes[:-1] + [(bad, 1) if kind == 4 else (1, bad)]
    return heights, zone, sizes, small, large, r.random() < 0.6


def curve(kind, *args):
    return {'label': c.number_of_label, 'class': c.number_of_class, 'units': c.numbers_of_units}[kind](
        *(args[:1] + args[2:] if kind == 'label' else args))


KINDS = {106: (land(6), c.trees), 116: (land(8), c.single_cropped), 58: (years_of_land, c.kharif_sown),
         7: (curve_number, curve), 193: (forest, c.deforestation), 203: (to_value, c.distance_to_value),
         222: (to_feature, c.distance_to_feature), 121: (relief, c.index_of_position)}


def answer(kind, args):
    try:
        return KINDS[kind][1](*args)
    except c.Refused:
        return 'refused'


def cases(seed, count, kinds=tuple(KINDS)):
    """(kind, number, arguments, answer) for each case."""
    for kind in kinds:
        for i in range(count):
            args = KINDS[kind][0](random.Random(f'{seed} {kind} {i}'), i)
            yield kind, i, args, answer(kind, args)


def every(before, middles, after=''):
    return [before + str(m) + after for m in middles]


NAMES = [
    *every('refused: land, ', ['rows of different lengths', 'too many rows', 'too many columns', 'value below -1',
                               'number of ground areas', 'ground area below 1', 'ground area too large']),
    *every('area: ', ['empty map', 'exactly half a square metre', 'some of the classes', 'none of the classes',
                      'some without data', 'all with data']),
    *every('refused: sown, ', ['fewer than eight maps', 'no such season', 'not the same pixels outside']),
    *every('asked: a pixel missing ', ['in no year', 'in one of the eight, the season',
                                       'in one of the eight, not the season', 'only in the season, a later year',
                                       'only in later years that are not the season', 'in two to seven years',
                                       'in all years']),
    *every('asked: 5,000 square kilometres, ', ['one below', 'exactly', 'one above', 'a pixel above',
                                                'above, not on the common land']),
    *[f'asked: {how} {limit} percent' for limit in (75, 85, 100) for how in ('just below', 'at', 'just above')],
    *every('sown: ', ['the season is a later year', 'the season is one of the eight', 'common land of no pixel',
                      'common land of one pixel', 'common land of two pixels', 'common land of more pixels',
                      'all land is common', 'some land is not common', 'no common land',
                      'exactly 5,000 square kilometres', 'large, one of the eight', 'large, the season',
                      'large, the season, and never', 'never, sown in the season', 'never, not sown in the season',
                      'exactly 0 percent', 'exactly 75 percent', 'exactly 85 percent', 'exactly 100 percent',
                      'more than 100 percent', 'class 0', 'class 1', 'class 2', 'percent rounded down']),
    *every('refused: units, ', ['no such season', 'lists of different lengths']),
    *every('number: ', ['no season', 'no season, and no cover', 'no cover', 'soil without a code', 'high ground water',
                        'no group', 'no group, on water', 'water, rain runs off', 'water, holds all']),
    *[f'number: {cover} on {g}' for cover in c.NUMBERS for g in 'ABCD'],
    *every('refused: density, ', ['order of the years', 'more than 100 years', 'gap', 'ahead', 'number of pixels', 'inside',
                                  'division', 'state', 'forest nearer than 25 m', 'forest too far',
                                  'distance without forest']),
    *every('density: ', ['no classes', 'a bin with exactly 99.5 percent', 'threshold in the first bin',
                         'threshold in a later bin', 'a loss beyond the bin of the threshold', 'at the threshold',
                         'beyond the threshold', 'outside', 'fitted, no forest',
                         'fitted, no forest, and the end is not known', 'fitted, not known at the start',
                         'fitted, not known at the end', 'rate of the region', 'rate of the class', 'empty table',
                         'class without a rate, gap 0', 'gap 1, classes on one side only, below',
                         'gap 1, classes on one side only, above', 'gap 2, classes on one side only, below',
                         'gap 2, classes on one side only, above', 'gap 1, two equally near', 'gap 1, nearest is above',
                         'gap 1, nearest is below', 'gap 2, the next one up',
                         'gap 2, the next one up, though the one below is nearer', 'rounded down']),
    *every('refused: distance, ', ['rows of different lengths', 'too many rows', 'too many columns', 'width below 1',
                                   'width too large', 'not three years', 'maps with other numbers of rows',
                                   'maps with other numbers of columns', 'number of ground areas', 'ground area below 1',
                                   'ground area too large']),
    *every('distance: ', ['the target is also the value for no data', 'a pixel without data', 'nothing marked', '0',
                          'whole', 'rounded down', 'two targets equally near']),
    *every('settlements: ', range(4), ' votes'),
    *[f'settlements: tie of {n}, {t}' for n in (2, 3) for t in ('lowest', 'latest', 'none')],
    *every('drainage: order ', (2, 3, 7, 8)), 'roads', 'drainage', 'settlements',
    *every('refused: index, ', ['rows of different lengths', 'maps of different shapes', 'number of sizes',
                                'width of 0 or less', 'height of 0 or less']),
    *every('index: ', ['rings see only the zone', 'rings see all', 'outside the zone', 'without a height',
                       'no height on the ring', 'position with exactly a half', 'no position at all', 'one position only',
                       'all positions equal', 'whole thousandths', 'below the mean', 'above the mean', 'at the mean'])]


def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 300
    kinds = (int(sys.argv[3]),) if len(sys.argv) > 3 else tuple(KINDS)
    made, refused = Counter(), Counter()
    for kind, _, _, a in cases(seed, count, kinds):
        made[kind] += 1
        refused[kind] += a == 'refused'
    for name in NAMES + sorted(set(c.seen) - set(NAMES)):
        if c.seen[name] or len(kinds) > 1:
            print(f'{c.seen[name]:9} {name}' + ('' if name in NAMES else '   (NOT IN THE LIST)'))
    for kind in made:
        print(f'{kind}: {made[kind]} cases, {refused[kind]} refused')
    if len(kinds) > 1:
        print('not reached: ' + ('; '.join(n for n in NAMES if not c.seen[n]) or 'none'))


if __name__ == '__main__':
    main()
