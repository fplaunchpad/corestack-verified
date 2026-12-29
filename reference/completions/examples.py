"""The worked examples of native/completions/rule.md. Prints which agree."""
import sys

from completions import *

good = bad = 0


def check_that(name, expected, f, *args):
    global good, bad
    try:
        got = f(*args)
    except Refused:
        got = 'refused'
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


# ---------------------------------------------------------------- 106 and 116
P = 9_000_000
for entry, f, (a, b) in (('106', trees, (6, 13)), ('116', single_cropped, (8, 9))):
    for name, rows, ground, expected in (
            ('one row', [[a, b, 1, 10, 11]], [P], (18_000_000, 1_800, 0)),
            ('without data', [[a, 0, 14, -1]], [P], (9_000_000, 900, 18_000_000)),
            ('two rows', [[a], [b]], [P, 9_000_400], (18_000_400, 1_800, 0)),
            ('5,000 cm2', [[b]], [5_000], (5_000, 1, 0)),
            ('4,999 cm2', [[b]], [4_999], (4_999, 0, 0)),
            ('none', [[1, 1]], [P], (0, 0, 0)),
            ('value -2', [[-2]], [P], None),
            ('pixel of 0', [[a]], [0], None)):
        check_that(f'{entry} {name}', 'refused' if expected is None else
                   dict(zip(('cm2', 'm2', 'without data'), expected)), f, rows, ground)


# ---------------------------------------------------------------- 58
def figures(answer, sown, eight, common, land):
    """`answer` is (percent, class), or (reason,) or (reason, year)."""
    names = ('reason', 'year') if isinstance(answer[0], str) else ('percent', 'class')
    return {**dict(zip(names, answer)), 'area sown': sown, 'usual area, sum of 8 years': eight,
            'common land': common, 'all land': land}


def sown(name, usual, season, expected, area=100):
    """`usual` is one row for all eight years, or a list of eight rows."""
    maps = usual if isinstance(usual[0], list) else [usual] * 8
    check_that('58 ' + name, figures(*expected), kharif_sown, [[m] for m in maps] + [[season]], [area], 8)


sown('75', [8, 10, 11, 8], [8, 8, 8, 9], ((7_500, 2), 300, 3_200, 400, 400))
sown('85', [8] * 20, [8] * 17 + [7] * 3, ((8_500, 0), 1_700, 16_000, 2_000, 2_000))
sown('80', [8] * 20, [8] * 16 + [7] * 4, ((8_000, 1), 1_600, 16_000, 2_000, 2_000))
sown('33.33', [8] * 3, [8, 7, 7], ((3_333, 2), 100, 2_400, 300, 300))
sown('300', [8, 7, 7, 7], [8, 8, 8, 7], ((30_000, 0), 300, 800, 400, 400))
sown('never', [9], [8], (('never',), 100, 0, 100, 100))
sown('missing in the season', [8, 8], [8, 0], ((10_000, 0), 100, 800, 100, 200))
sown('no common land, and not never', [9], [0], (('no common land',), None, None, 0, 100))
sown('missing in the first year', [[0]] + [[8]] * 7, [0], (('no common land',), None, None, 0, 100))
MANY = [8] * 25_001
sown('large', MANY + [0], MANY + [0],
     (('large', 0), 50_002_000_000_000, 400_016_000_000_000, 50_002_000_000_000, 50_004_000_000_000), LARGEST_AREA)
sown('large beside the common land', [MANY, MANY[1:] + [0]] + [MANY] * 6, MANY,
     ((10_000, 0), 50_000_000_000_000, 400_000_000_000_000, 50_000_000_000_000, 50_002_000_000_000), LARGEST_AREA)
check_that('58 seven years', 'refused', kharif_sown, [[[8]]] * 7, [100], 0)
check_that('58 other pixels outside', 'refused', kharif_sown, [[[8, 8]]] * 7 + [[[8, -1]]], [100], 0)

# The tables of native/source/AREA_SOWN.md: pixels with their area and values from 2017 to
# 2026, then seasons with the answer, the area sown, the usual area, and common and all land.
C = 50, '6 6 6 6 6 6 6 6 6 6'
for name, pixels, seasons in (
        ('no pixel is missing', [(100, '8 8 8 8 8 8 8 8 9 8'), (100, '10 10 9 9 11 11 10 10 10 10'), C],
         {2017: ((11_428, 0), 200, 175, 250, 250), 2019: ((5_714, 2), 100, 175, 250, 250),
          2025: ((5_714, 2), 100, 175, 250, 250)}),
        ('missing in one of the eight', [(100, '8 8 8 8 8 8 8 8 9 8'), (100, '10 10 - 9 11 11 10 10 10 10'), C],
         {2017: ((10_000, 0), 100, 100, 150, 250), 2025: ((0, 2), 0, 100, 150, 250),
          2026: ((10_000, 0), 100, 100, 150, 250)}),
        ('missing only in the season', [(100, '8 8 8 8 8 8 8 8 8 8'), (100, '10 10 9 9 11 11 10 10 - 10'), C],
         {2018: ((11_428, 0), 200, 175, 250, 250), 2025: ((10_000, 0), 100, 100, 150, 250),
          2026: ((11_428, 0), 200, 175, 250, 250)}),
        ('the season is one of the eight', [(100, '8 8 8 6 8 8 8 8 8 8'), (80, '8 8 8 - 8 8 8 8 8 8')],
         {2020: ((0, 2), 0, 87.5, 100, 180), 2021: ((11_428, 0), 100, 87.5, 100, 180)}),
        ('no common land', [(100, '- 8 8 8 8 8 8 8 8 8'), (80, '8 8 8 8 8 8 - 8 8 8')],
         {2018: (('no common land',), None, None, 0, 180), 2025: (('no common land',), None, None, 0, 180)}),
        ('no crop in kharif', [(100, '6 6 6 6 6 6 6 6 8 6'), (80, '8 8 8 8 8 8 8 - 8 8')],
         {2025: (('never',), 100, 0, 100, 180), 2026: (('never',), 0, 0, 100, 180)})):
    lines = [[0 if v == '-' else int(v) for v in values.split()] for _, values in pixels]
    maps = [[[line[j]] for line in lines] for j in range(10)]
    for year, (result, now, usual, common, land) in seasons.items():
        check_that(f'58 {name}, {year}', figures(result, now, None if usual is None else int(8 * usual), common, land),
                   kharif_sown, maps, [a for a, _ in pixels], year - 2017)

# ---------------------------------------------------------------- 7
check_that('7 trees on A', 30, number_of_label, 1, 1, True)
check_that('7 crops on B', 75, number_of_label, 4, 2, True)
check_that('7 built-up on 14', 93, number_of_label, 6, 14, True)
check_that('7 grass on 0', 80, number_of_label, 2, 0, True)
check_that('7 water runs off', 100, number_of_label, 0, 1, True)
check_that('7 water holds', 'holds all', number_of_label, 0, 1, False)
check_that('7 snow', 'no cover', number_of_label, 8, 1, True)
check_that('7 crops on 5', 'no group', number_of_label, 4, 5, True)
check_that('7 class 8 in kharif', 75, number_of_class, 8, 0, 2, True)
check_that('7 class 8 in rabi', 61, number_of_class, 8, 1, 2, True)
check_that('7 class 8 in season 3', 'no season', number_of_class, 8, 3, 2, True)

# ---------------------------------------------------------------- 193
A, B = 208_333_333, 416_666_666
HALF = 312_500_000


def pixel(states, division=1, d=30, inside=1):
    return inside, division, states, tuple(d if s == 1 else 0 for s in states)


def forest(name, pixels, test, application, gap=0):
    expected = test if isinstance(test, str) else {
        'threshold': 42, 'test': dict(zip(('fitted', 'predicted'), test)),
        'application': dict(zip(('fitted', 'predicted'), application))}
    check_that('193 ' + name, expected, deforestation, pixels, (2005, 2010, 2015), gap, 1)


def third(name, last, expected, gap=0):
    pixels = [pixel((1, 0, 0)), pixel((1, 1, 1)), last]
    got = deforestation(pixels, (2005, 2010, 2015), gap, 1)
    for stage in ('test', 'application'):
        check_that(f'193 {name}, {stage}', expected, lambda: got[stage]['predicted'][2])


forest('first', [pixel((1, 0, 0)), pixel((1, 1, 1)), pixel((1, 1, 0)), pixel((1, 1, 1), inside=0)],
       ([A, A, A, -1], [0, A, A, -1]), ([B, B, B, -1], [0, B, 0, -1]))
forest('not known', [pixel((1, 0, 0)), pixel((1, -1, 1)), pixel((0, 0, 0))],
       ([PIXEL, -1, 0], [0, -1, 0]), ([HALF, HALF, 0], [0, HALF, 0]))
third('division 2', pixel((-1, 1, 1), 2), HALF)
third('100 m', pixel((-1, 1, 1), d=100), -2)
third('100 m, gap 1', pixel((-1, 1, 1), d=100), HALF, 1)
forest('nothing lost', [pixel((1, 1, 1))], 'no classes', None)
forest('24 m', [pixel((1, 1, 1), d=24)], 'refused', None)

# ---------------------------------------------------------------- 203
for name, rows, value, no_data, width, expected in (
        ('one row', [[0, 9, 9, 9]], 0, None, 30_000, [[0, 30_000, 60_000, 90_000]]),
        ('two rows', [[0, 9], [9, 9]], 0, None, 30_000, [[0, 30_000], [30_000, 42_426]]),
        ('two targets', [[1, 9, 9, 9, 1]], 1, None, 30_000, [[0, 30_000, 60_000, 30_000, 0]]),
        ('no target', [[9, 9]], 5, None, 30_000, [[-1, -1]]),
        ('target is no data', [[0, 9]], 0, 0, 30_000, [[-1, -1]]),
        ('no data beside', [[0, 9, 1]], 1, 0, 30_000, [[60_000, 30_000, 0]]),
        ('width 0', [[0]], 0, None, 0, 'refused')):
    check_that('203 ' + name, expected, distance_to_value, rows, value, no_data, width)

# ---------------------------------------------------------------- 222
M = 1_000_000
YEARS = [[[1, 1, 1, 1, 6]], [[1, 6, 0, 6, 1]], [[6, 1, 0, 8, 6]]]
for name, feature, maps, ground, tie, expected in (
        ('roads', 'roads', [[[1, 0, 2, -1]]], [M], None, [[0, 10_000, 20_000, 30_000]]),
        ('two rows', 'roads', [[[1, 0], [0, 0]]], [M, 4 * M], None, [[0, 10_000], [20_000, 28_284]]),
        ('2 cm2', 'roads', [[[1, 0]]], [2], None, [[0, 14]]),
        ('no road', 'roads', [[[0, 0]]], [M], None, [[-1, -1]]),
        ('drainage', 'drainage', [[[2, 3, 0, 7, 8]]], [M], None, [[10_000, 0, 10_000, 0, 10_000]]),
        ('lowest', 'settlements', YEARS, [M], 'lowest', [[0, 0, 0, 0, 10_000]]),
        ('latest', 'settlements', YEARS, [M], 'latest', [[0, 0, 0, 10_000, 20_000]]),
        ('none', 'settlements', YEARS, [M], 'none', [[0, 0, 0, 10_000, 20_000]]),
        ('0 cm2', 'roads', [[[1, 0]]], [0], None, 'refused')):
    check_that('222 ' + name, expected, distance_to_feature, feature, maps, ground, tie)


# ---------------------------------------------------------------- 121
def index(name, heights, expected, ring=(0, 1), zone=None, only_zone=True, width=1):
    zone = zone or [1] * len(heights)
    if expected != 'refused':
        row = [NO_INDEX if v is None else round(v * 1000) for v in expected]
        expected = [[row], [row]]
    check_that('121 ' + name, expected, index_of_position, [heights], [zone], [(width, 1)], ring, ring, only_zone)


NONE = -9_999_999
index('two', [0, 100], [-99.5, 100.5])
index('hill', [0, 0, 100, 0, 0], [0.5, -90.788, 183.074, -90.788, 0.5])
index('hill, ring at 2', [0, 0, 100, 0, 0], [-106.405, 27.226, 160.856, 27.226, -106.405], ring=(1, 2))
index('level', [7, 7, 7], [None] * 3)
index('no height', [0, 100, NONE], [-99.5, 100.5, None])
index('rings see the zone', [0, 100, 900], [-99.5, 100.5, None], zone=[1, 1, 0])
index('rings see all', [0, 100, 900], [100.5, -99.5, None], zone=[1, 1, 0], only_zone=False)
index('width 0', [0, 100], 'refused', width=0)

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
