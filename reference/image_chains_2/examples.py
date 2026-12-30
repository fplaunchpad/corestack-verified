"""The worked examples of rule_10.md for sections 2 to 4, and a few more. Prints which agree."""
import sys

from image_chains_2 import DAY, answer, follow_both

M = None
HOUR = DAY // 24
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


# ---------------------------------------------- trees
E9, E6 = 10**9, 10**6
TWO = [[[2, E9 // 2, 1, 2], [1_000_000], [2_250_000]], [[1_200_000]]]
TEXTS = ['1) root 9 9 9 (9)\n  2) NDVI <= 0.5 1 1 1.0 *\n  3) NDVI > 0.5 1 1 2.25 *\n', '1) root 1 1 1.2 (1) *\n']


def scene(time, b5=3, b7=1):
    return [time, [1, 1, 1, 1, b5, 1, b7, 1]]


def weather(time, corners=None, side=1):
    return [time, [corners or [[E9] * side**2] * 4] + [[[E9] * side**2] * 4 for _ in range(16)]]


def month(*scenes, **more):
    q = {'question': 'trees', 'windows': {'way': 'one', 'from': 0, 'to': 31}, 'scenes': list(scenes), 'weather': [weather(6 * HOUR)], 'side': 1, 'place': [E9 // 4, E9 // 2], 'trees': TWO, 'short': 'leave', 'a': 1, 'b': E6}
    found = answer({**q, **more})
    return found.get('refused') or found['windows'][0]


s, t = scene(0), scene(0, 4)
check_that('14', [month(s, t), month(s, t, b=100), month(s, t, b=100, trees=TEXTS)], [[1, 0, 2, 2], [14_125, 0, 2, 2], [14_125, 0, 2, 2]])
check_that('15', [month(s, scene(0, 4, M)), month(s, scene(DAY, 4)), month(scene(18 * HOUR), scene(18 * HOUR + 1, 4), b=100), month(s, weather=[]), month()], [[1, 0, 2, 1], [1, 0, 2, 1], [11_000, 0, 2, 1], [M, 2, 1, 0], [M, 1, 0, 0]])
ASK = [[[9, 1_600_000_000, 1, 2], [1_000_000], [2_000_000]]]


def corners(*lists, side=1, **more):
    return month(s, trees=ASK, side=side, weather=[weather(0, [[v if v is None else v * E9 for v in each] for each in lists], side)], **more)


check_that('16', [corners([1], [3], [1], [3]), corners([1], [3], [M], [3]), corners([1], [3], [M], [3], short='none'), corners([1, 1, 1, 9], [3] * 4, [1] * 4, [3] * 4, side=2), corners([1, 1, 1, M], [3] * 4, [1] * 4, [3] * 4, side=2)],
           [[1, 0, 1, 1], [2, 0, 1, 1], [M, 2, 1, 0], [2, 0, 1, 1], [1, 0, 1, 1]])

# ---------------------------------------------- crops
HALF, QUARTER, EIGHTH = [1, 1], [1, 2], [1, 3]
C1, C2 = [8, [HALF, QUARTER, EIGHTH]], [9, [HALF, [3, 3], 0]]
CROP = {'question': 'crop', 'A': 0, 'B': 32, 'S': 16, 'L': 16, 'end': 'whole', 'sensors': [{'masks': [], 'p': [], 'q': [], 'limits': M}], 'images': [[0, 1, [], 3, 1], [32 * DAY, 1, [], 2, 2]], 'below': 'none', 'zero': 'none',
        'modis': [[0, 6000, 0], [16 * DAY, 4500, 0], [32 * DAY, 3000, 1]], 'before': 8, 'after': 8, 'quality': 'worst', 'fit_to': 3, 'pairs': 2, 'mark': 3, 'reach': 120, 'single': 'copy', 'centres': [C1, C2], 'leave': [12], 'least': 3,
        'a': E6, 'b': 1, 'c': E6, 'd': 1}


def kind(**more):
    found = answer({**CROP, **more})
    return found.get('refused') or found['class']


def middle(value, quality):
    return [CROP['modis'][0], [16 * DAY, value, quality], CROP['modis'][2]]


check_that('22', answer(CROP), {'class': [8, 0, 1, 15_625, 9, 15_625, 3], 'dates': [[500_000, 0, 10, 0], [250_000, 1, 8, 0], [0, 0, 10, 0]]})
check_that('22 centres', [kind(centres=[C2, C1]), kind(centres=[C1, [9, [HALF, [5, 4], 0]]])], [[9, 0, 1, 15_625, 8, 15_625, 3], [9, 0, 2, 3_906, 8, 15_625, 3]])
check_that('23', [kind(modis=middle(3000, 1)), kind(modis=middle(3000, 2)), kind(modis=middle(3000, 2), reach=10)], [[8, 0, 1, 78_125, 9, 140_625, 3], [8, 0, 1, 15_625, 9, 15_625, 3], [M, 1, M, M, M, M, 2]])
check_that('24', [answer({**CROP, **more})['dates'][1] for more in ({'modis': middle(M, 0)}, {'pairs': 3})], [[250_000, 2, M, 1], [250_000, 3, M, 1]])
ONE = CROP['images'][:1]
check_that('24 one image', [[each[3] for each in answer({**CROP, 'images': ONE})['dates']], kind(images=ONE, single='none')], [[0, 2, 2], [M, 1, M, M, M, M, 1]])
check_that('25', [kind(centres=[[8, [HALF, M, EIGHTH]], C2]), kind(centres=[[12, C1[1]], C2]), kind(centres=[])], [[9, 0, 2, 15_625, M, M, 3]] * 2 + [[M, 2, M, M, M, M, 3]])
near = [[8, [[round(3_333_330 * 2**40 / 10**7), 40]]], [9, [[round(3_333_336 * 2**40 / 10**7), 40]]]]
check_that('26', kind(A=0, B=0, least=1, images=[[0, 1, [], 2, 1]], centres=near)[0], 9)

# ---------------------------------------------- slope and label
GRID = {'per': 1_200, 'edge': 60, 'degree': 111_195_052, 'top': 1, 'under': 3}


def steep(west, east, south, north, row=72_000, own=0, **more):
    found = answer({'question': 'slope', 'heights': [own, west, east, south, north], 'row': row, **GRID, **more})
    return found.get('refused') or [found['steep'], found['reason']]


check_that('20', [steep(0, 106, 0, 0), steep(0, 107, 0, 0), steep(0, -107, 0, 0), steep(0, 53, 0, 0, 0), steep(0, 54, 0, 0, 0), steep(0, 0, 106, 0, 0), steep(0, 0, 107, 0, 0)], [[v, 0] for v in (0, 1, 1, 0, 1, 0, 1)])
SMALL = {'per': 1, 'edge': 1, 'row': 0, 'degree': 2_500, 'top': 1, 'under': 1}
check_that('20 on the limit, and missing', [steep(0, 3, 0, 4, **SMALL), steep(0, 3, 0, 3, **SMALL), steep(0, 0, 0, 5, **SMALL), steep(0, 0, 0, 4, **SMALL), steep(0, 200, M, 0), steep(0, 200, 0, 0, own=M)], [[1, 0], [0, 0], [1, 0], [0, 0], [M, 1], [M, 1]])


def label(heights, green=None, start=5, **more):
    """`green` in millionths, by one scene in September 2022."""
    scenes = [] if green is None else [[19_236 * DAY, 0, 0, 0, E6 - green, E6 + green]]
    found = answer({'question': 'label', 'heights': heights, 'row': 59_552, **GRID, 'start': start, 'y': 2022, 'zone': 0, 'cloud': 10**7, 'scenes': scenes, **more})
    return found.get('refused') or (found['label'], found['label_reason'], found['last'], found['green'])


EDGE = [0, 0, 103, 0, 22]
check_that('21', [label(EDGE, 200_000), label([0, 0, 104, 0, 22], 200_000), label([M, 0, 1, 1, 0], 149_999), label([0, 0, 200, 0, 0]), label(EDGE, start=M)], [(5, 0, 0, 200_000), (7, 0, 3, 200_000), (7, 0, 2, 149_999), (6, 0, 1, M), (M, 0, 0, M)])
check_that('a missing height without a greenness, start 5', label([M, 0, 1, 1, 0]), (5, 0, 0, M))
DIFFER, NOT = [[M, M]] * 3, [0, M]
check_that('not decided, start 5: 7 by step 3 or 2; 7 or 5; 6 or 5; 6 or 5', [follow_both(5, g) for g in (100_000, 200_000, 300_000, M)], [(7, M, DIFFER, 0), (M, M, DIFFER, 5), (M, M, DIFFER, 5), (M, M, DIFFER, 5)])
check_that('not decided, next to the limits', [follow_both(5, g)[0::3] for g in (149_999, 150_000)] + [follow_both(6, g)[0::3] for g in (299_999, 300_000)], [(7, 0), (M, 5), (7, 0), (6, 0)])
check_that('not decided, start 6: both ways the same', [follow_both(6, g) for g in (100_000, 200_000, 300_000, M)], [(7, 3, [NOT, NOT, [2, -200_000]], 0), (7, 3, [NOT, NOT, [2, -100_000]], 0), (6, 0, [NOT, NOT, [1, 0]], 0), (6, 0, [NOT, NOT, [3, M]], 0)])
check_that('not decided, start 7 and `M`', [follow_both(7, 100_000), follow_both(M, 100_000)], [(7, 0, [NOT] * 3, 0), (M, 0, [[5, M]] * 3, 0)])
AT = 19_236 * DAY


def green(share, qa, cloud=10**7, time=AT):
    found = answer({'question': 'label', 'heights': [0] * 5, 'row': 0, **GRID, 'start': 5, 'y': 2022, 'zone': 0, 'cloud': cloud, 'scenes': [[time, share, qa, 1, 1_000, 3_000]]})
    return found.get('refused') or found['green']


check_that('clouds, by rule 4', [green(9_999_999, 0), green(10**7, 0), green(M, 0), *(green(0, qa) for qa in (1_024, 2_048, 3_072, M, 1_023, 4_096)), green(0, 0, 0), green(10**8 + 1, 0), green(10**8 + 1, 0, 0)], [500_000, M, M, M, M, M, M, 500_000, 500_000, M, 'Value', 'Value'])
JULY = 19_174
check_that('30 June is not in the year', [green(0, 0, time=t) for t in (JULY * DAY - 1, JULY * DAY, (JULY + 364) * DAY - 1, (JULY + 364) * DAY)], [M, 500_000, 500_000, M])

# ---------------------------------------------- refusals
TWICE = [[[2, 0, 1, 1], [1]]]
check_that('two faults', [month(s, trees=TWICE, a=0), label([-1_001, 0, 0, 0, 0], edge=61), label([0] * 5, edge=61, per=0), label([0] * 5, edge=61, under=0), kind(mark=11, reach=401)], ['Tree', 'Height', 'Grid', 'Latitude', 'Mark'])

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
