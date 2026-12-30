"""The worked examples of sections 2 to 7 of rule_2.md, and the tables of numbers that it names. Prints which agree."""
import sys

import shape_chains
from shape_chains import DEGREE, answer, cell_area, scales_at

M = None
good = bad = 0
HA = 10**8


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def u(v):
    """Degrees, a text or a whole number, in units."""
    whole, _, part = str(v).partition('.')
    size = int(whole + part.ljust(15, '0'))
    return size


def ring(*corners):
    return [[u(x), u(y)] for x, y in corners]


def box(west, south, east, north):
    return [[ring((west, south), (east, south), (east, north), (west, north))]]


def ask(q, **more):
    found = answer({**q, **more})
    return found.get('refused') or found['answer']


for j, k in ((0, 1_230_907_202), (-1, 1_230_907_202), (1300, 1_200_148_557), (1349, 1_197_795_383), (1350, 1_197_746_466), (2860, 1_083_988_314), (3699, 987_894_388), (5999, 621_773_913)):
    check_that(f'K of the strip {j}', cell_area(j), k)
for latitude, pair in ((0, (111_319_491, 110_574_276)), ('13.5', (108_263_475, 110_634_813)), ('-13.5', (108_263_475, 110_634_813)), ('28.6', (97_811_668, 110_829_194)), (60, (55_800_002, 111_412_287))):
    check_that(f'the scales at {latitude}', scales_at(u(latitude) // 10**6), pair)

# ------------------------------------------------ section 2


def strip(width, times=1):
    west, south, north = u(78), u('13.5'), u('13.51')
    return [[[[west, south], [west + width, south], [west + width, north], [west, north]]]] * times


LEAST = 33_396_049_277_093
L, G, T = strip(LEAST), strip(LEAST + 1), strip(2 * LEAST)
AREAS = {'question': 'watersheds', 'source': 'column', 'least': 400 * HA}


def areas(outlines, stored=None, **more):
    return ask(AREAS, outlines=outlines, stored=stored or [M] * len(outlines), **more)


check_that('2.1', areas([L, G, T], source='drawn'), {'remain': [2, 3], 'watersheds': [[4, 400 * HA], [0, 400 * HA], [0, 800 * HA]]})
got = [areas([L, T, T], [401 * HA, 400 * HA, M], source=source) for source in ('column', 'each', 'drawn')]
check_that('2.2', [[g['remain'] for g in got], [reason for reason, _ in got[0]['watersheds']]], [[[1], [1, 3], [2, 3]], [0, 4, 3]])
got = areas([M, [], T], [900 * HA, 900 * HA, M])
check_that('2.3', [got['remain'], [reason for reason, _ in got['watersheds']]], [[3], [1, 2, 0]])
check_that('2.4', areas([T, T])['remain'], [1, 2])
check_that('2.5', areas([]), {'remain': [], 'watersheds': []})
EIGHT = [[ring((78, '13.5'), ('78.02', '13.51'), ('78.02', '13.5'), (78, '13.51'))]]
check_that('2.6', areas([EIGHT], source='drawn')['watersheds'], [[4, 11_977_464_660]])
check_that('2.7', areas([strip(2 * LEAST, 2)], source='drawn', least=0), {'remain': [1], 'watersheds': [[0, 800 * HA]]})

# ------------------------------------------------ section 3

ONE, TWO, THREE = [1, box(0, 0, 10, 10)], [2, box(10, 0, 20, 10)], [3, box(20, 0, 30, 10)]
PLACES = {'question': 'settlements', 'pick': 'largest', 'among': 'chosen', 'watersheds': [ONE, TWO, THREE]}


def at(*positions):
    return [M if p is M else [u(p[0]), u(p[1])] for p in positions]


def nano(x, y):
    return [u(x) // 10**6, u(y) // 10**6]


S, W = at((5, 5), (25, 5), M, (50, 50)), at((15, 5), (5, 5), (25, 1), M)
check_that('3.1', ask(PLACES, settlements=S, wells=W), {'settlements': [[1, 1], [1, 3], [3, 0], [2, 0]], 'chosen': [[1, nano(5, 5)], [3, nano(25, 5)]], 'centre': nano(15, 5), 'wells': [[2, 0], [1, 1], [1, 3], [3, 0]]})
check_that('3.1 all', ask(PLACES, settlements=S, wells=W, among='all')['wells'][0], [1, 2])
S = [[u(10), u(5)], [u(10) - 1_000, u(5)], [u(30), u(5)]]
check_that('3.2', [ask(PLACES, settlements=S, wells=[], pick=pick)['settlements'] for pick in ('largest', 'first')], [[[1, 2], [1, 1], [2, 0]], [[1, 1], [1, 1], [1, 3]]])
for pick in ('largest', 'first'):
    got = ask(PLACES, watersheds=[ONE, [4, box(0, 0, 5, 10)]], settlements=at((2, 5)), wells=[], pick=pick)
    check_that(f'3.3 {pick}', [got['settlements'], got['centre']], [[[1, 1]], nano(5, 5)])
got = ask(PLACES, watersheds=[ONE, [4, box(5, 0, 11, 10)]], settlements=at((1, 5), ('10.5', 5)), wells=[])
check_that('3.4', [[n for n, _ in got['chosen']], got['centre']], [[1, 4], nano('6.125', 5)])
got = ask(PLACES, settlements=at(M, (50, 50)), wells=at((5, 5)))
check_that('3.5', [got['chosen'], got['centre'], got['wells']], [[], M, [[2, 0]]])
got = ask(PLACES, watersheds=[[7, [[ring((40, 0), (42, 0))]]], ONE], settlements=at((41, 0), (5, 5)), wells=at((41, 0)), pick='first')
check_that('3.6', got, {'settlements': [[1, 7], [1, 1]], 'chosen': [[1, nano(5, 5)], [7, M]], 'centre': nano(5, 5), 'wells': [[1, 7]]})
got = ask(PLACES, watersheds=[ONE, [1, box(20, 0, 30, 20)]], settlements=at((5, 5)), wells=[])
check_that('3.7', got['centre'], [18_333_333_333, 8_333_333_333])

# ------------------------------------------------ section 4

REGIONS = [ONE, TWO, [3, box(15, 0, 25, 10)]]
TEN = [[(5, 5), '2019-07-05', 'Plantation'], [(10, 5), '05-Jul-19 12:04:33', 'PLANTATION '], [(16, 5), '2020/1/1', 'Household Livelihood'], [(5, 5), M, 'Plantation'], [(5, 5), 'soon', 'Plantation'], [(5, 5), '2018-12-31', 'Plantation'],
       [(5, 5), '2022-01-01', 'Plantation'], [(5, 5), '2021-1-1', 'Un Identified'], [(50, 5), '2019-1-1', 'Plantation'], [M, '2019-1-1', M]]
TEN = [[at(p)[0], stamp, kind] for p, stamp, kind in TEN]
WORKS = {'question': 'works', 'first': 2019, 'last': 2021, 'unknown': 2, 'shared': 1, 'least': 1, 'regions': REGIONS, 'works': TEN}


def counts(**more):
    """The entries above 0, the totals, the flags, and the numbers of works."""
    got = ask(WORKS, **more)
    if type(got) is str:
        return got
    return {(n, 2019 + i, k): v for n, years, _, _ in got['regions'] for i, year in enumerate(years) for k, v in enumerate(year) if v}, [r[2] for r in got['regions']], [r[3] for r in got['regions']], got['works'], got['nowhere']


TABLE = {(1, 2019, 3): 1, (2, 2019, 3): 1, (2, 2020, 6): 1, (3, 2020, 6): 1}
check_that('4.1', counts(), (TABLE, [1, 2, 1], [0, 0, 0], [2, 2, 2, 1, 3], 1))
check_that('4.2', counts(shared=0), ({k: v for k, v in TABLE.items() if k[0] != 3}, [1, 2, 0], [0, 0, 1], [2, 2, 2, 1, 3], 1))
check_that('4.3', counts(unknown=1), ({**TABLE, (1, 2021, 7): 1}, [2, 2, 1], [0, 0, 0], [2, 2, 0, 2, 4], 1))
check_that('4.3 with 0', counts(unknown=0)[0], {**TABLE, (1, 2021, 0): 1})
check_that('4.4', counts(least=2)[2], [1, 0, 1])
check_that('4.5', counts(works=[[[u(10) - 1_000, u(5)], '2019-1-1', 'Plantation']])[0], {(1, 2019, 3): 1})
check_that('4.6', counts(regions=[ONE, ONE], works=TEN[:1])[1], [1])
check_that('4.7', counts(regions=[], works=TEN[:1])[3], [0, 0, 0, 1, 0])
check_that('4.8', counts(works=[], least=100)[1:3], ([0, 0, 0], [1, 1, 1]))
for name, stamps, year in (('3.1', ('2019-07-05 12:04:33.44', '05-Jul-19 12:04:33', '5-7-2019', '2019/7/5', ' 2019-07-05T10:48:10.5 '), 2019), ('3.2', (M, '', '   '), M), ('3.3', ('29-02-2020',), 2020), ('3.3', ('29-02-2019', '29-02-1900'), M), ('3.4', ('2200-12-31',), 2200),
                           ('3.4', ('2201-01-01', '1899-12-31'), M), ('3.4', ('1900-1-1',), 1900), ('3.5', ('05-Jul-2019T10:00', '2019-07-055', '19/07/05', '05-July-19', '2019', '05-13-2019'), M), ('3.6', ('01-01-99',), 2099), ('a form', ('19-07-05',), 2005), ('a tab', ('\t', '2019-07-05\t'), M)):
    check_that(f'texts {name} {stamps}', {shape_chains.year_of(stamp) for stamp in stamps}, {year})

# ------------------------------------------------ section 5

GRID = {'x0': u(78), 'y0': u('13.50045'), 'dx': u('0.0003'), 'dy': u('0.0003')}
ORDER, CATCHMENT = {**GRID, 'rows': [[1, 2], [3, 4], [5, 6]]}, {**GRID, 'rows': [[9, 9], [7, 9], [M, 9]]}
BODY = {'question': 'body', 'grow': 15_000, 'small': 9_000_000, 'take': 'centre', 'outline': box(78, '13.49965', '78.0001', '13.50035'), 'order': ORDER, 'catchment': CATCHMENT}


def pair(**more):
    got = ask(BODY, **more)
    return got if type(got) is str else [got['order'], got['catchment']]


check_that('5.1', ask(BODY), {'order': [5, 3, 3], 'catchment': [9, 3, 2], 'area': 8_384_397, 'margin': 15_000, 'centre': nano('78.00005', '13.5'), 'kx': 108_263_475, 'ky': 110_634_813})
check_that('5.2', [pair(grow=5_413), pair(grow=5_414)], [[[M, 0, 0], [M, 0, 0]], [[5, 3, 3], [9, 3, 2]]])
check_that('5.3', [ask(BODY, small=v)['margin'] for v in (8_384_396, 8_384_397)], [0, 15_000])
check_that('5.4', pair(take='touched'), [[5, 3, 3], [9, 3, 2]])
for more, margin, order in ((0, 15_000, 5), (1, 0, M)):
    east = u(78) + 93_924_470_093 + more
    got = ask(BODY, outline=[[[[u(78), u('13.4996')], [east, u('13.4996')], [east, u('13.5004')], [u(78), u('13.5004')]]]])
    check_that(f'5.5 {more}', [got['area'], got['margin'], got['order'][0]], [9_000_000, margin, order])
SQUARE = box(77, '12.5', 79, '14.5')
check_that('5.6', [ask(BODY, outline=SQUARE, small=v)['margin'] for v in (479_108_372_454_207, 479_108_372_454_208)], [0, 15_000])
check_that('5.7', pair(order={**GRID, 'rows': [[M, 1]] * 3}, catchment={**GRID, 'rows': []}), [[M, 3, 0], [M, 0, 0]])
for name, outline in (('a line', [[ring((78, '13.5'), (79, '13.5'))]]), ('wider', box(77, '12.5', '79.000001', '14.5')), ('an eight', EIGHT)):
    check_that(f'5.8 {name}', pair(outline=outline), 'Centre')

# ------------------------------------------------ section 6

RIVERS = {'question': 'rivers', 'outline': box(78, '13.495', '78.01', '13.505'), 'lines': [], 'polygons': []}


def east_to(latitude):
    return [ring(('77.99', latitude), ('78.03', latitude))]


def north_at(longitude):
    return [ring((longitude, '13.49'), (longitude, '13.51'))]


SEVEN = [['Asha Nadi', east_to('13.5')], [M, east_to('13.5')], ['asha-nadi', east_to('13.501')], ['Asha Nadi', east_to('13.499')], ['Kala', north_at(78)], ['Bela', north_at('78.01')], ['NA', east_to('13.6')]]
got = ask(RIVERS, lines=SEVEN)
check_that('6.1', got['rivers'], [[1, 3_247_904], [6, 0], [5, 1_106_348], [2, 1_082_635]])
check_that('6.1 the scales', [got['centre'], got['kx'], got['ky']], [nano('78.005', '13.5'), 108_263_475, 110_634_813])
P = box('78.005', '13.5', '78.015', '13.505')
check_that('6.2', ask(RIVERS, polygons=[[M, P], [M, box(10, 10, 11, 11)], [M, P], [M, []]])['polygons'], [2_994_366_165, 0, 2_994_366_165, 0])
check_that('6.3', ask(RIVERS)['rivers'], [])
check_that('6.4', ask(RIVERS, lines=[['Asha', [ring((78, '13.5'))]], ['Asha', []]])['rivers'], [[1, 0]])
check_that('6.5', ask(RIVERS, lines=[['Asha', east_to('13.5') * 2]])['rivers'], [[1, 2_165_270]])
check_that('6.6', ask(RIVERS, outline=[]), 'Centre')

# ------------------------------------------------ section 7

OUT = box(78, '59.9', 79, '60.001')
check_that('7.1', areas([OUT], least=-1), 'Argument')
check_that('7.2', areas([OUT]), 'Range')
check_that('7.3', ask(AREAS, outlines=[T], stored=[]), 'Size')
check_that('7.4', ask(PLACES, watersheds=[[0, []]], settlements=[], wells=[]), 'Range')
check_that('7.5', counts(first=2020, last=2019), 'Argument')
check_that('7.6', counts(first=1900, last=2000), 'Argument')
check_that('7.7', pair(order={**GRID, 'rows': [[1], [1, 2]]}), 'Size')
check_that('7.8', pair(outline=[], order={**ORDER, 'dx': 0}), 'Range')
check_that('7.9', counts(works=[[M, 'x' * 1_001, M]]), 'Size')

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
