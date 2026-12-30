"""The worked examples of sections 2 to 9 of rule_1.md. Prints which agree."""
import sys

from report_chains import answer

M = None
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def cell(v):
    """A number, or a reason as a text."""
    names = {'layer': 1, 'line': 2, 'differ': 3, 'blank': 4, 'answer': 5, 'name': 6}
    return [M, names[v]] if v in names else [v, 0]


def cells(*values):
    return [cell(v) for v in values]


def ask(q, **more):
    found = answer({**q, **more})
    return found.get('refused') or found['answer']


# ------------------------------------------------ section 2

ONE = [100_000, 20_000, 400_000, 100_000, 50_000, 30_000, 0, 50_000, 0, 10_000, 200_000, 40_000, 100_000, 0]
TWO = ['line'] * 7 + [90_000, 4_000, 30_000, 400_000, 80_000, 60_000, 20_000]
LAND = {'question': 'land', 'gaps': 'skip', 'absent': 'zero', 'single': 'kharif', 'over': 'whole'}


def lands(*watersheds):
    return {'watersheds': [[cell(area), cell(rest[0] if rest else 0), cell(rest[1] if rest else 0), cells(*shares)] for area, shares, *rest in watersheds]}


def changed(shares, **places):
    shares = list(shares)
    for place, v in places.items():
        shares[int(place[1:])] = v
    return shares


base = lands((1, ONE), (3, TWO))
PLAINS = [80_000, 3_000, 25_000, 435_000]
check_that('2.1', ask(LAND, **base), {'means': cells(25_000, 5_000, 100_000, 45_000, *PLAINS), 'k': [2] * 8, 'farmland': [cells(180_000, 300_000), cells(0, 480_000)]})
check_that('2.2', ask(LAND, **base, single='both')['means'][7], [505_000, 0])
got = ask(LAND, **base, absent='missing')
check_that('2.3', [got['means'], got['k'], got['farmland'][1][0]], [cells(100_000, 20_000, 400_000, 180_000, *PLAINS), [1] * 4 + [2] * 4, [M, 2]])
check_that('2.3 strict', ask(LAND, **base, absent='missing', gaps='strict')['means'], cells(*['line'] * 4, *PLAINS))
got = ask(LAND, **lands((1, changed(ONE, p1='blank', p12='blank')), (3, TWO)))
check_that('2.4', got, {'means': cells(25_000, 0, 100_000, 45_000, 80_000, 3_000, 25_000, 480_000), 'k': [2, 1, 2, 2, 2, 2, 2, 1], 'farmland': [cells(180_000, 'blank'), cells(0, 480_000)]})
check_that('2.5', ask(LAND, **lands(('blank', ONE), (3, TWO)))['means'], cells(0, 0, 0, 0, 90_000, 4_000, 30_000, 480_000))
check_that('2.5 strict', ask(LAND, **lands(('blank', ONE), (3, TWO)), gaps='strict')['means'], [[M, 4]] * 8)
check_that('2.6', ask(LAND, **lands((1, [0, 0, 0, 100_049, 100_049, 100_049, 0] + [0] * 7)))['farmland'][0][0], [300_147, 0])
check_that('2.7', ask(LAND, **lands((7, [1] + [0] * 13), (7, [2] + [0] * 13)))['means'][0], [2, 0])
check_that('2.8', ask(LAND, **lands((0, ONE)))['means'], [[M, 5]] * 8)
HECTARES = 100 * 10**8
TREES, NOTHING = [0, 0, 500_000] + [0] * 11, [0] * 14
PAIR = lands((HECTARES, TREES, 100_000, 100_000), (HECTARES, NOTHING, 600_000, 200_000))
BLANK_SLOPES = lands((HECTARES, TREES, 100_000, 'blank'), (HECTARES, NOTHING, 600_000, 200_000))
for over, trees in (('whole', 250_000), ('parts', 100_000)):
    got = ask(LAND, **PAIR, over=over)
    check_that(f'2.9 {over}', [got['means'], got['k']], [cells(0, 0, trees, 0, 0, 0, 0, 0), [2] * 8])
got = ask(LAND, **BLANK_SLOPES, over='parts')
check_that('2.10', [got['means'], got['k']], [cells(*[0] * 8), [1] * 8])
check_that('2.10 strict', ask(LAND, **BLANK_SLOPES, over='parts', gaps='strict')['means'], [[M, 4]] * 8)
got = ask(LAND, **BLANK_SLOPES)
check_that('2.10 whole', [got['means'], got['k']], [cells(0, 0, 250_000, 0, 0, 0, 0, 0), [2] * 8])
got = ask(LAND, **lands((HECTARES, TREES, 0, 0), (HECTARES, NOTHING, 600_000, 200_000)), over='parts')
check_that('2.11', [got['means'][2], got['k'][2]], [[0, 0], 2])
check_that('2.12', ask(LAND, **lands((HECTARES, TREES, 0, 0)), over='parts')['means'], [[M, 5]] * 8)

# ------------------------------------------------ section 3

DROUGHT = {'question': 'drought', 'gaps': 'skip', 'unknown': 'fails', 'weeks': 5, 'edge': 'at_least', 'later': 'at_least', 'often': 2, 'spell': 2, 'among': 'one'}
YEARS = [[(3, 2, 2), (5, 0, 2), (0, 0, 2)], [(6, 0, 1), (6, 0, 1), (0, 0, 3)], [(0, 0, 4), (0, 0, 2), (6, 0, 0)], [(0, 0, 0)] * 3]


def droughts(years=YEARS, areas=(1, 2, 3, 4)):
    return {'watersheds': [[cell(area), [cells(*year) for year in its]] for area, its in zip(areas, years)]}


def three(found):
    return [found['area'], found['share'], *found['years']]


got = ask(DROUGHT, **droughts())
check_that('3.1', three(got), cells(1, 100_000, 500_000, 500_000, 500_000))
check_that('3.1 watersheds', got['watersheds'], [[[b, 0], [o, 0], [c, 0], 3, [[s, 3], 0]] for b, o, c, s in ((1, 1, 2, 6), (0, 1, 2, 5), (0, 1, 1, 6), (0, 0, 0, 0))])
check_that('3.2', ask(DROUGHT, **droughts(), later='above')['years'], cells(333_333, 333_333, 500_000))
check_that('3.2 edge', three(ask(DROUGHT, **droughts(), edge='above'))[:2], cells(0, 0))
check_that('3.3', ask(DROUGHT, **droughts(), among='all')['years'], cells(300_000, 300_000, 300_000))
gap = droughts([YEARS[0], [(6, 'blank', 1), (6, 0, 1), (0, 0, 3)], *YEARS[2:]])
got = ask(DROUGHT, **gap)
check_that('3.4', [three(got), got['watersheds'][1][1:4]], [cells(1, 100_000, 250_000, 250_000, 750_000), [[0, 0], [1, 0], 2]])
got = ask(DROUGHT, **gap, gaps='strict', unknown='open')
check_that('3.4 strict, open', [three(got), got['watersheds'][1][:4]], [cells(1, 100_000, 'blank', 'blank', 'blank'), [[0, 0], [M, 4], [M, 4], 2]])
check_that('3.5', three(ask(DROUGHT, **droughts(areas=('blank', 2, 3, 4)))), cells(0, 0, 400_000, 400_000, 600_000))
check_that('3.5 strict', three(ask(DROUGHT, **droughts(areas=('blank', 2, 3, 4)), gaps='strict')), [[M, 4]] * 5)
gap = droughts([[(a, b, 'blank') for a, b, _ in YEARS[0]], *YEARS[1:]])
got = ask(DROUGHT, **gap)
check_that('3.6', [got['watersheds'][0][:2], three(got)], [cells(0, 1), cells(0, 0, 500_000, 500_000, 500_000)])
got = ask(DROUGHT, **gap, unknown='open')
check_that('3.6 open', [got['watersheds'][0], three(got)], [[[M, 4], [1, 0], [2, 0], 3, [M, 4]], cells(0, 0, 500_000, 500_000, 500_000)])
got = ask(DROUGHT, **droughts([[(5, 0, 2)] * 2 + [(0, 0, 2)] * 3 + [(0, 0, 1)]], [9]))
check_that('3.7', [got['watersheds'][0][4], got['area']], [[[11, 6], 0], [0, 0]])
check_that('3.8', three(ask(DROUGHT, **droughts([[(0, 0, 0)]], [9]))), cells(0, 0, 'answer'))
check_that('3.8 all', three(ask(DROUGHT, **droughts([[(0, 0, 0)]], [9]), among='all')), cells(0, 0, 0))
check_that('3.9', three(ask(DROUGHT, **droughts([[(9, 0, 2)] * 2], [0]))), cells(0, 'answer', 'answer', 'answer'))

# ------------------------------------------------ section 4

FISH = {'question': 'fish', 'gaps': 'skip', 'unknown': 'open', 'crit': 384_145_882, 'limit': [30, 100], 'dry': 'out'}
A, B, C = [(31, 31, 100)] * 5, [(30, 31, 100)] * 5, [(v // 2, v * 4 // 10, v) for v in (100, 80, 60, 40, 20)]


def fishes(*watersheds):
    return {'watersheds': [[cell(area), [cells(*year) for year in years]] for area, years in watersheds]}


def of_fish(found):
    return [found['share'], found['area'], [line[0] for line in found['watersheds']], [line[1] for line in found['watersheds']]]


NONE = [M, 5]
got = ask(FISH, **fishes((1, A), (1, B), (2, C)))
check_that('4.1', [of_fish(got), got['k'], got['watersheds'][2]], [[[250_000, 0], [1, 0], cells(100, 66, 67), cells(1, 0, 0)], 3, cells(67, 0, 500_000, 400_000, -1)])
wet = fishes((1, [(0, 0, 0)] * 2 + [(5, 5, 5)] + [(0, 0, 0)] * 2))
check_that('4.2', ask(FISH, **wet)['watersheds'][0][:2], cells(100, 1))
check_that('4.2 zero', ask(FISH, **wet, dry='zero')['watersheds'][0], cells(33, 0, 200_000, 200_000, 0))
gap = fishes((1, [('blank', 31, 100)] + A[1:]))
check_that('4.3', of_fish(ask(FISH, **gap))[2:], [[[100, 0]], [[1, 0]]])
check_that('4.3 strict', of_fish(ask(FISH, **gap, gaps='strict')), [[M, 4], [M, 4], [[M, 4]], [[M, 4]]])
gap = fishes((1, [(31, 31, 'blank')] + A[1:]), (3, A))
check_that('4.4', of_fish(ask(FISH, **gap)), [[1_000_000, 0], [3, 0], [NONE, [100, 0]], [NONE, [1, 0]]])
check_that('4.4 fails', of_fish(ask(FISH, **gap, unknown='fails')), [[750_000, 0], [3, 0], cells(67, 100), cells(0, 1)])
check_that('4.5', of_fish(ask(FISH, **fishes(('blank', A), (3, B)))), [[0, 0], [0, 0], cells(100, 66), cells(1, 0)])
check_that('4.6', of_fish(ask(FISH, **fishes((1, [(3_000_001, 3_000_001, 10_000_000)] * 5)))), [[1_000_000, 0], [1, 0], [[100, 0]], [[1, 0]]])
nothing = fishes((1, [('line',) * 3] * 5))
check_that('4.7', of_fish(ask(FISH, **nothing)), [[M, 2], [M, 2], [[M, 2]], [[M, 2]]])
check_that('4.7 fails', of_fish(ask(FISH, **nothing, unknown='fails'))[2:], [[[0, 0]], [[0, 0]]])
check_that('4.8', of_fish(ask(FISH, **fishes((1, [(0, 0, 0)] * 5))))[2], [NONE])
check_that('4.8 zero', of_fish(ask(FISH, **fishes((1, [(0, 0, 0)] * 5)), dry='zero'))[2], [[33, 0]])

# ------------------------------------------------ section 5

WORKS = {'question': 'works', 'gaps': 'skip', 'absent': 'zero', 'irrigation': [330_000, 660_000, 'out'], 'works': [100, 300, 'in']}


def village(name, index, organic, *numbers, **more):
    """Score; irrigation; works; the works and how many are known."""
    return ask(WORKS, villages=[[name, cell(index), cell(organic), cells(*numbers)]], **more)['villages'][0]


check_that('5.1', village(M, 330_000, 1_000_000, 50, 50), [*cells(830_000, 2, 66, 2, 66, 100), 2])
for index, organic, one, two, irrigation, its, score in ((329_999, 0, 150, 149, (3, 33), (2, 66), 330_000), (660_000, 0, 150, 150, (2, 66), (1, 100), 500_000), (660_001, 0, 150, 151, (1, 100), (1, 100), 500_000)):
    check_that(f'5.2 {index}', village(M, index, organic, one, two), [*cells(score, *irrigation, *its, one + two), 2])
check_that('5.2 99 works', village(M, 0, 0, 99)[3], [3, 0])
check_that('5.3', village('HIGH', 0, 500_000, 'line', 'line')[:6], cells(415_000, 1, 100, 3, 33, 0))
check_that('5.3 missing', village('HIGH', 0, 500_000, 'line', 'line', absent='missing')[3:6], [[M, 2]] * 3)
check_that('5.4', village('Good', 900_000, 'blank', 400, 'blank'), [*cells('blank', 'name', 'name', 1, 100, 400), 1])
check_that('5.4 strict', village('Good', 900_000, 0, 400, 'blank', gaps='strict'), [*cells('blank', 'name', 'name', 'blank', 'blank', 'blank'), 1])
check_that('5.5', village(M, 'blank', 335_000, 0)[:3], cells(332_500, 'blank', 'blank'))
check_that('5.6', village(M, 0, 333_333, 0)[0], [331_667, 0])

# ------------------------------------------------ section 6

SERVICES = {'question': 'services', 'far': 'strict', 'near': 'skip', 'le': 2_000_000, 'lh': 8_000_000}
METRES = [500, 1_200, 1_999, 12_000, 7_999, 30_000, 3_000, 'blank', 40_000, 'blank', 20_000, 100, 200, 300, 5_000, 690, 5_000, 20_840, 'blank', 'blank', 'blank', 1_000, 'line']


def distances(changes=(), **more):
    """In metres. The changes in mm."""
    its = [v if type(v) is str else v * 1_000 for v in METRES]
    for place, v in dict(changes).items():
        its[place - 1] = v
    return ask(SERVICES, villages=[cells(*its)], **more)['villages'][0]


def class_of(e, h, **more):
    return distances({1: 0, 2: 0, 3: e, 4: h, 5: h, 6: h}, **more)[1]


TEN = [1_999_000, 7_999_000, 'blank', 20_000_000, 5_000_000, 690_000, 'blank', 1_000_000, 'line', 20_840_000]
check_that('6.1', distances(), [cells(*TEN), [1, 0], [100, 0], [3, 3, 1, 2, 4, 3, 0, 1, 0, 1]])
check_that('6.1 far skip', distances(far='skip')[0][2], [3_000_000, 0])
check_that('6.1 near strict', distances(near='strict')[0][3], [M, 4])
check_that('6.2', [class_of(*pair) for pair in ((2_000_000, 7_999_999), (1_999_999, 8_000_000), (2_000_001, 8_000_000), (2_000_001, 8_000_001), (1_999_999, 7_999_999))], cells(2, 2, 2, 3, 1))
check_that('6.3', distances({3: 'blank'})[1:3], [[M, 4], [M, 4]])
got = distances({3: 'blank'}, far='skip')
check_that('6.3 skip', [got[0][0], got[1]], cells(1_200_000, 1))
check_that('6.3 skip, 9 km', distances({3: 'blank', 4: 9_000_000, 5: 9_000_000, 6: 9_000_000}, far='skip')[1], [2, 0])
check_that('6.4', distances({4: 'blank', 5: 'line', 6: 'blank'})[1], [M, 4])
check_that('6.5', [class_of(2_004_000, 9_000_000), class_of(1_996_000, 3_000_000)], cells(3, 1))

# ------------------------------------------------ section 7


def groups(*records, gaps='skip'):
    return ask({'question': 'settlements', 'gaps': gaps, 'records': [[a, b, cell(c)] for a, b, c in records]})['groups']


WELLS = ('Asha', M, 5), ('asha ', M, 'blank'), ('NA', M, 2), ('Aba', M, 0), (M, M, 3)
check_that('7.1', groups(*WELLS), [[4, 1, [0, 0], 1], [1, 2, [5, 0], 1], [3, 2, [5, 0], 2]])
check_that('7.2', groups(*WELLS, gaps='strict')[1], [1, 2, [M, 4], 1])
check_that('7.3', groups(('Asha', 'Pond', 4), ('Asha', M, 1), ('Asha', 'check-dam', 2), ('asha', 'POND', 3), ('Asha Nagar', 'Pond', 'blank')), [[3, 1, [2, 0], 1], [1, 2, [7, 0], 2], [2, 1, [1, 0], 1], [5, 1, [M, 4], 0]])
check_that('7.4', groups(), [])

# ------------------------------------------------ section 8

VILLAGES = {'question': 'villages', 'gaps': 'skip', 'unknown': 'fails', 'absent': 'missing', 'W': 4, 'lists': [[1, [11, 12]], [2, [12, 13]], [3, [13, 99]]], 'asked': [11, 12, 13, 14]}
V = {'by': 'villages', 'op': '>', 'limit': 170_000, 'data': [[11, 180_000], [12, 170_000], [13, M]]}
N = {'by': 'works', 'F': 2, 'op': '<', 'limit': 100, 'data': [[1, [60, 39]], [2, [60, 40]]]}
EMPTY = [NONE, 0, 0]
check_that('8.1', ask(VILLAGES, **V), {'villages': [[[1, 0], 1, 1], [[1, 0], 2, 2], [[0, 0], 2, 2], EMPTY], 'numbers': [2, 1, 1], 'marks': cells(1, 0, 0, 'line'), 'without': 1})
check_that('8.2', ask(VILLAGES, **{**V, 'unknown': 'open'}), {'villages': [[[1, 0], 1, 1], [[1, 0], 1, 2], [[M, 4], 0, 2], EMPTY], 'numbers': [2, 0, 2], 'marks': cells(1, 'blank', 'blank', 'line'), 'without': 1})
check_that('8.2 strict', ask(VILLAGES, **V, unknown='open', gaps='strict')['villages'][1], [[M, 4], 1, 2])
got = ask(VILLAGES, **N)
check_that('8.3', [got['marks'], got['villages'][:3]], [cells(1, 0, 'line', 'line'), [[[1, 0], 1, 1], [[1, 0], 2, 2], [[0, 0], 1, 2]]])
got = ask(VILLAGES, **N, absent='zero')
check_that('8.3 zero', [got['marks'], got['villages'][2]], [cells(1, 0, 1, 1), [[1, 0], 2, 2]])
check_that('8.3 strict', ask(VILLAGES, **N, gaps='strict')['villages'][2], [[M, 2], 1, 2])
gap = {**N, 'data': [[1, [60, 39]], [2, [60, M]]]}
check_that('8.4', ask(VILLAGES, **gap)['marks'][1], [1, 0])
check_that('8.4 strict', ask(VILLAGES, **gap, gaps='strict')['marks'][1], [M, 4])
check_that('8.5', [ask(VILLAGES, **{**V, 'data': [[11, v]]})['marks'][0] for v in (170_040, 170_000)], cells(1, 0))
check_that('8.6', ask(VILLAGES, **V, lists=M), {'villages': [EMPTY] * 4, 'numbers': [0, 0, 4], 'marks': [[M, 1]] * 4, 'without': 4})

# ------------------------------------------------ section 9

check_that('9.1', ask(LAND, **lands((-1, ONE)), gaps='all'), 'Argument')
check_that('9.2', ask(LAND, **lands((10**14 + 1, ONE))), 'Range')
check_that('9.2 taken', type(ask(LAND, **lands((10**14, ONE)))), dict)
check_that('9.3', ask(LAND, **lands((1, changed(ONE, p0=1_000_001)))), 'Range')
check_that('9.4', ask(LAND, watersheds=[]), 'Size')
check_that('9.5', ask(DROUGHT, **droughts([[(101, 0, 0)]], [1])), 'Range')
check_that('9.6', ask(FISH, **fishes((1, A)), limit=[3, 2]), 'Argument')
check_that('9.7', ask(SERVICES, villages=[[[0, 0]] * 22]), 'Size')
check_that('9.8', ask(SERVICES, villages=[[[0, 0]] * 22 + [[20_015_114_001, 0]]]), 'Range')
check_that('9.9', ask({**VILLAGES, 'asked': [1, 1]}, **V), 'Size')
check_that('9.10', ask({**VILLAGES, 'asked': [0]}, **V), 'Range')
check_that('9.11', ask({'question': 'settlements', 'gaps': 'skip', 'records': [[M, M, [-1, 0]]]}), 'Range')
long_name = [['x' * 1_001, [0, 0], [0, 0], [[0, 0]]]]
check_that('9.12', ask(WORKS, villages=long_name, works=[5, 4, 'in']), 'Argument')
check_that('9.13', ask(WORKS, villages=long_name), 'Size')

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
