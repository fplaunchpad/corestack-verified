"""The worked examples of rule_5.md, with all their figures, and at the end the bounds of the
tanh against those of made_up.py, which come another way. Prints which agree."""
import sys

from image_values import *
from made_up import tanh_between

good = bad = 0
M = None
MILLION = 10**6


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def of(question, **arguments):
    """The parts of the answer in their order, or the name of the refusal."""
    found = answer({'question': question, **arguments})
    return found.get('refused') or tuple(found.values())


# ---------------------------------------------------------------- bits
def reasons(mask, numbers, allowed=(0,)):
    return [of('clear', tests=[(v, mask, allowed)])[0] for v in numbers]


check_that('1 mask 16', [of('clear', tests=[(v, 16, [0])]) for v in (8, 16, 24)], [(0, [0]), (2, [16]), (2, [16])])
check_that('1 mask 24', reasons(24, (8, 16, 24, 7, 32)), [2, 2, 2, 0, 0])
check_that('2 mask 63', reasons(63, (64, 128, 32)), [0, 0, 2])
check_that('2 mask 0', reasons(0, (0, 1, 24, 65_535, M)), [0, 0, 0, 0, 1])
for allowed in ((0, 3), (3, 0, 3)):
    check_that(f'3 {allowed}', reasons(1031, (0, 3, 8, 1, 2, 4, 1_024, 1_027, 65_535), allowed), [0] * 3 + [2] * 6)
check_that('4', of('clear', tests=[(M, 24, [0]), (8, 24, [0])]), (1, [M, 8]))
check_that('4 the other order', of('clear', tests=[(8, 24, [0]), (M, 24, [0])]), (1, [8, M]))
check_that('4 no test', of('clear', tests=[]), (0, []))

# ---------------------------------------------------------------- bands
UNIT4, REFLECT, HEAT = (1, 0, 10_000), (275, -2_000_000, 10_000_000), (341_802, 14_900_000_000, 100_000_000)
OLI = {'red': (101_991, -210, 100_000), 'near': (114_061, -1_630, 100_000)}
MSI = {'red': (105_681, -240, 100_000), 'near': (100_450, -760, 100_000)}
L = ('forth', *REFLECT)
ONE = (0, 1, 1)


def of_band(x, *lines, limits='none', a=MILLION, b=1):
    return of('band', x=x, lines=lines, limits=limits, a=a, b=b)


check_that('5', [of_band(x, L) for x in (9_000, 20_000, 0)], [(47_500, 0), (350_000, 0), (-200_000, 0)])
check_that('6', [of_band(x, L, limits=ONE) for x in (7_272, 7_273, 43_636, 43_637)], [(M, 4), (8, 0), (999_990, 0), (M, 4)])
check_that('7', [of_band(x, limits=ONE) for x in (0, 1, 2, -1)], [(0, 0), (MILLION, 0), (M, 4), (M, 4)])
check_that('8 forth', of_band(1, ('forth', *OLI['red'])), (1_017_810, 0))
check_that('8 forth and back', of_band(1, ('forth', *OLI['red']), ('back', *OLI['red'])), (MILLION, 0))
check_that('9 forth', of_band(20_000, L, ('forth', *OLI['near'])), (382_914, 0))
check_that('9 back', of_band(20_000, L, ('back', *OLI['near'])), (321_144, 0))
check_that('10', of_band(44_000, ('forth', *HEAT)), (299_392_880, 0))
check_that('10 a = 1,000', of_band(44_000, ('forth', *HEAT), a=1_000), (299_393, 0))
check_that('11', [of_band(M, L), of_band(M, L, limits=ONE)], [(M, 3)] * 2)


# ---------------------------------------------------------------- an index
def of_index(kind, p, q, below='none', zero='none', a=MILLION, b=1, tests=()):
    """p and q: a stored number, or the number and its lines."""
    p, q = (each if isinstance(each, tuple) else (each, [], 'none') for each in (p, q))
    return of('index', tests=tests, p=p, q=q, kind=kind, below=below, zero=zero, a=a, b=b)


def hundredths(v):
    return v, [('forth', 1, 0, 100)], 'none'


def stored(v, *lines):
    return v, lines, 'none'


NEAR, RED = stored(20_000, L), stored(9_000, L)
FORTH, BACK = ((stored(20_000, L, (way, *OLI['near'])), stored(9_000, L, (way, *OLI['red']))) for way in ('forth', 'back'))
D = 'difference'
check_that('12', [of_index(D, p, q) for p, q in ((3, 1), (1, 3), (0, 5), (2, 1))],
           [(500_000, 0), (-500_000, 0), (-MILLION, 0), (333_333, 0)])
check_that('13 0, 0', [of_index(D, 0, 0, zero=zero) for zero in ('zero', 'none')], [(0, 6), (M, 6)])
check_that('13 3, -1', [of_index(D, 3, -1, below) for below in ('none', 'use')], [(M, 5), (2_000_000, 0)])
check_that('13 1, -1', of_index(D, 1, -1, 'use')[1], 6)
check_that('13 M, -1', of_index(D, M, -1), (M, 3))
check_that('14 stored', of_index(D, 20_000, 9_000), (379_310, 0))
check_that('14 L', of_index(D, NEAR, RED), (761_006, 0))
check_that('15', [of_index(D, *FORTH), of_index(D, *BACK)], [(784_066, 0), (736_966, 0)])
for near, red, first, second in ((400, 500, -85_969, -22_651), (3_000, 500, 726_493, 721_290)):
    lines = [('back', *MSI['near'])], [('back', *MSI['red'])]
    check_that(f'16 {near} {red}', of_index(D, stored(near, *lines[0]), stored(red, *lines[1])), (first, 0))
    check_that(f'16 {near} {red} unit4', of_index(D, stored(near, ('forth', *UNIT4), *lines[0]), stored(red, ('forth', *UNIT4), *lines[1])), (second, 0))
check_that('17', [of_index(D, p, q, a=1)[0] for p, q in ((3, 1), (1, 3), (299, 101))], [1, 0, 0])
HALF = ('forth', 1, 0, 2)
check_that('18', [of_index('soil', NEAR, RED), of_index('soil', 20_000, 9_000)], [(505_571, 0), (568_956, 0)])
check_that('18 reason 6', of_index('soil', stored(1, HALF), stored(-2, HALF), 'use')[1], 6)
check_that('19', [of_index('modified', p, q) for p, q in ((1, 0), (2, 1), (0, 3), (NEAR, RED), (20_000, 9_000))],
           [(MILLION, 0), (438_447, 0), (-2_000_000, 0), (507_217, 0), (549_994, 0)])
check_that('20', [of_index('modified', stored(1, HALF), q, below) for q, below in ((0, 'none'), (-1, 'use'), (-1, 'none'))],
           [(MILLION, 0), (M, 7), (M, 5)])
check_that('21', [of_index('modified', hundredths(p), hundredths(q), a=1)[0] for p, q in ((75, 25), (75, 26), (25, 75), (25, 76))], [1, 0, 0, -1])
check_that('22', [of_index('kernel', p, q) for p, q in ((3, 1), (1, 3), (1, 0), (5, 5))], [(244_919, 0), (244_919, 0), (761_594, 0), (0, 0)])
check_that('22 0, 0', of_index('kernel', 0, 0, zero='zero'), (0, 6))
check_that('23', [of_index('kernel', *pair) for pair in ((NEAR, RED), FORTH, BACK)], [(522_033, 0), (547_469, 0), (495_346, 0)])
check_that('24', [of_index('kernel', p, q, 'use', a=1, b=2) for p, q in ((1, 0), (3, -1), (11, -9))], [(0, 0)] * 3)
check_that('24 may be undecided', [may_be_undecided({
    'question': 'index', 'tests': [], 'p': stored(p), 'q': stored(q), 'kind': 'kernel', 'below': 'use', 'zero': 'none', 'a': 1, 'b': 2})
    for p, q in ((1, 0), (3, -1), (11, -9))], [False, False, True])


# ---------------------------------------------------------------- sums
def of_sum(*bands, plus=0, over=1, below='none', a=MILLION, b=1):
    return of('sum', tests=[], bands=bands, plus=plus, over=over, below=below, a=a, b=b)


ALBEDO = [*zip((356, 130, 373, 85, 72), (9_000, 9_500, 10_000, 9_000, 20_000))]
check_that('25', of_sum(*((w, x, [L], 'none') for w, x in ALBEDO), plus=-18, over=1_016), (63_076, 0))
check_that('25 without L', of_sum(*((w, x, [], 'none') for w, x in ALBEDO), plus=-18, over=1_016, a=1), (10_211, 0))
check_that('26', of_sum((-2, 5, [], 'none'), plus=1, over=2, a=1), (-4, 0))
check_that('26 weight 0', of_sum((0, M, [], 'none')), (M, 3))
check_that('27', [of_sum((1, M, [], 'none'), (1, -1, [], ONE)), of_sum((1, -1, [], 'none'), (1, 2, [], ONE))], [(M, 3), (M, 4)])

# ---------------------------------------------------------------- refusals
TEST = (0, 16, [0])
check_that('28', [of('clear', tests=tests) for tests in ([TEST] * 5, [(0, 0, [])], [(0, 0, [0] * 17)], [(0, 0, [0] * 16)], [(65_536, 0, [0])], [(0, -1, [0])])],
           ['Size', 'Size', 'Size', (0, [0]), 'Test', 'Test'])
UNIT = ('back', 1, 0, BILLION)
check_that('29 lines', [of_band(1, *[HALF] * 4), of_band(8, *[HALF] * 3), of_band(1, ('forth', 0, 0, 1))], ['Size', (MILLION, 0), 'Line'])
check_that('29 limits', [of_band(1, limits=(1, 0, 1)), of_band(1, limits=(1, 1, 1))], ['Limits', (MILLION, 0)])
check_that('29 x', of_band(BILLION + 1), 'Value')
check_that('29 bands', [of_sum(), of_sum(*[(1, 1, [], 'none')] * 9), of_sum((1, 1, [], 'none'), over=0), of_band(1, a=0)], ['Size', 'Size', 'Weight', 'Scale'])
check_that('29 10^36', of_band(BILLION, *[UNIT] * 3, a=1), (10**36, 0))
check_that('29 10^45', of_band(BILLION, *[UNIT] * 3, a=BILLION), (10**45, 0))
check_that('30 tests and lines', of_index(D, stored(1, *[HALF] * 5), 1, tests=[(65_536, 0, [0])]), 'Size')
check_that('30 x and m', of_band(BILLION + 1, ('forth', 0, 0, 1)), 'Value')
check_that('30 not clear and m', of_index(D, stored(1, ('forth', 0, 0, 1)), 1, tests=[(16, 16, [0])]), 'Line')

# ---------------------------------------------------------------- the bounds of the tanh
for x in (Fraction(1, 10**18), Fraction(1, 7), Fraction(1, 4), Fraction(1), Fraction(23, 2), Fraction(39), Fraction(41), Fraction(128), Fraction(10**18)):
    low, high = bounds_of_tanh(x, 256)
    under, over = tanh_between(x)
    check_that(f'the bounds of tanh({x}) are close, and meet the others', low < high <= low + Fraction(1, 2**240) and low <= over and under <= high, True)

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
