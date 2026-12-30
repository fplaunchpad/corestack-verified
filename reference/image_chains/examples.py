"""The worked examples of rule_9.md, section 7, and a few more. Prints which agree."""
import sys
from fractions import Fraction

from image_chains import DAY, answer, bounds_of_tanh, first_day, may_be_undecided, year_of

M = None
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def result(q):
    found = answer(q)
    if 'refused' in found:
        return found['refused']
    return found['windows'][0] if len(found.get('windows', [])) == 1 else found


ALL = {'way': 'one', 'from': 0, 'to': 1}
PLAIN = {'masks': [], 'p': [], 'q': [], 'limits': M}
REFLECT = ['forth', 275, -2_000_000, 10_000_000]
OLI = {'masks': [], 'p': [['back', 114_061, -1_630, 100_000]], 'q': [['back', 101_991, -210, 100_000]], 'limits': M}
MSI = [['back', 100_450, -760, 100_000]], [['back', 105_681, -240, 100_000]]
UNIT4 = ['forth', 1, 0, 10_000]


def of(*images, question='figures', sensor=PLAIN, **more):
    """An image is (p, q), or (p, q, its quality numbers), or with a time as the fourth."""
    q = {'question': question, 'windows': ALL, 'zone': 0, 'sensors': [sensor], 'images': [[(*image, 0)[3] if len(image) > 3 else 0, 1, list(image[2]) if len(image) > 2 else [], image[0], image[1]] for image in images],
         'below': 'none', 'zero': 'none', 'a': 10**6, 'b': 1}
    if question == 'figures':
        q['what'] = 'median'
    return result({**q, **more})


def index_of(*images, **more):
    return of(*images, question='means', **more)


check_that('1', [of((3, 1), (2, 1)), of((3, 1), (2, 1), a=1)], [[416_667, 0, 2, 2], [0, 0, 2, 2]])
check_that('2', of((3, 1), (3, 1), (1, 1), what='mean', a=1), [0, 0, 3, 3])
FIVE = (3, 1), (M, 1), (-1, 3), (0, 0), (2, 1)
check_that('3', [of(*FIVE), of(*FIVE, zero='zero')], [[416_667, 0, 5, 2], [333_333, 0, 5, 3]])
check_that('3 mask 16', of((3, 1, [0]), (2, 1, [16]), (2, 1, [M]), (1, 1, [8]), sensor={**PLAIN, 'masks': [16]}), [250_000, 0, 4, 2])
check_that('3 no figure', [of(), of((M, 1), (1, -1))], [[M, 1, 0, 0], [M, 2, 2, 0]])
check_that('3 steps', of((3, 1, [], 0), (2, 1, [], 16 * DAY), (1, 1, [], 32 * DAY), windows={'way': 'steps', 'A': 0, 'B': 32, 'S': 16, 'L': 16, 'end': 'cut'})['windows'], [[500_000, 0, 1, 1], [333_333, 0, 1, 1], [M, 1, 0, 0]])
check_that('4 Landsat 8', of(([10_066_330, 25], [13_421_773, 27]), sensor=OLI), [469_513, 0, 1, 1])
check_that('4 Sentinel-2', [of((3_000, 500), sensor={**PLAIN, 'p': first + MSI[0], 'q': first + MSI[1]})[0] for first in ([UNIT4], [])], [721_290, 726_493])
L8 = {'masks': [63, 2_072], 'p': [REFLECT], 'q': [REFLECT], 'limits': [0, 1, 1]}
check_that('5', of(*((20_000, q, [one, two]) for q, one, two in ((9_000, 64, 0), (7_272, 64, 0), (9_000, 72, 0), (9_000, 64, 8), (9_000, 64, 4))), sensor=L8, what='mean'), [761_006, 0, 5, 2])
check_that('6', [index_of((2, 1), (1, 1)), index_of((2, 1), (1, 1), a=10)], [[200_000, 0, 2, 2, 2], [2, 0, 2, 2, 2]])
check_that('7', [index_of((M, 1), (3, 1)), index_of((-1, 1), (3, 1)), index_of((3, -1)), index_of((0, 0)), index_of((0, 0), zero='zero'), index_of(), index_of((M, 1))],
           [[500_000, 0, 2, 1, 2], [0, 0, 2, 2, 2], [M, 3, 1, 1, 1], [M, 4, 1, 1, 1], [0, 4, 1, 1, 1], [M, 1, 0, 0, 0], [M, 2, 1, 0, 1]])
check_that('7 masks', index_of((3, 1, [32, 0]), (9, 1, [16, 0]), (9, 1, [0, 1]), sensor={**PLAIN, 'masks': [31, 65_535]}), [500_000, 0, 3, 1, 1])
KERNEL = {'what': 'kernel'}
check_that('8', [of((3, 1), **KERNEL), of((1, 0), (2, 1), a=10, **KERNEL)], [[244_919, 0, 1, 1], [4, 0, 2, 2]])
check_that('9', [of((1, 4), (2, 1), (3, 1), **KERNEL), of((1, 1), (2, 2), **KERNEL), of((M, 1), **KERNEL), of(**KERNEL)], [[244_919, 0, 3, 3], [0, 0, 2, 2], [M, 2, 1, 0], [M, 1, 0, 0]])
FORTH = {'masks': [24], 'p': [REFLECT, ['forth', *OLI['p'][0][1:]]], 'q': [REFLECT, ['forth', *OLI['q'][0][1:]]], 'limits': M}
check_that('9 oli forth', of((20_000, 9_000, [0]), sensor=FORTH, **KERNEL), [547_469, 0, 1, 1])


def four(*images, place=(250_000_000, 500_000_000), **more):
    return result({'question': 'cells', 'windows': {'way': 'one', 'from': 0, 'to': 31}, 'place': list(place), 'images': [[d, s, list(each)] for d, s, each in images], 'lo': 0, 'hi': 32_700, 'short': 'leave', 'by': 'start', 'what': 'mean', 'least': 1, 'a': 1, 'b': 1, **more})


CELLS = 80, 160, 80, 160
check_that('10', [four((0, 8, CELLS)), four((0, 8, (80, 160, 80, M))), four((0, 8, (80, 160, 80, 32_701))), four((0, 8, (80, 160, 80, M)), short='none'), four((0, 8, (80, M, M, M)), place=(0, 0), short='none'), four((0, 8, (M,) * 4)), four((31, 8, CELLS))],
           [[13, 0, 1, 8], [11, 0, 1, 8], [11, 0, 1, 8], [M, 2, 0, 0], [10, 0, 1, 8], [M, 2, 0, 0], [M, 1, 0, 0]])
TWO = (0, 8, (10, M, 10, M)), (8, 8, (20, 40, 20, 40))
check_that('11', [four(*TWO, place=(500_000_000, 0), a=8), four(*TWO, place=(500_000_000, 0), a=8, short='none')], [[20, 0, 2, 16], [30, 0, 1, 8]])
check_that('12', four((0, 8, (12,) * 4), (8, 8, (11,) * 4)), [1, 0, 2, 16])
check_that('13', [four((27, 8, CELLS), by='days', what='total'), four((27, 8, CELLS), by='days'), four((27, 8, CELLS), by='days', least=5)], [[50, 0, 1, 4], [13, 0, 1, 4], [M, 3, 1, 4]])

A = 17_348
CROPS = {'question': 'class maps', 'weights': [3, 1], 'groups': [[8, 9, 10, 11]], 'maps': [[2017, [8, 8]], [2018, [6, 8]]], 'A': A, 'length': 364, 'images': [], 'lo': -100, 'hi': 100, 'least': 0, 'a': 1, 'b': 1, 'a2': 1, 'b2': 1}


def dates(*images, **more):
    found = answer({**CROPS, 'images': [[day, list(values)] for day, values in images], **more})
    return found.get('refused') or [[year, *entries[0][:4]] for year, entries in found['images']]


check_that('17', dates(*((A + d, (10, 20)) for d in (0, 364, 365, 728))), [[2017, 13, 0, 2, 4]] * 2 + [[2018, 20, 0, 1, 1]] * 2)
check_that('17 refused', [dates((A + 729, (10, 20))), dates((A - 1, (10, 20)))], ['Map', 'Date'])
check_that('18', [dates((A, (M, 20))), dates((A, (M, M))), dates((A, (M, 20)), maps=[[2017, [M, 6]]]), dates((A, (M, 20)), least=250_001)], [[[2017, 20, 0, 1, 1]], [[2017, M, 3, 0, 0]], [[2017, M, 2, 0, 0]], [[2017, M, 4, 1, 1]]])
check_that('19', dates((A, (5, 4)), weights=[1, 1], b=10), [[2017, 0, 0, 2, 2]])

WRONG = {**PLAIN, 'p': [['forth', 0, 0, 1]]}
check_that('two faults', [of(windows={'way': 'one', 'from': 1, 'to': 0}, sensor=WRONG), of((1, 1, [], -1), sensor=WRONG), of((1, [1, 150], [], -1)), of((1, [1, 150], [65_536]), sensor={**PLAIN, 'masks': [1]}), of((1, [1, 150], [], 5 * DAY), a=0),
                          four((0, 9, CELLS), place=(0, 10**9 + 1)), four((0, 8, (10**7, 1, 1, 1)), (7, 8, CELLS)), four((0, 8, (10**7, 1, 1, 1)), least=0)],
           ['Window', 'Sensor', 'Time', 'Quality', 'Value', 'Place', 'Image', 'Value'])

# More, read from the words.
check_that('days', [first_day(1970, 1), first_day(2017, 7), first_day(2016, 15), first_day(2199, 12) + 30, year_of(17_347), year_of(84_005), year_of(first_day(2018, 1))], [0, A, first_day(2017, 3), 84_005, 2017, 2199, 2018])
check_that('a time at both ends of a window with zone 330', [of((3, 1, [], t), windows={'way': 'one', 'from': 1, 'to': 2}, zone=330)[2] for t in (DAY - 330 * 60_000 - 1, DAY - 330 * 60_000, 2 * DAY - 330 * 60_000 - 1, 2 * DAY - 330 * 60_000)], [0, 1, 1, 0])
check_that('all but 1: just below a half', [of((3, -2), below='use', a=1, b=2, **KERNEL), of((3, -2), below='use', a=3, b=1, **KERNEL)], [[0, 0, 1, 1], [3, 0, 1, 1]])
check_that('reason 5 is allowed', [may_be_undecided({'question': 'figures', 'windows': ALL, 'zone': 0, 'sensors': [PLAIN], 'images': [[0, 1, [], p, q]], 'below': 'use', 'zero': 'none', 'a': 1, 'b': 2, 'what': 'kernel'}) for p, q in ((10, -9), (3, 1))], [[True], [False]])
low, high = (Fraction(v, 2**200) for v in bounds_of_tanh(Fraction(1), 200))
check_that('tanh(1)', high - low < Fraction(1, 2**195) and low - Fraction(1, 10**20) < Fraction('0.76159415595576488812') < high + Fraction(1, 10**20), True)

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
