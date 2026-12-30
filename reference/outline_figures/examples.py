"""The worked examples of sections 2, 3 and 8 of rule_3.md. Prints which agree."""
import sys

from outline_figures import answer

M = None
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def u(v):
    """Degrees, a text or a whole number, in units."""
    whole, _, part = str(v).partition('.')
    return int(whole + part.ljust(15, '0'))


def ring(*corners):
    return [[u(x), u(y)] for x, y in corners]


def around(west, south, east, north):
    return ring((west, south), (east, south), (east, north), (west, north))


def box(*sides):
    return [[around(*sides)]]


def ask(q, **more):
    found = answer({**q, **more})
    return found.get('refused') or found['answer']


# ------------------------------------------------ section 2

ONE, TWO = box(0, 0, 10, 10), box(10, 0, 20, 10)
SIDES = {'question': 'sides', 'axis': 'single', 'watersheds': [ONE, TWO]}


def look(*places, **more):
    got = ask(SIDES, places=[M if p is M else [u(p[0]), u(p[1])] for p in places], **more)
    return got if type(got) is str else got['sides']


def known(*its):
    return [[v, 0] for v in its]


EIGHT = (12, 7), (12, 3), (8, 3), (8, 7), (10, 9), (12, 5), (10, 5), M
check_that('2, the centre', ask(SIDES, places=[])['centre'], [u(10) // 10**6, u(5) // 10**6])
check_that('2.1', look(*EIGHT), known(2, 4, 6, 8, 1, 3, 0) + [[M, 4]])
check_that('2.1 with `centre`', look(*EIGHT, axis='centre'), known(2, 4, 6, 8, 0, 0, 0) + [[M, 4]])
THIRD = [[[ring((0, 0), (1, 0), (0, 1))]]]
check_that('2.2', look(('0.3333333332', '0.5'), watersheds=THIRD), known(8))
check_that('2.2, the centre', ask(SIDES, places=[], watersheds=THIRD)['centre'], [333_333_333] * 2)
check_that('2.3', look((5, 5), M, watersheds=[[[ring((0, 0), (10, 10))]]]), [[M, 5]] * 2)
check_that('2.3, the centre', ask(SIDES, places=[], watersheds=[[[ring((0, 0), (10, 10))]]])['centre'], M)
check_that('2.4', look((6, 7), watersheds=[ONE, box(5, 0, 11, 10)]), known(8))
check_that('2.4, the centre', ask(SIDES, places=[], watersheds=[ONE, box(5, 0, 11, 10)])['centre'], [6_125_000_000, 5_000_000_000])
FAR = [ONE, box(20, 0, 30, 20)]
check_that('2.5', look((15, 15), watersheds=FAR), known(8))
check_that('2.5, the centre', ask(SIDES, places=[], watersheds=FAR)['centre'], [18_333_333_333, 8_333_333_333])
check_that('2.6', look(*[M] * 9_999, (12, 7)), [[M, 4]] * 9_999 + known(2))
check_that('2.7', [look((8, 7), watersheds=its) for its in ([ONE], [ONE, TWO])], [known(2), known(8)])

# ------------------------------------------------ section 3

SQUARE = box(78, '13.495', '78.01', '13.505')
FORM = {'question': 'compactness', 'area': 'drawn', 'outline': SQUARE, 'stored': M}


def three(outline, **more):
    got = ask(FORM, outline=outline, **more)
    return got if type(got) is str else (got['compactness'][0], got['perimeter'], got['area'])


got = ask(FORM)
check_that('3, the scales of the square', [got['centre'], got['kx'], got['ky']], [[78_005_000_000, 13_500_000_000], 108_263_475, 110_634_813])
check_that('3.1', three(SQUARE), (113, 4_377_966, 11_977_709_245))
check_that('3.2', [ask(FORM, area='stored', stored=v)['compactness'] for v in (12_051_186_634, 12_051_186_635, 0, M, 10**14)], [[113, 0], [112, 0], [M, 5], [M, 4], [1, 0]])
check_that('3.3', three(box(78, '13.495', '78.005', '13.505') + box('78.005', '13.495', '78.01', '13.505')), (170, 6_590_662, 11_977_709_245))
check_that('3.4', three([SQUARE[0] + [around('78.004', '13.498', '78.006', '13.502')]]), (153, 5_696_098, 11_019_492_505))
check_that('3.5, a triangle', three([[ring((78, '13.495'), ('78.01', '13.495'), ('78.01', '13.505'))]]), (136, 3_736_931, 5_988_915_769))
steps = [corner for i in range(10) for corner in ((f'78.00{i}', f'13.{495 + i}'), (f'78.00{i}', f'13.{496 + i}'))]
check_that('3.5, ten steps', three([[ring(*steps, ('78.01', '13.505'), ('78.01', '13.495'))]]), (152, 4_377_979, 6_587_801_231))
LINE = [[ring((78, 13), (79, 14))]]
check_that('3.6', three(LINE), 'Centre')

# ------------------------------------------------ section 8

OUT = box(78, '59.9', 79, '60.001')
check_that('7.1', look(axis='north', watersheds=[OUT]), 'Argument')
check_that('7.2', look(watersheds=[OUT]), 'Range')
check_that('7.3', look((78, '60.001')), 'Range')
check_that('7.4', three(LINE, stored=10**14 + 1), 'Range')

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
