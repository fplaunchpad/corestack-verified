"""The worked examples of rule_6.md, with all their figures. Prints which agree."""
import sys

from image_fits import *

good = bad = 0
M = None
MILLION = 10**6


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


# ---------------------------------------------------------------- the series
OWN = [(0, 3, 1), (32, 2, 2)]                            # days, not times
MODIS = [(0, 6000, 0), (16, 4500, 0), (32, 3000, 1)]
GIVEN = {'first': 0, 'last': 32, 'step': 16, 'length': 16, 'end': 'whole', 'before': 8, 'after': 8, 'quality': 'median',
         'fit_to': 3, 'least': 2, 'zero': 'none', 'a': MILLION, 'b': 1}


def at(images):
    """With the time of the beginning of the day in place of the day."""
    return [(day * DAY, *rest) for day, *rest in images]


def series(own=OWN, modis=MODIS, late=(), **changes):
    """The answers of the dates and that of the series, or the name of the refusal. `late` has
    own images with a time."""
    found = answer({'question': 'filled', **GIVEN, 'own': at(own) + [*late], 'modis': at(modis), **changes})
    if 'refused' in found:
        return found['refused']
    return [tuple(each) for each in found['dates']], (found['pairs'], found['because'], found['sign'], found['square'])


def day16(*images):
    """MODIS with these images in place of that of day 16."""
    return [MODIS[0], *images, MODIS[2]]


def date(k, *arguments, **changes):
    return series(*arguments, **changes)[0][k]


NOTHING, NO_LINE = (M, 2, M, 0), (M, 3, M, 0)
check_that('1', series(), ([(500_000, 0, 10, 1), (250_000, 1, 8, 0), (0, 0, 10, 1)], (2, 0, 1, MILLION)))
check_that('1 in another order', series(OWN[::-1], MODIS[::-1]), series())
check_that('2', [date(1, modis=day16((16, 4500, g))) for g in (1, 2, 3, M)], [(250_000, 1, mark, 0) for mark in (5, 2, 2, 2)])
for g, expected in (1, (10, 5)), (3, (10, 2)):
    check_that(f'3 q = {g}', [date(1, modis=day16((10, 4000, 0), (20, 5000, g)), quality=quality) for quality in ('median', 'worst')],
               [(250_000, 1, mark, 0) for mark in expected])
check_that('4 day 8', date(1, modis=day16((8, 4500, 0))), (250_000, 1, 8, 0))
check_that('4 day 24', series(modis=day16((24, 3000, 1)))[0], [(500_000, 0, 10, 1), NOTHING, (0, 0, 10, 1)])
check_that('4 a millisecond before day 32', date(1, late=[(32 * DAY - 1, 1, 1)]), (0, 0, 10, 1))
check_that('4 at day 32', date(1, late=[(32 * DAY, 2, 2)]), (250_000, 1, 8, 0))
check_that('5 two', date(0, OWN + [(1, 1, 3)]), (0, 0, 10, 2))
check_that('5 three', date(0, OWN + [(1, 1, 3), (15, 9, 1)]), (500_000, 0, 10, 3))
check_that('6', series(OWN[:1]), ([(500_000, 0, 10, 1), NO_LINE, NO_LINE], (1, 1, M, M)))
check_that('7', series(modis=[(day, 6000, g) for day, _, g in MODIS]), ([(500_000, 0, 10, 1), NO_LINE, (0, 0, 10, 1)], (2, 2, M, M)))
check_that('8', series([OWN[0], (32, 3, 1)]), ([(500_000, 0, 10, 1), (500_000, 1, 8, 0), (500_000, 0, 10, 1)], (2, 0, 0, M)))
check_that('9', series(OWN[:1], MODIS[:1])[0][1:], [NOTHING] * 2)
check_that('9 a quality alone', date(1, OWN[:1], MODIS[:1] + [(16, M, 0)]), NOTHING)
check_that('10 falling', series([(0, 2, 2), (32, 3, 1)]), ([(0, 0, 10, 1), (250_000, 1, 8, 0), (500_000, 0, 10, 1)], (2, 0, -1, MILLION)))
check_that('10 outside', date(1, modis=day16((16, 12_000, 0))), (1_500_000, 1, 8, 0))
check_that('11 0, 0', [date(1, OWN + [(16, 0, 0)], zero=zero) for zero in ('none', 'zero')], [(250_000, 1, 8, 0), (0, 0, 10, 1)])
check_that('11 5, -1', [date(1, OWN + [(16, 5, -1)], zero=zero) for zero in ('none', 'zero')], [(250_000, 1, 8, 0)] * 2)
check_that('12', series(end='cut'), ([(500_000, 0, 10, 1), NO_LINE, NO_LINE], (1, 1, M, M)))
check_that('13 fit to 0', series(fit_to=0)[1], (1, 1, M, M))
check_that('13 least 3', series(least=3)[1], (2, 1, M, M))
found = series([(0, 11, 9), (16, 13, 7), (48, 12, 8)], [(16 * k, k + 1, 0) for k in range(4)], last=48)
check_that('14', (found[0][2], found[1]), ((214_286, 1, 8, 0), (3, 0, 1, 107_143)))
check_that('14 the own values', [each[0] for each in found[0][:2] + found[0][3:]], [100_000, 300_000, 200_000])
check_that('14 E, C, slope and offset', line([(1, Fraction(1, 10)), (2, Fraction(3, 10)), (4, Fraction(2, 10))])[:2], (Fraction(3, 140), Fraction(15, 100)))
check_that('15', series([], []), ([NOTHING] * 3, (0, 1, M, M)))

# ---------------------------------------------------------------- the profile


def of_rings(rings, threshold, start='third', degree=8, inner=100, apart=50, a=1, b=1):
    found = answer({'question': 'profile', 'rings': rings, 'threshold': threshold, 'degree': degree, 'start': start,
                    'inner': inner, 'apart': apart, 'a': a, 'b': b})
    return found.get('refused') or tuple(found.values())


FALL = [100_000 - 1000 * i for i in range(29)]
NONE = (M, 2, 0, M)
check_that('16 the slopes', slopes_of_pieces(smooth(FALL, 8)), [-1000] * 10)
check_that('16', [of_rings(FALL, t) for t in (3000, 6000, 6001, 7000, 7001)], [(1450, 0, 1, 7000)] * 2 + [(1450, 0, 0, 7000)] * 2 + [NONE])
check_that('16 first and best', [of_rings(FALL, 7001, start) for start in ('first', 'best')], [(1450, 0, 0, 9000)] * 2)
check_that('16 rising', of_rings(FALL[::-1], 3000), NONE)
STEPS = [60, 50, 40, 30, 30, 30, 30, 20, 10]
check_that('17 the slopes', slopes_of_pieces(smooth(STEPS, 8)), [-10, 0, -10])
check_that('17', [of_rings(STEPS, 10, 'first'), of_rings(STEPS, 11, 'first'), of_rings(STEPS, 10)], [(400, 0, 1, 10), (M, 2, 1, M), (M, 2, 1, M)])
ONE = [40, 40, 40, 30, 30, 30, 30]
check_that('18', [of_rings(ONE, t, 'first') for t in (3, 4)], [(250, 0, 0, 3), NONE])
FAR = [0] * 6 + [-28]
check_that('19', [of_rings(FAR, t, 'first', degree) for t, degree in ((3, 1), (3, 8), (1, 0))], [(250, 0, 0, 3), NONE, NONE])
check_that('20', of_rings([5, 4, 3, 2], 1, 'best'), NONE)
check_that('21', [of_rings(FALL[:-1] + [M], 3000), of_rings([-MILLION] * 29, 3000)], [(M, 1, M, M), NONE])

# ---------------------------------------------------------------- the cells


def of_cells(*pairs, cell=100, least=3, ratio=(10_000, 1), area=(1, 1)):
    """The seven figures in the order of section 6, with M1, M2 and M3 as words."""
    found = answer({'question': 'cells', 'pairs': pairs, 'cell': cell, 'least': least, 'ratio': ratio, 'area': area})
    return found.get('refused') or [v if not reason else f'M{reason}' if v is None else (v, reason)
                                    for v, reason in (found[name] for name in ('slope', 'offset', 'square', 'middle slope', 'middle offset', 'error', 'percent'))]


check_that('22', of_cells((1, 1), (2, 3), (4, 2), cell=40), [2143, 2, 1071, 3333, 1, 1, 250])
check_that('22 the line', line([(1, 1), (2, 3), (4, 2)]), (Fraction(3, 14), Fraction(3, 2), Fraction(9, 84)))
check_that('23', of_cells((0, 0), (0, 4), (2, 2), (2, 8)), [15_000, 2, 2571, 15_000, 2, 2, 200])
check_that('24', [of_cells((5, 1), (5, 2), (5, 4)), of_cells((1, 3), (2, 3), (4, 3)), of_cells(*[(5, 3)] * 3)],
           [['M2'] * 5 + [3, 300], [0, 3, 'M3', 0, 3, 1, 100], ['M2'] * 5 + [2, 200]])
check_that('25', [of_cells((1, 2), (2, 4)), of_cells((1, 2), (2, 4), least=2), of_cells((5, 6))],
           [['M1'] * 5 + [2, 150], [20_000, 0, 10_000, 20_000, 0, 2, 150], ['M1'] * 5 + [1, 100]])
check_that('26', of_cells((1, 1), (2, 2), (3, 3), (4, 4), (5, 50)), [100_000, -18, 5525, 10_000, 0, 0, 0])
check_that('27', of_cells((10, 20), (20, 40), (30, 60)), [20_000, 0, 10_000, 20_000, 0, 20, 2000])

# ---------------------------------------------------------------- refusals
BAD, BAD_BAND, END = LARGE + 1, LARGEST_BAND + 1, LAST_TIME + 1
check_that('28', [series([], [], first=5, last=4), series([], step=0, modis=[(-1, 0, 4)]), series([], [], last=400, step=1)], ['Dates', 'Dates', 'Size'])
check_that('28 400 dates', len(series([], [], last=399, step=1)[0]), 400)
check_that('29', [answer({'question': 'filled', **GIVEN, 'own': own, 'modis': modis}) for own, modis in
                  (([], [(0, 1, 0)] * 10_001), ([(0, 1, 1)] * 10_001, []), ([(-1, 1, 1)], []), ([], [(END, 1, 0)]))],
           [{'refused': name} for name in ('Size', 'Size', 'Time', 'Time')])
check_that('30 ranges', [series([(900, M, BAD_BAND)]), series(modis=[(900, BILLION + 1, M)]), series(modis=[(900, M, 4)])], ['Value', 'Value', 'Quality'])
check_that('30 accepted', date(0, [(0, M, LARGEST_BAND)], []), NOTHING)
check_that('30 the limit on both sides', [series([(0, *bands)], []) for bands in ((-BAD_BAND, 1), (1, -BAD_BAND), (BAD_BAND, 1))], ['Value'] * 3)
check_that('30 both bands at the limit', date(0, [(0, LARGEST_BAND, LARGEST_BAND)], []), (0, 0, 10, 1))
check_that('30 both empty', [series([], [], fit_to=4), series([], [], least=1), series([], [], b=0)], ['Quality', 'Least', 'Scale'])
check_that('30 three at once', answer({'question': 'filled', **GIVEN, 'own': [(-1, BAD_BAND, 1)], 'modis': [(0, 1, 4)]}), {'refused': 'Time'})
check_that('31 size and value', [of_rings([1, 2, 3], 1), of_rings([M] * 65, 0), of_rings([M, 1, 2, BAD], 0)], ['Size', 'Size', 'Value'])
check_that('31 the others', [of_rings([M] * 4, 0), of_rings([M] * 4, 1, degree=13), of_rings([M] * 4, 1, apart=0), of_rings([M] * 4, 1, a=0)],
           ['Threshold', 'Degree', 'Rings', 'Scale'])
check_that('32 size and value', [of_cells(cell=0), of_cells(*[(0, 0)] * 1001), of_cells((0, BAD), cell=0)], ['Size', 'Size', 'Value'])
check_that('32 the others', [of_cells((0, 0), cell=0), of_cells((0, 0), least=1), of_cells((0, 0), area=(0, 1))], ['Area', 'Least', 'Scale'])

# ---------------------------------------------------------------- four more


def of_two(g, h, fit_to):
    """Example 1 with two images of MODIS at day 32, of these qualities."""
    return series(modis=[*MODIS[:2], (32, 3000, g), (32, 3000, h)], fit_to=fit_to)


NO_PAIR = ([(500_000, 0, 10, 1), NO_LINE, (0, 0, 10, 1)], (1, 1, M, M))
check_that('33 1 and 2 around `fit to` 1', of_two(1, 2, 1), NO_PAIR)
check_that('33 0 and 2, and 1 and 2 with `fit to` 2', [of_two(0, 2, 1), of_two(1, 2, 2)], [series()] * 2)
check_that('33 0 and 1, and 2 and 3', [of_two(0, 1, 0), of_two(2, 3, 2)], [NO_PAIR] * 2)
EQUAL = [30, 20, 10, 0, 20, 40, 60, 50, 40, 30, 30, 30, 30]
check_that('34 the slopes', slopes_of_pieces(smooth(EQUAL, 12)), [-10, 20, -10, 0])
check_that('34', [of_rings(EQUAL, 10, start, 12) for start in ('best', 'third')], [(250, 0, 0, 10), (550, 0, 0, 10)])


def bend(n):
    return [-i * i for i in range(n)]


check_that('35 the slopes', slopes_of_pieces(smooth(bend(26), 8)), [-(6 * j + 3) for j in range(8)] + [-49])
check_that('35 25 rings', [of_rings(bend(25), t) for t in (180, 181)], [(M, 2, 1, M), NONE])
check_that('35 26 rings', [of_rings(bend(26), t) for t in (180, 181)], [(1300, 0, 1, 180), NONE])
BANDS = [(95_760 * 105_681, 5_240 * 100_450), (100_397_030_317_560, 5_022_524_108_000), (432_983_095_695_210_240, 156_304_976_752_715_680)]
check_that('36 the products', BANDS[0], (10_120_012_560, 526_358_000))
check_that('36', [date(0, [(0, p, q)], [])[0] for p, q in BANDS], [901_120, 904_714, 469_513])

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
