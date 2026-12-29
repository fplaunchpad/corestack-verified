"""The worked examples of rule_7.md, with all their figures, and at the end the bounds of the
gamma method against each other and against those of made_up.py, which come another way.
Prints which agree."""
import sys

from image_scores import *
from image_scores import by_the_curve, by_the_series, terms_of_the_curve
from made_up import gamma_share, normal_share

good = bad = 0
M = None


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def of(question, **arguments):
    """The parts of the answer in their order, or the name of the refusal."""
    found = answer({'question': question, **arguments})
    return found.get('refused') or tuple(found.values())


# ---------------------------------------------------------------- rain
def of_rain(x, past, method='deviation', weights=(1,), days=None, now=None, windows=None, **more):
    """Without `days`, each past window and at the end `now` is one day with the rain that is given."""
    if days is None:
        days = [(i, v if isinstance(v, tuple) else (v,)) for i, v in enumerate([*past, x])]
        now, windows = (len(past), len(past) + 1), [(i, i + 1) for i in range(len(past))]
    return of('rain', **{'weights': list(weights), 'days': days, 'now': now, 'past': windows, 'method': method, 'least': 3, 'spread': 'n', 'a': 100, 'b': 1, **more})


def scores(xs, past, method='deviation', **more):
    return [of_rain(x, past, method, **more)[0] for x in xs]


EIGHT = (2, 4, 4, 4, 5, 5, 7, 9)
THREE = (10, 20, 30)
check_that('1', of_rain(9, EIGHT), (200, 0, 8, 8))
check_that('1 others', scores((5, 2), EIGHT), [0, -150])
check_that('1 n-1', of_rain(9, EIGHT, spread='n-1')[0], 187)
check_that('2', scores((4, 6, 3, 7, 2, 8), EIGHT, a=1), [0, 1, -1, 1, -1, 2])
check_that('3', [of_rain(5, (3, 3, 3)), of_rain(3, (0, 0, 3)), of_rain(5, (3, 4))], [(M, 4, 3, 3), (141, 0, 3, 1), (M, 3, 2, 2)])
check_that('4', [of_rain(0, past, 'gamma') for past in ((0, *THREE), (0, 0, 0, *THREE), THREE)], [(-67, 0, 4, 3), (0, 0, 6, 3), (-475, 0, 3, 3)])
check_that('4 much rain', of_rain(10**7, THREE, 'gamma')[0], 475)
low, high, s = Gamma(5, THREE).shape(60)
check_that('5 g and the shape', (nearest(Fraction(low * 1_000, 2**s)), nearest(Fraction(high * 1_000, 2**s))), (5_376, 5_376))
FIVE = (5, 10, 20, 30, 60)
check_that('5', scores(FIVE, THREE, 'gamma'), [-246, -129, 14, 115, 324])
check_that('5 times 100', scores([100 * v for v in FIVE], [100 * v for v in THREE], 'gamma'), [-246, -129, 14, 115, 324])
check_that('5 a dry year', scores(FIVE, (0, *THREE), 'gamma'), [-66, -46, 43, 132, 332])
check_that('6', [of_rain(x, past, 'gamma') for x, past in ((5, (0, 0, 0, 10, 20)), (5, (0, 10, 10, 10)), (0, (0, 10, 10, 10)), (0, (0, 10, 10)))],
           [(M, 3, 5, 2), (M, 4, 4, 3), (M, 4, 4, 3), (M, 3, 3, 2)])
for method in ('gamma', 'deviation'):
    check_that(f'7 {method}', [of_rain(x, past, method) for x, past in ((M, (M, 10, 20)), (5, (M, 10, 20)), (5, (*THREE, M)))],
               [(M, 1, 2, 2), (M, 2, 2, 2), (M, 2, 3, 3)])
check_that('8', [of_rain(x, ((4, 0), (1, 1), (2, 4)), weights=(1, 3), a=1_000) for x in ((1, 2), (1, M))], [(-71, 0, 3, 3), (M, 1, 3, 3)])
check_that('9', [of_rain(0, (), days=days, now=(5, 6), windows=windows) for days, windows in (([], [(0, 1)]), ([(0, (1,)), (5, (1,))], [(0, 2)]))],
           [(M, 1, 0, 0), (M, 2, 0, 0)])


# ---------------------------------------------------------------- greenness
A, B, C = (2, 3), (3, 7), (1, 4)                         # indices of 0.2, 0.4 and 0.6: red and near infrared
NOTHING = (M, M)


def image(bands, third='red', quality=0):
    red, near = bands
    return red, near, red if third == 'red' else third, quality


def of_green(*pixels, weights=None, images=None, windows=None, **more):
    """A pixel is a list of images, one for each window of 8 days."""
    count = len(pixels[0]) if pixels else 0
    return of('greenness', **{
        'weights': list(weights or [1] * len(pixels)), 'images': [8 * i for i in range(count)] if images is None else images,
        'pixels': [[each if len(each) == 4 else image(each) for each in pixel] for pixel in pixels],
        'windows': [(8 * i, 8 * i + 8) for i in range(count)] if windows is None else windows, 'inside': 4, 'third': 'shortwave', 'lo': 0,
        'hi': 16_000, 'zero': 'none', 'clouds': 'last', 'figure': 'largest', 'past_clouds': 'count', 'least': 2, 'flat': 'none', 'one': 'other',
        'gone': 'leave', 'round': 'down', 'a': 100, 'b': 1, **more})


NO = (M, 1, 0, 0)
FIRST = [A, C, B]
check_that('10', [of_green(FIRST), of_green([A, B, C]), of_green([C, B, A])], [(5_000, 0, 1, 0), (10_000, 0, 1, 0), (0, 0, 1, 0)])
check_that('11', of_green([image(A, 2), image(C, 0), image(B, 3)]), (2_500, 0, 1, 0))
ONE_BAND = [image(each, M) for each in FIRST]
check_that('12', [of_green(ONE_BAND), of_green(ONE_BAND, one='none')], [(5_000, 0, 1, 0), NO])
check_that('13', [of_green([B, B, B]), of_green([B, B, B], flat='zero'), of_green([B], flat='zero'), of_green([B], flat='zero', least=1)],
           [NO, (0, 0, 1, 0), NO, (0, 0, 1, 0)])
check_that('14', [of_green([A, C, NOTHING]), of_green([A, NOTHING, B])[0], of_green([A, NOTHING, B], least=3)], [NO, 10_000, NO])
PIXEL_B, PIXEL_C = [(1, 1), C, A], [NOTHING] * 3
check_that('15 pixel B', of_green(PIXEL_B)[0], 3_333)
check_that('15', [of_green(FIRST, PIXEL_B), of_green(FIRST, PIXEL_B, round='nearest')[0], of_green(FIRST, PIXEL_B, weights=(3, 1))],
           [(4_166, 0, 2, 0), 4_167, (4_583, 0, 4, 0)])
check_that('15 a pixel without a value', [of_green(FIRST, PIXEL_C, weights=(1, 3), gone=gone) for gone in ('leave', 'zero')], [(5_000, 0, 1, 0), (1_250, 0, 1, 0)])
check_that('15 none has a value', of_green(PIXEL_C, PIXEL_C, gone='zero'), NO)
CLOUDY = [A, image(C, quality=1), B]
check_that('16', [of_green(CLOUDY)[0], of_green(CLOUDY, past_clouds='leave')[0], of_green(CLOUDY, clouds='never')[0]], [5_000, 10_000, 10_000])
CLOUDY = [A, B, image(C, quality=1)]
check_that('17', [of_green(CLOUDY), of_green(CLOUDY, past_clouds='leave'), of_green(CLOUDY, clouds='never'), of_green(CLOUDY, clouds='all')],
           [(10_000, 0, 1, 1), (10_000, 0, 1, 1), NO, (10_000, 0, 1, 0)])
TWO = dict(windows=[(0, 8), (8, 16), (16, 32)])
check_that('18', [of_green([A, C, A, image(C, quality=4)], **TWO, **more)[0] for more in ({}, {'clouds': 'all'}, {'clouds': 'all', 'figure': 'mean'})],
           [0, 10_000, 5_000])
check_that('19', [of_green([image(B, quality=q)], clouds='never', flat='zero', least=1) == (0, 0, 1, 0) for q in (0, 3, 8, 1, 2, 4, 1_024, 65_535, M)],
           [True] * 3 + [False] * 6)


def inside_from(f, **more):
    return of_green([A, C, B], images=[0, 8, f], windows=[(0, 8), (8, 16), (24, 32)], **more)


check_that('20', [inside_from(f) for f in (20, 28, 19, 29)], [(5_000, 0, 1, 0)] * 2 + [NO] * 2)
check_that('20 start', [inside_from(f, inside='start')[1] for f in (24, 31, 20, 32)], [0, 0, 1, 1])
check_that('21', [of_green([A, x, B])[0] for x in (image((-1, 3)), (4_000, 16_000), (4_001, 16_001), (0, 0))], [10_000, 5_000, 10_000, 10_000])
check_that('21 zero', of_green([B, (0, 0), A], zero='zero')[0], 5_000)
check_that('22', [of_green(FIRST, third='green')[0], of_green([A, C, C], third='green')], [5_000, (0, 0, 1, 0)])

# ---------------------------------------------------------------- refusals
FAR = [(200, 201)]


def of_days(days=(), weights=(1,), now=(0, 1), windows=FAR, **more):
    return of_rain(0, (), days=list(days), weights=weights, now=now, windows=windows, **more)


check_that('23 sizes', [of_days(weights=()), of_days([(0, (1,))], windows=[]), of_days(windows=[]), of_days(windows=FAR * 201), of_days([(0, (1,))], windows=FAR * 201)],
           ['Size'] * 5)
check_that('23 windows', [of_days(now=(5, 5)), of_days(now=(0, 367)), of_days(windows=[(84_000, 84_006)])], ['Window'] * 3)
check_that('24', [of_days([(3, (1,)), (3, (1,))]), of_days([(9, (10**7 + 1,))]), of_days([(0, (M, -1))], weights=(1, 0))], ['Day', 'Rain', 'Rain'])
for method in ('gamma', 'deviation'):
    check_that(f'24 no day of rain, {method}', [of_days(weights=(0,), method=method), of_days(least=1, method=method), of_days(a=1_001, method=method)],
               ['Weight', 'Least', 'Scale'])
check_that('25', [of_green(windows=[(0, 8)]), of_green([], windows=[(0, 8)]), of_green([], windows=[]), of_green(*[[(M, M, M, M)] * 1_001] * 1_000)],
           ['Size', NO, 'Size', 'Size'])
check_that('25 windows', [of_green([], windows=[(0, 8)], inside=9), of_green([], windows=[(5, 5)])], ['Window'] * 2)
EMPTY = (M, M, M, M)
check_that('26 a day twice', of_green([EMPTY, EMPTY], images=[8, 8]), 'Day')


def outside_the_window(each, **more):
    return of_green([each], windows=[(100, 108)], **more)


check_that('26 outside', [outside_the_window((*two, 32_768, 0)) for two in ((1, 1), (M, M))] + [outside_the_window((M, M, M, 65_536)), outside_the_window(
    (M, M, M, -1), clouds='all'), outside_the_window((M, M, 32_768, 65_536))], ['Band', 'Band', 'Quality', 'Quality', 'Band'])
check_that('26 no image', [of_green([], windows=[(0, 8)], **more) for more in ({'lo': 1, 'hi': 0}, {'weights': [0]}, {'least': 0}, {'b': 0})],
           ['Band', 'Weight', 'Least', 'Scale'])

# ---------------------------------------------------------------- figures in the text of section 2
check_that('the score of the cuts', [of_rain(x, THREE, 'gamma', a=1_000)[0] for x in (0, 10**7)], [-4_753, 4_753])
check_that('two neighbouring e are 5 · 10^-8 apart', all(
    bounds_of_normal(2 * k + 1, 200, 96)[0] - bounds_of_normal(2 * k - 1, 200, 96)[1] >= 5 * 2**96 // 10**8 for k in range(-474, 475)), True)

# ---------------------------------------------------------------- the bounds
UNIT = 1 << 128
for alpha in (Fraction(1, 20), Fraction(9, 10), Fraction(5_376, 1_000), 100, 9_999, 10_001, 30_000, 10**12, 10**45):
    for turn in (-3, 0, Fraction(1, 2), 4):              # y = α + turn · √α, or a part of it
        root = Fraction(isqrt(floor(alpha * 4**160)), 2**160)
        y = alpha + turn * root if alpha > 10 else alpha * Fraction(3)**turn if turn != Fraction(1, 2) else alpha * 2
        shape, small = floor(alpha * 2**320), floor(y * 2**320)
        found = [bounds_of_gamma(shape, small, 320, 128)]
        if 10_000 < alpha < 100_000:
            found = [by_the_series(shape, small, 320, 128), by_the_curve(shape, small, 320, 128, terms_of_the_curve(shape, 320, 144))]
        other = gamma_share(Fraction(shape, 2**320), Fraction(small, 2**320))
        check_that(f'P({float(alpha):g}, {float(y):g}) is close, and is that of made_up.py',
                   all(high - low <= 4 and Fraction(low - 4, UNIT) <= other <= Fraction(high + 4, UNIT) for low, high in found), True)
for e in (Fraction(-475, 100), Fraction(-3, 2), Fraction(1, 10**9), Fraction(1, 3), Fraction(2), Fraction(19, 4)):
    low, high = bounds_of_normal(e.numerator, e.denominator, 128)
    check_that(f'N({e}) is close, and is that of made_up.py', high - low < 2**20 and Fraction(low - 4, UNIT) <= normal_share(e) <= Fraction(high + 4, UNIT), True)

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
