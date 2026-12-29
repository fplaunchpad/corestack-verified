"""The worked examples of rule_1.md and rule_2.md, with all their figures. Prints which agree."""
import sys
from datetime import date

from images import *

good = bad = 0
M = None


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def day(y, m, d):
    return first_of_month(y, m) + d - 1


def of(question, **arguments):
    return answer({'question': question, **arguments})


# ---------------------------------------------------------------- rule 1, sections 1 and 2
check_that('1.1 nearest', [nearest(Fraction(5, 2)), nearest(Fraction(-5, 2))], [3, -2])
check_that('1.1 day 0 and day 84,005', [day(1970, 1, 1), day(2199, 12, 31)], [0, 84_005])
check_that('1.8 day of 1 July 2022', day(2022, 7, 1), 19_174)
check_that('the calendar against that of Python', [first_of_month(1970, 1 + k) for k in range(230 * 12)],
           [(date(1970 + k // 12, k % 12 + 1, 1) - date(1970, 1, 1)).days for k in range(230 * 12)])


def lengths(way):
    return [end - start for start, end in windows(way, 0)]


check_that('1.8.1 February 2024 and 2100', [lengths(('months', y, 2, 1)) for y in (2024, 2100)], [[29], [28]])
check_that('1.8.1 month 14 of 2022', windows(('months', 2022, 12, 3), 0)[2][0], day(2023, 2, 1))
A = day(2022, 7, 1)
B = day(2023, 6, 30)
check_that('1.8.2 B is A + 364', B, A + 364)
for number, step, by, count, last in (
        ('2', 14, 'cut', 27, [(350, 364), (364, 364)]), ('2', 14, 'whole', 27, [(364, 380)]),
        ('2', 14, 'fit', 25, [(336, 352)]), ('3', 16, 'cut', 23, [(352, 364)]),
        ('3', 16, 'whole', 23, [(352, 368)]), ('3', 16, 'fit', 22, [(336, 352)])):
    found = windows(('steps', A, B, step, 16, by), 0)
    check_that(f'1.8.{number} {by}', (len(found), [(s - A, e - A) for s, e in found[-len(last):]]), (count, last))
check_that('1.8.4 cut', windows(('steps', 10, 10, 16, 16, 'cut'), 0), [(10, 10)])
check_that('1.8.4 fit', windows(('steps', 10, 10, 16, 16, 'fit'), 0), [])
check_that('1.8.4 fit, B = 26', windows(('steps', 10, 26, 16, 16, 'fit'), 0), [(10, 26)])
check_that('1.8.5 months', windows(('months', 2022, 6, 2), 0),
           [(day(2022, 6, 1), day(2022, 7, 1)), (day(2022, 7, 1), day(2022, 8, 1))])
check_that('1.8.5 years', [lengths(('year', y)) for y in (2022, 2023)], [[365], [366]])
TIMES = [0, DAY - 1, DAY, 2 * DAY - 1, 2 * DAY]
for zone, places in ((0, (3, 4)), (330, (2, 3)), (-300, (4, 5))):
    check_that(f'1.8.6 zone {zone}', images_of_window(TIMES, 1, 2, zone), [TIMES[k - 1] for k in places])


# ---------------------------------------------------------------- rule 1, section 3
def fig(values, what, a=1, b=1, p=0, limit2='no limit', no_image='none', no_value='none', none_kept='none'):
    return tuple(of('figure', values=values, what=what, p=p, limit2=limit2, no_image=no_image,
                    no_value=no_value, none_kept=none_kept, a=a, b=b).values())


V = [4, M, 1, 10, 2]
for what, p, expected in (('sum', 0, 34), ('mean', 0, 9), ('count', 0, 8), ('largest', 0, 20),
                          ('percentile', 50, 6), ('percentile', 25, 3), ('percentile', 95, 20),
                          ('percentile', 0, 2), ('percentile', 100, 20)):
    check_that(f'1.8.7 {what} {p}', fig(V, what, a=2, p=p), (expected, 0, 5, 4, 4))
check_that('1.8.7 mean, a = 100', fig(V, 'mean', a=100), (425, 0, 5, 4, 4))
check_that('1.8.8', [fig([*range(1, k + 1)], 'percentile', a=2, p=95)[0] for k in (19, 20, 21, 39, 40)],
           [38, 39, 40, 76, 77])
check_that('1.8.9', [fig([1000, 1001, M, 1002], 'count', limit2=m)[0] for m in range(1999, 2004)], [3, 2, 2, 1, 1])
for word, expected in (('zero', 0), ('none', M)):
    check_that(f'1.8.10 {word}', fig([1000, 999], 'sum', limit2=2000, none_kept=word), (expected, 3, 2, 2, 0))
for values, expected in (([], (0, 1, 0, 0, 0)), ([M], (M, 2, 1, 0, 0)), ([0], (0, 0, 1, 1, 1))):
    check_that(f'1.8.11 {values}', fig(values, 'sum', no_image='zero'), expected)
check_that('1.8.12', [fig(v, 'mean')[0] for v in ([1, 2], [-1, -2], [-1, -1, -2], [0, 0, 1])], [2, -1, -1, 0])
FIRE = [301, 300, 299, M, 5000]
for what, b, expected in (('sum', 10, 530), ('mean', 10, 265), ('largest', 10, 500), ('count', 1, 2)):
    check_that(f'1.8.13 {what}', fig(FIRE, what, b=b, limit2=600), (expected, 0, 5, 4, 2))
median = fig([23_232, 23_233], 'percentile', a=2, p=50)
check_that('1.8.14 the median', median[0], 46_465)
check_that('1.8.14 as a limit', fig([23_232, 23_233, 23_234], 'count', limit2=median[0]), (2, 0, 3, 3, 2))


def above(other, values, what, word='none', p=M):
    return tuple(of('figure above another', other=other, values=values, what=what, p=p, no_image=word,
                    no_value=word, none_kept=word, a=1, b=1).values())


check_that('1.8.14 as a figure above another', above(median[:2], [23_232, 23_233, 23_234], 'count'), (2, 0, 3, 3, 2))
check_that('1.7 167 above a missing 166', [above(fig(values, 'percentile', a=2, p=95)[:2], [5], what, 'zero')
                                           for values in ([], [M]) for what in ('sum', 'count', 'mean')],
           [(M, 1, M, M, M)] * 3 + [(M, 2, M, M, M)] * 3)


# ---------------------------------------------------------------- rule 1, section 4
def classes(values, tie, times=None):
    images = [*zip(times or range(len(values)), values)]
    return tuple(of('class', images=images, start=0, end=1, zone=0, tie=tie).values())


for number, values, tie, expected in (
        ('15', [4, 0], 'low', (0, 0, 1, 2, 2)), ('15', [4, 0], 'late', (0, 0, 1, 2, 2)),
        ('15', [4, 0], 'none', (M, 3, 1, 2, 2)), ('15', [0, 4], 'low', (0, 0, 1, 2, 2)),
        ('15', [0, 4], 'late', (4, 0, 1, 2, 2)), ('15', [0, 4], 'none', (M, 3, 1, 2, 2)),
        ('16', [4, 1, 4, 1, 7], 'low', (1, 0, 2, 5, 2)), ('16', [4, 1, 4, 1, 7], 'late', (1, 0, 2, 5, 2)),
        ('16', [1, 4, 1, 4, 7], 'late', (4, 0, 2, 5, 2)),
        *(('17', [4, 4, 0], tie, (4, 0, 2, 3, 1)) for tie in ('low', 'late', 'none')),
        *(('18', [], tie, (M, 1, 0, 0, 0)) for tie in ('low', 'late', 'none')),
        ('18', [M, M], 'low', (M, 2, 0, 0, 0)), ('18', [M, 6], 'low', (6, 0, 1, 1, 1))):
    check_that(f'1.8.{number} {values} {tie}', classes(values, tie), expected)
check_that('1.8.19', classes([4, 1], 'late', [5, 5]), (1, 0, 1, 2, 2))

# ---------------------------------------------------------------- rule 1, section 5
YEARS = []
for y in range(2022, 2025):
    d, end = day(y, 1, 1), day(y + 1, 1, 1)
    YEARS += [(e, 4 * min(8, end - e), min(8, end - e)) for e in range(d, end, 8)]


def mon(way, images, by, what, least=1, a=1):
    return tuple(of('month', way=way, images=images, by=by, what=what, least=least, a=a, b=1).values())


check_that('1.8.20 the last images of 2022 and 2024',
           [next((s, v) for d, v, s in YEARS if d + s == day(y + 1, 1, 1)) for y in (2022, 2024)], [(5, 20), (6, 24)])
for y, by, expected in ((2023, 'start', 96), (2024, 'start', 128), (2023, 'days', 120), (2024, 'days', 120)):
    check_that(f'1.8.20 April {y} {by}', mon(('months', y, 4), YEARS, by, 'total', 30)[:2], (expected, 0))
check_that('1.8.21 2022 start', mon(('months', 2022, 12), YEARS, 'start', 'mean', a=1000), (3625, 0, 4, 29))
check_that('1.8.21 2024 start', mon(('months', 2024, 12), YEARS, 'start', 'mean', a=1000)[:2], (3750, 0))
check_that('1.8.21 2022 days', mon(('months', 2022, 12), YEARS, 'days', 'mean', a=1000), (4000, 0, 5, 31))
W = ('one', 100, 131)
FIVE = [(97, 80, 8), (105, M, 8), (113, 16, 8), (121, 24, 8), (129, 40, 5)]
check_that('1.8.22 start total', mon(W, FIVE, 'start', 'total'), (80, 0, 3, 21))
check_that('1.8.22 start mean', mon(W, FIVE, 'start', 'mean', a=100), (333, 0, 3, 21))
check_that('1.8.22 days total', mon(W, FIVE, 'days', 'total', 23), (106, 0, 4, 23))
check_that('1.8.22 days total, least 24', mon(W, FIVE, 'days', 'total', 24), (M, 3, 4, 23))
check_that('1.8.22 days mean', mon(W, FIVE, 'days', 'mean', a=100), (461, 0, 4, 23))
for name, images, by, expected in (
        ('no image', [], 'start', (M, 1, 0, 0)), ('no image', [], 'days', (M, 1, 0, 0)),
        ('ends on day 99', [(92, 5, 8)], 'days', (M, 1, 0, 0)), ('one day', [(93, 8, 8)], 'days', (1, 0, 1, 1)),
        ('no value', [(100, M, 8)], 'days', (M, 2, 0, 0)), ('no value', [(100, M, 8)], 'start', (M, 2, 0, 0)),
        ('begins on day 131', [(131, 5, 8)], 'start', (M, 1, 0, 0))):
    check_that(f'1.8.23 {name} {by}', mon(W, images, by, 'total'), expected)

# ---------------------------------------------------------------- rule 1, section 6
for p, q, both, expected in ((3, 1, 'none', 500_000), (1, 3, 'none', -500_000), (5, 0, 'none', 1_000_000),
                             (2, 1, 'none', 333_333), (1, 2, 'none', -333_333), (0, 0, 'none', M),
                             (0, 0, 'zero', 0), (5, -1, 'none', M), (5, -1, 'zero', M)):
    check_that(f'1.8.24 {p} {q} {both}', of('difference', p=p, q=q, both=both), {'value': expected})
for u, v, expected in ((6_000_000, 8_000_000, 10_000_000), (6_000_000, 8_000_001, 10_000_001), (-3, 4, 5),
                       (1, 1, 2), (0, 0, 0)):
    check_that(f'1.8.25 {u} {v}', of('speed', u=u, v=v), {'value': expected})
check_that('1.8.25 above 10 m/s', [fig([v], 'count', limit2=20_000_000)[4] for v in (10_000_000, 10_000_001)], [0, 1])
for v, expected in ((-1, M), (32_701, M), (0, 0), (32_700, 32_700)):
    check_that(f'1.8.26 {v}', of('valid', v=v, lo=0, hi=32_700), {'value': expected})


# ---------------------------------------------------------------- rule 1, the edges
check_that('1.8 day 83,975', day(2199, 12, 1), 83_975)
check_that('1.8.27', [fig(v, 'sum', no_image='zero')[:2] for v in ([], [0])], [(0, 1), (0, 0)])
TWO_IMAGES = [(0, 1, 8), (8, 1, 8)]
check_that('1.8.28', mon(('one', 0, 16), TWO_IMAGES, 'start', 'total'), (2, 0, 2, 16))
check_that('1.8.28 the other order', mon(('one', 0, 16), TWO_IMAGES[::-1], 'start', 'total'), ('Image',))


def win(*way, zone=0):
    found = of('windows', way=way, zone=zone)
    return found.get('windows', found.get('refused'))


check_that('1.8.29 November 2199', win('months', 2199, 11, 1), [(day(2199, 11, 1), 83_975)])
check_that('1.8.29 year 2198', win('year', 2198), [(day(2198, 7, 1), day(2199, 7, 1))])
for way, expected in ((('months', 2199, 12, 1), 'Window'), (('year', 2199), 'Window'), (('months', 2199, 1, 1001), 'Window'),
                      *((('months', 2022, m, 0), 'Size') for m in (1, 12))):
    check_that(f'1.8.29 {way}', win(*way), expected)
for by in ('cut', 'whole', 'fit'):
    check_that(f'1.8.30 1,001 windows, {by}', win('steps', 0, 1000, 1, 366, by), 'Size')
check_that('1.8.30 fit', win('steps', 84_005, 84_005, 1, 1, 'fit'), [])
check_that('1.8.30 whole', win('steps', 84_005, 84_005, 1, 1, 'whole'), 'Window')
check_that('1.8.31 M', [above((M, 2), [5], 'count', word) for word in ('none', 'zero')], [(M, 2, M, M, M)] * 2)
check_that('1.8.31 no limit', fig([5], 'count'), (1, 0, 1, 1, 1))
check_that('1.8.31 10', [above((10, 0), [5], 'count', word) for word in ('none', 'zero')], [(M, 3, 1, 1, 0), (0, 3, 1, 1, 0)])
check_that('1.8.31 9', above((9, 0), [5], 'count'), (1, 0, 1, 1, 1))
check_that('1.8.32 sum', fig([5], 'sum', p=101), (5, 0, 1, 1, 1))
check_that('1.8.32 percentile', fig([5], 'percentile', p=101), ('Percent',))
check_that('1.8.32 start', mon(W, FIVE, 'start', 'total', 367), ('Least',))
for time, c, expected in ((5 * DAY, 256, ('Class',)), (10**13 + 1, 4, ('Time',)), (10**13, 4, (M, 1, 0, 0, 0))):
    check_that(f'1.8.33 {time} {c}', classes([c], 'low', [time]), expected)
check_that('1.8.34', win('one', -1, 5, zone=841), 'Window')
check_that('1.8.35', mon(('one', 84_000, 84_005), [(84_004, 8, 8)], 'days', 'total'), (1, 0, 1, 1))
missing = of('difference', p=5, q=-1, both='none')
check_that('1.8.36', [missing, fig([missing['value']], 'mean')], [{'value': M}, (M, 2, 1, 0, 0)])


# ---------------------------------------------------------------- rule 2
def gaps(days, values, method, a=1, b=1, marks=None, least=None):
    found = of('gaps', days=days, values=values, marks=marks, least=least, **method, a=a, b=b)
    return found.get('dates', found.get('refused'))


MEAN = {'method': 'mean', 'before': 45, 'after': 45}
LINE, NONE = ({'method': 'line', 'reach': 120, 'single': word} for word in ('copy', 'none'))
STAYS = (0, 0)
check_that('2.4.1', gaps([day(2022, 6 + k, 1) + 15 for k in range(7)], [5, M, 8, M, M, M, 4], MEAN),
           [(5, *STAYS), (7, 1, 2), (8, *STAYS), (8, 1, 1), (M, 4, 0), (4, 1, 1), (4, *STAYS)])
for name, days, values, place, expected in (
        ('45 after', [0, 45], [9, M], 1, (9, 1, 1)), ('46 after', [0, 46], [9, M], 1, (M, 4, 0)),
        ('45 before', [0, 45], [M, 9], 0, (M, 4, 0)), ('44 before', [0, 44], [M, 9], 0, (9, 1, 1))):
    check_that(f'2.4.2 {name}', gaps(days, values, MEAN)[place], expected)
FIVE_DAYS, TWO = [0, 16, 32, 48, 64], [M, 100, M, M, 220]
check_that('2.4.3 line', gaps(FIVE_DAYS, TWO, LINE),
           [(100, 3, 16), (100, 0, 0), (140, 1, 48), (180, 1, 48), (220, 0, 0)])
check_that('2.4.3 the last', gaps([0, 16, 32], [M, 100, M], LINE)[2], (100, 2, 16))
check_that('2.4.3 none', gaps([0, 16, 32], [M, 100, M], NONE), [(M, 5, 0), (100, 0, 0), (M, 5, 0)])
check_that('2.4.4', gaps([0, 120, 240, 360, 481], [10, M, 20, M, 90], LINE),
           [(10, 0, 0), (15, 1, 240), (20, 0, 0), (20, 2, 120), (90, 0, 0)])
check_that('2.4.4 121 days', gaps([0, 121], [10, M], LINE)[1], (M, 4, 0))
check_that('2.4.5', [gaps([0, 1, 4], [0, M, v], LINE)[1] for v in (1, 2, -2, -6)],
           [(v, 1, 4) for v in (0, 1, 0, -1)])
for least, expected in ((3, [5, 6, 7, M]), (6, [5, 6, M, M])):
    check_that(f'2.4.6 least {least}', [v for v, _, _ in gaps(
        [0, 1, 2, 3], [5, 6, 7, 8], {**NONE, 'reach': 0}, marks=[10, 8, 5, 2], least=least)], expected)
check_that('2.4.6 a mark of 3', gaps([0], [5], LINE, marks=[3], least=3), [(5, 0, 0)])
for way in (MEAN, LINE, NONE):
    check_that(f'2.4.7 one date {way}', gaps([0], [M], way), [(M, 4, 0)])
    check_that(f'2.4.7 16 and 16 {way}', gaps([16, 16], [1, 1], way), 'Date')
    check_that(f'2.4.7 -1 {way}', gaps([0], [-1], way), [(-1, 0, 0)])
check_that('2.4.8', gaps([0, 30, 60], [1, M, 2], MEAN, a=100), [(100, 0, 0), (150, 1, 2), (200, 0, 0)])
for value, mark, expected in ((M, 11, 'Mark'), (M, 0, [(M, 4, 0)]), (5, 2, [(M, 4, 0)])):
    check_that(f'2.4.9 {value} {mark}', [gaps([0], [value], way, marks=[mark], least=3) for way in (MEAN, LINE)], [expected] * 2)
check_that('2.4.10', gaps([16, 16], [1, 1], LINE, marks=[11, 5], least=3), 'Date')
check_that('2.4.11 line', gaps([0], [1], {**LINE, 'reach': 401}), 'Reach')
check_that('2.4.11 mean', gaps([0], [1], {**MEAN, 'reach': 401}), [(1, 0, 0)])
check_that('2.4.12', gaps([0], [5], LINE, b=2), [(3, 0, 0)])
middles = [day(1970, 1 + k, 1) + 15 for k in range(230 * 12)]
check_that('2.2 days between months', (min(e - d for d, e in zip(middles, middles[1:])),
                                       max(e - d for d, e in zip(middles, middles[1:])),
                                       min(e - d for d, e in zip(middles, middles[2:]))), (28, 31, 59))

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
