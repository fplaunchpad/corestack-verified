"""The examples 37 to 44 of rule_1.md, and more that were worked out by hand from the words of
section 6b. Prints which agree."""
import sys

from from_stored import answer

good = bad = 0
M = None
DAY = 86_400_000
CHOICES = {'no_image': 'none', 'no_value': 'none', 'none_kept': 'none'}
ZEROS = {'no_image': 'zero', 'no_value': 'zero', 'none_kept': 'zero'}
TWO = ['months', 1970, 1, 2]                             # days 0 to 31 and 31 to 59


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, by hand {expected}'))


def other(start, end, what, p=None, limit2='no limit'):
    return {'start': start, 'end': end, 'what': what, 'p': p, 'limit2': limit2}


def figures(way, images, what, step=('nothing',), **more):
    """The images are given with a day, at midnight UTC."""
    q = {'question': 'figures from images', 'way': way, 'zone': 0, 'images': [[d * DAY, *v] for d, *v in images],
         'step': list(step), 'what': what, **CHOICES, 'a': 1, 'b': 1, **more}
    if 'other' not in q:
        q.setdefault('limit2', 'no limit')
    return answer(q)


def months(way, weights, images, by='days', what='total', step=('nothing',), **more):
    return answer({'question': 'months from images', 'way': way, 'weights': weights, 'images': images, 'step': list(step),
                   'by': by, 'what': what, 'least': 1, 'a': 1, 'b': 1, 'cell_a': 1, 'cell_b': 1, **more})


def refused(name):
    return {'refused': name}


# ---------------------------------------------------------------- the examples of the rule
JAN, FEB = [0, 31], [31, 59]
E37 = [(1, 1000), (2, 3000), (3, 2000), (4, M), (33, 5000), (34, 2500)]
check_that('37', figures(TWO, E37, 'sum', other=other(0, 59, 'percentile', 50, 2000)),
           {'windows': [JAN, FEB], 'other': [5500, 0, 6, 5, 4], 'figures': [[3000, 0, 4, 3, 1], [5000, 0, 2, 2, 1]]})
for name, choices in (('none', CHOICES), ('zero', ZEROS)):
    check_that(f'38 {name}', figures(TWO, E37, 'count', other=other(60, 61, 'percentile', 50, 2000), **choices),
               {'windows': [JAN, FEB], 'other': [M, 1, 0, 0, 0], 'figures': [[M, 1, M, M, M]] * 2})
for both in ('none', 'zero'):
    check_that(f'39 {both}', figures(['one', 0, 16], [(0, 3, 1), (1, 2, 1), (2, 5, -1), (20, 1, 2)], 'percentile',
                                     ('difference', both), p=50),
               {'windows': [[0, 16]], 'other': M, 'figures': [[416_667, 0, 3, 2, 2]]})
check_that('40', figures(['one', 0, 1], [(0, 6_000_000, 8_000_000), (0, 6_000_000, 8_000_001), (0, M, 1)], 'count',
                         ('speed',), limit2=20_000_000),
           {'windows': [[0, 1]], 'other': M, 'figures': [[1, 0, 3, 2, 1]]})
VALID = ('valid', 0, 32_700)
check_that('41', months(TWO, [1], [[0, 8, [32]], [8, 8, [40]], [16, 8, [32_766]], [24, 8, [24]], [32, 8, [16]]],
                        'start', 'mean', VALID),
           {'windows': [JAN, FEB], 'cells': [[4, 0, 1, 1, [[4, 0, 3, 24]]], [2, 0, 1, 1, [[2, 0, 1, 8]]]]})
E42 = [[3, 1, 1], [[0, 8, [100, 200, M]], [8, 8, [110, 32_761, M]]]]
for by in ('start', 'days'):
    check_that(f'42 {by}', months(['months', 1970, 1, 1], *E42, by, 'total', VALID, cell_b=10),
               {'windows': [JAN], 'cells': [[21, 0, 2, 4, [[210, 0, 2, 16], [200, 0, 1, 8], [M, 2, 0, 0]]]]})
check_that('43', figures(TWO, [], 'sum', zone=841, other=other(5, 4, 'mean')), refused('Window'))
check_that('44', months(['months', 1970, 1, 1], [1, 1], [[0, 8, [4, 5]]], b=10, cell_b=10),
           {'windows': [JAN], 'cells': [[0, 0, 2, 2, [[0, 0, 1, 8], [1, 0, 1, 8]]]]})

# ---------------------------------------------------------------- by hand: figures
# 42 does not name its step. With `nothing` the second pixel is 200 + 32,761 = 32,961, and the
# cell (3 * 210 + 32,961) / 4 / 10 = 839.775.
check_that('42 with `nothing`', months(['months', 1970, 1, 1], *E42, cell_b=10)['cells'],
           [[840, 0, 2, 4, [[210, 0, 2, 16], [32_961, 0, 2, 16], [M, 2, 0, 0]]]])
# Twice the mean of 1, 2, 2, 2 is 3.5 and is given as 4. So the 2 is not above it, though 2 > 1.75.
check_that('the mean of `other` is rounded', figures(['one', 0, 9], [(k, 1 + (k > 0)) for k in range(4)], 'count',
                                                     other=other(0, 9, 'mean')),
           {'windows': [[0, 9]], 'other': [4, 0, 4, 4, 4], 'figures': [[M, 3, 4, 4, 0]]})
# Twice the mean of 1, 2, 2 is 3.33 and is given as 3.
check_that('the mean of `other`, rounded without effect',
           figures(['one', 0, 9], [(0, 1), (1, 2), (2, 2)], 'count', other=other(0, 9, 'mean')),
           {'windows': [[0, 9]], 'other': [3, 0, 3, 3, 3], 'figures': [[2, 0, 3, 3, 2]]})
check_that('the largest is not above the largest', figures(['one', 0, 9], [(0, 1), (1, 7), (12, M)], 'sum', none_kept='zero',
                                                           other=other(0, 9, 'largest')),
           {'windows': [[0, 9]], 'other': [14, 0, 2, 2, 2], 'figures': [[0, 3, 2, 2, 0]]})
check_that('`other` without a value', figures(['one', 0, 9], [(0, 1), (12, M)], 'sum', other=other(9, 13, 'mean'), **ZEROS),
           {'windows': [[0, 9]], 'other': [M, 2, 1, 0, 0], 'figures': [[M, 2, M, M, M]]})
check_that('`other` keeps none', figures(['one', 0, 9], [(0, 1), (12, M)], 'sum', other=other(0, 9, 'mean', limit2=2), **ZEROS),
           {'windows': [[0, 9]], 'other': [M, 3, 1, 1, 0], 'figures': [[M, 3, M, M, M]]})
# A = 0, B = 4, S = 2, L = 3: 0 to 3, 2 to 5, 4 to 7. Day 2 is in two windows, day 9 in none.
STEPS = [(0, 1), (2, 10), (4, 100), (9, 1000)]
for by, found, sums in (('whole', [[0, 3], [2, 5], [4, 7]], [[11, 0, 2, 2, 2], [110, 0, 2, 2, 2], [100, 0, 1, 1, 1]]),
                        ('cut', [[0, 3], [2, 4], [4, 4]], [[11, 0, 2, 2, 2], [10, 0, 1, 1, 1], [M, 1, 0, 0, 0]]),
                        ('fit', [[0, 3]], [[11, 0, 2, 2, 2]])):
    check_that(f'steps, `{by}`', figures(['steps', 0, 4, 2, 3, by], STEPS, 'sum'), {'windows': found, 'other': M, 'figures': sums})
EMPTY = ['steps', 10, 10, 16, 16, 'fit']
check_that('no window, and an `other`', figures(EMPTY, [(3, 4)], 'sum', other=other(0, 9, 'largest')),
           {'windows': [], 'other': [8, 0, 1, 1, 1], 'figures': []})
check_that('no window, and a time too large', figures(EMPTY, [(200_000, 4)], 'sum'), refused('Time'))
check_that('no window, and a scale of 0', figures(EMPTY, [], 'sum', a=0), refused('Scale'))
# 1 July 1970 is day 181, and 1 July 1971 day 546. With a clock 330 minutes ahead of UTC, midnight
# UTC is 5:30 in the morning, and with -300 it is 19:00 on the day before.
YEAR = [(180, 1), (181, 10), (545, 100), (546, 1000)]
for zone, expected in ((0, 110), (330, 110), (-300, 1100)):
    check_that(f'a year, zone {zone}', figures(['year', 1970], YEAR, 'sum', zone=zone)['figures'], [[expected, 0, 2, 2, 2]])
check_that('the zone is that of `other` too', figures(['one', 0, 9], [(3, 1), (4, 2)], 'sum', zone=-300,
                                                      other=other(3, 4, 'largest', limit2=0))['other'], [4, 0, 1, 1, 1])
# 0 and 0 is 0 with `zero` and missing with `none`. 1 and 0 is 1,000,000, 1 and `M` is missing.
for both, expected in (('zero', [500_000, 0, 3, 2, 2]), ('none', [1_000_000, 0, 3, 1, 1])):
    check_that(f'difference of 0 and 0, `{both}`', figures(['one', 0, 9], [(0, 0, 0), (0, 1, 0), (1, 1, M)], 'mean',
                                                           ('difference', both))['figures'], [expected])
check_that('valid at both ends', figures(['one', 0, 9], [(0, v) for v in (4, 5, 7, 8)], 'sum', ('valid', 5, 7))['figures'],
           [[12, 0, 4, 2, 2]])
TINY = [(0, 1)]
check_that('p of a sum is not looked at', figures(['one', 0, 9], TINY, 'sum', p=101)['figures'], [[1, 0, 1, 1, 1]])
check_that('p of `other`', figures(['one', 0, 9], TINY, 'sum', other=other(0, 9, 'percentile', 101)), refused('Percent'))
check_that('`lo` above `hi` without an image', figures(['one', 0, 9], [], 'sum', ('valid', 1, 0)), refused('Value'))
check_that('a speed beside a missing one', figures(['one', 0, 9], [(20, M, 500_000_001)], 'sum', ('speed',)), refused('Value'))
check_that('10,000 images of a window', figures(['one', 0, 9], TINY * 10_000 + [(9, 5)], 'sum')['figures'], [[10_000, 0] + [10_000] * 3])
check_that('10,001 images of a window', figures(['one', 0, 9], TINY * 10_001, 'sum'), refused('Size'))
check_that('10,001 images of `other`', figures(['one', 1, 9], TINY * 10_001, 'sum', other=other(0, 9, 'mean')), refused('Size'))
check_that('10,001 images outside', figures(['one', 1, 9], TINY * 10_001, 'sum')['figures'], [[M, 1, 0, 0, 0]])
check_that('10,001 images of a window that `fit` leaves out', figures(['steps', 0, 5, 1, 9, 'fit'], TINY * 10_001, 'sum')['windows'], [])

# ---------------------------------------------------------------- by hand: months
# The image of day 28 has 3 days in January and 5 in February: 80 * 3/8 = 30 and 80 * 5/8 = 50.
check_that('an image in two months, `days`', months(TWO, [7], [[28, 8, [80]]]),
           {'windows': [JAN, FEB], 'cells': [[30, 0, 1, 7, [[30, 0, 1, 3]]], [50, 0, 1, 7, [[50, 0, 1, 5]]]]})
check_that('an image in two months, `start`', months(TWO, [7], [[28, 8, [80]]], 'start')['cells'],
           [[80, 0, 1, 7, [[80, 0, 1, 8]]], [M, 1, 0, 0, [[M, 1, 0, 0]]]])
# With `least` 4 the first pixel has 3 days and the second 3 + 8. The mean day of that one is
# (30 + 80) / 11 = 10. The cell is the second pixel alone.
check_that('too few days at one pixel', months(['one', 0, 31], [9, 2], [[8, 8, [M, 80]], [28, 8, [80, 80]]], what='mean', least=4)['cells'],
           [[10, 0, 1, 2, [[M, 3, 1, 3], [10, 0, 2, 11]]]])
# The cell of one pixel has the reason 1 where the pixel has 2 or 3.
check_that('one pixel without a value', months(['one', 0, 31], [9], [[8, 8, [M]]])['cells'], [[M, 1, 0, 0, [[M, 2, 0, 0]]]])
check_that('one pixel with too few days', months(['one', 0, 31], [9], [[30, 8, [8]]], least=2)['cells'], [[M, 1, 0, 0, [[M, 3, 1, 1]]]])
# Weights at a half: (w * 0 + w * 1) / 2w = 1/2 goes up, and one part in 10^12 less does not.
for weights, expected in (([10**12, 10**12], 1), ([10**12, 10**12 - 1], 0), ([10**12 - 1, 10**12], 1)):
    check_that(f'weights {weights}', months(['one', 0, 31], weights, [[8, 8, [0, 1]]])['cells'][0][:4], [expected, 0, 2, sum(weights)])
check_that('a half below 0', months(['one', 0, 31], [1, 1], [[8, 8, [-1, -2]]])['cells'][0][0], -1)
check_that('two scales', months(['one', 0, 31], [1, 3], [[8, 8, [10, 30]]], a=2, cell_a=1, cell_b=10)['cells'],
           [[3, 0, 2, 4, [[20, 0, 1, 8], [60, 0, 1, 8]]]])                                    # 25 / 10 = 2.5
for name, arguments in (('Size', {'weights': []}), ('Size', {'weights': [1] * 1001}), ('Value', {'step': ('valid', 0, 10**9 + 1)}),
                        ('Least', {'least': 367, 'by': 'start'}), ('Scale', {'cell_b': 0}), ('Weight', {'weights': [0]}),
                        ('Scale', {'cell_a': 0, 'weights': [0]}), ('Window', {'way': ['year', 2199], 'weights': []})):
    check_that(f'refused, {arguments if len(str(arguments)) < 90 else "1,001 pixels"}',
               months(**{'way': TWO, 'weights': [1], 'images': [], **arguments}), refused(name))
check_that('a stored number that `valid` would take away', months(TWO, [1], [[0, 8, [10**6 + 1]]], step=VALID), refused('Value'))
check_that('images in the wrong order', months(TWO, [1], [[8, 8, [1]], [0, 8, [1]]]), refused('Image'))

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
