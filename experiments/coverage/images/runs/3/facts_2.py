"""Which pixels a count takes on its own, the weights on slanted edges, the mean of two pixels, masked pixels, and an area without a pixel."""
import random, math
from region import *
begin(); R = ee.Reducer; N = None; one = ee.Image.constant(1).rename('v'); i, j = columns()
F = [.001, .003, .05, .06, .07, .1, .3, .45, .499, .4999, .5, .5001, .501, .502, .55, .7, .99, 1]
def line(title, rows, key): print(title, [r.get(key) for r in rows])
print('part inside', F)
for d, b in (('west', lambda f: box(10, 10, 10 + f, 11)), ('east', lambda f: box(11 - f, 10, 11, 11)), ('north', lambda f: box(10, 10, 11, 10 + f)), ('south', lambda f: box(10, 11 - f, 11, 11))):
    line(f'count alone, from the {d}', table(f'count alone {d}', lambda: regions(one, [b(f) for f in F], R.count())), 'count')
    line(f'  sum, from the {d}', table(f'sum alone {d}', lambda: regions(one, [b(f) for f in F], R.sum())), 'sum')
# a small shape in the middle of a pixel, and one that has no centre: every reducer alone, in one request
small = [box(10.1, 10.1, 10.4, 10.4), box(10.45, 10.45, 10.55, 10.55), box(10.8, 10.8, 11.4, 11.4), box(10.4999, 10.0, 10.4999001, 10.0001)]
for r, f in {'count': R.count(), 'sum': R.sum(), 'mean': R.mean(), 'frequencyHistogram': R.frequencyHistogram(), 'median': R.median(), 'min': R.min(), 'countDistinct': R.countDistinct(), 'toList': R.toList(), 'first': R.first(), 'mode': R.mode()}.items():
    print('small shapes', r, table(f'small {r}', lambda: regions(i, small, f)))
# two pixels, column 10 whole and 11 cut: mean of the numbers of the columns
rows = table('mean of two', lambda: regions(i.subtract(10), [box(10, 10, 11 + f, 11) for f in F], R.mean())); line('mean of a pixel 0 and the part f of a pixel 1', rows, 'mean'); print('  exact', [round(f / (1 + f), 6) for f in F])
# masked pixels, and a mask that is a fraction
half = one.updateMask(ee.Image.constant(.5)); west = i.updateMask(i.lt(11)); none = one.updateMask(0)
for n, im in {'mask 0.5': half, 'column 11 masked': west, 'all masked': none, 'int mask': i.updateMask(i.eq(10))}.items():
    print(n, {r: table(f'{n} {r}', lambda: regions(im, [box(10, 10, 12, 11)], f))[0] for r, f in {'sum': R.sum(), 'count': R.count(), 'mean': R.mean(), 'hist': R.frequencyHistogram()}.items()})
print(total())
