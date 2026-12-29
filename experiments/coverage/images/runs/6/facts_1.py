"""Small facts on Earth Engine: the line by least squares, the spread, `where` with a masked value, a range of 0."""
from made6 import *
begin(); N = None
def fit(name, x, y):
    c = ee.ImageCollection([one(a, 'x').addBands(one(b, 'y')) for a, b in zip(x, y)]).reduce(ee.Reducer.linearFit())
    return {name + ' scale': c.select('scale'), name + ' offset': c.select('offset')}
ALL = {}
for name, x, y in (('three', [1, 2, 4], [1, 3, 2]), ('one pair', [3], [5]), ('two equal x', [3, 3], [5, 7]), ('equal x with fractions', [.1, .1, .1], [5, 7, 7]), ('three equal x of 3000', [3000, 3000, 3000], [.5, .7, .1]), ('flat y', [1, 2, 3], [5, 5, 5]), ('a masked x', [1, N, 3], [1, 9, 3]), ('no pair', [1, N], [N, 2]), ('one pair of two', [1, 4], [N, 2])): ALL |= fit(name, x, y)
c = ee.ImageCollection([one(v) for v in (1, 2, 4, 9)]); ALL['spread of 1 2 4 9'] = c.reduce(ee.Reducer.stdDev()); ALL['spread of one'] = ee.ImageCollection([one(7)]).reduce(ee.Reducer.stdDev())
ALL['spread of 1 2 4 9 and masked'] = ee.ImageCollection([one(v) for v in (1, 2, 4, 9, N)]).reduce(ee.Reducer.stdDev())
ALL['-1 where masked'] = one(-1).where(one(1), one(N)); ALL['-1 where test masked'] = one(-1).where(one(N), one(5))
ALL['least of 3 and masked'] = one(3).min(one(N)); ALL['0 over 0'] = one(0).divide(0); ALL['5 over 0'] = one(5).divide(0)
ALL['mask of a masked then where'] = one(N).mask().where(one(0).eq(0), .8)
got = look('small facts', ALL)
if isinstance(got, dict):
    for k in ALL: print(k, '=', got.get(k, 'masked'))
print('requests', total())
