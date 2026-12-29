"""Small facts on Earth Engine for rule_4.md: masks in `where`, `And` and `eq`, the distance `sed`, the order of equal distances, and an empty list of images."""
from made import *
from earth import image
begin(); R = ee.Reducer; N = None
def look(**k): return ee.Image.cat([i.rename(n) for n, i in k.items()]).reduceRegion(R.first(), ee.Geometry.Point([77.5, 13.5]), 1000)
def one(v): return image(v)
ask('where', lambda: look(test_masked=one(5).where(one(N), 9), input_masked=one(N).where(one(1), 9), value_masked=one(5).where(one(1), one(N)), test_2=one(5).where(one(2), 9),
    and_0_masked=one(0).And(one(N)), or_1_masked=one(1).Or(one(N)), eq_masked=one(N).eq(5), test_0_and_masked=one(5).where(one(0).And(one(N)), 9)))
def bands(v): return ee.Image.cat([one(x).rename(f'b{k}') for k, x in enumerate(v)])
a = [.2, .4, .6, -.1]; b = [.1, .4, .4, .2]
ask('sed', lambda: look(sed=bands(a).spectralDistance(bands(b), 'sed'), same=bands(a).spectralDistance(bands(a), 'sed'), pixel_gap=bands([.2, N, .6, -.1]).spectralDistance(bands(b), 'sed'), centre_gap=bands(a).spectralDistance(bands([.1, .4, N, .2]), 'sed')))
def first(ds, cs):
    c = ee.ImageCollection([one(d).rename('distance').addBands(one(k).rename('class')) for d, k in zip(ds, cs)]).toArray(); return c.arraySort(c.arraySlice(1, 0, 1)).arraySlice(0, 0, 1).arrayProject([1]).arrayFlatten([['distance', 'class']]).select(1)
ask('order of equal distances', lambda: look(two=first([1, 1], [9, 8]), later=first([3, 1, 2, 1, 1], [5, 11, 6, 8, 9]), forty=first([1] * 40, list(range(40, 0, -1))), of_200=first([2, 1] * 100, list(range(200))), masked_first=first([N, 2, 1], [8, 9, 10]), all_masked=first([N, N], [8, 9])))
def none(): return ee.ImageCollection([one(1).set('t', 1)]).filter(ee.Filter.eq('t', 2))
ask('a month without images, mode, then merged', lambda: ee.Dictionary({'bands of the mode': none().mode().bandNames()}))
ask('merged with an image without bands', lambda: look(x=ee.ImageCollection(none().mode()).merge(one(1).rename('Water')).merge(one(1).rename('Water')).merge(one(1).rename('Water')).reduce(R.sum())))
ask('an image that does not exist, in a list, another one asked for', lambda: ee.ImageCollection([one(7).set('year', 2020), ee.Image('COPERNICUS/S2_HARMONIZED/there_is_none').set('year', 2030)]).filter(ee.Filter.eq('year', 2020)).first().reduceRegion(R.first(), ee.Geometry.Point([77.5, 13.5]), 1000))
ask('If of nothing', lambda: ee.Dictionary({'v': ee.Algorithms.If(none().first(), 1, 0)}))
print(total())
