"""clip, bestEffort, maxPixels, tileScale, overlapping shapes, missing figures in a series, and the class map at another scale."""
from region import *
begin(); R = ee.Reducer; D = ee.Dictionary; i, j = columns(); one = ee.Image.constant(1).rename('v'); G = dict(crs=CRS, crsTransform=GRID)
cut = box(10.3, 10.0, 12.6, 11); big = box(0, 0, 100, 100); own = i.setDefaultProjection(proj())
val = lambda im, r, g, **k: D(im.reduceRegion(r, g, **(k or G))).values().get(0)
print('clip', once('clip', lambda: D({'sum': val(one, R.sum(), cut), 'sum, clipped': val(one.clip(cut), R.sum(), cut), 'weights': val(i, R.frequencyHistogram(), cut), 'weights, clipped': val(i.clip(cut), R.frequencyHistogram(), cut), 'count': val(one, R.count(), cut), 'count, clipped': val(one.clip(cut), R.count(), cut), 'clipped, whole box': val(i.clip(cut), R.frequencyHistogram(), box(8, 8, 15, 13))})))
two = [box(20, 20, 24, 24), box(22, 20, 26, 24)]; both = ee.FeatureCollection([ee.Feature(g) for g in two])
print('overlap', once('overlap', lambda: D({'each alone': ee.List([val(one, R.sum(), g) for g in two]), 'as one geometry': val(one, R.sum(), both.geometry(.01)), 'over a collection': val(one, R.sum(), both)})))
for n, k in {'maxPixels 100': dict(maxPixels=100), 'bestEffort 100': dict(maxPixels=100, bestEffort=True), 'bestEffort 9999': dict(maxPixels=9999, bestEffort=True), 'bestEffort 10000': dict(maxPixels=10000, bestEffort=True)}.items():
    print(n, once(n, lambda: D({'count': val(own, R.count(), big, scale=30, **k), 'hist sum': D(own.gte(50).reduceRegion(R.frequencyHistogram(), big, scale=30, **k).values().get(0)).values().reduce(R.sum())})))
tri = shape([(3.3, 2.2), (60.7, 20.1), (15.2, 70.9)])
print('tileScale', once('tileScale', lambda: ee.List([D({'mean': val(i, R.mean(), tri, tileScale=t, **G), 'sum': val(one, R.sum(), tri, tileScale=t, **G)}) for t in (1, 4, 16)])))
# a series: three dates, the second without a value in the shape
c = ee.ImageCollection([i.multiply(k).updateMask(int(k != 2)).rename('2022-07-0%d' % k) for k in (1, 2, 3)]).toBands()
fc = ee.FeatureCollection([ee.Feature(box(10, 10, 12, 11), {'UID': 'made-up'})])
red = c.reduceRegions(collection=fc, reducer=R.mean(), **G)
print('series', once('series with a gap', lambda: ee.List([red.first().toDictionary(), red.first().propertyNames()])))

z = project_module('computing/zoi_layers/zoi_ndvi_from_timeseries.py')
print('fast series of the project', once('fast series of the project', lambda: z._ndvi_bands_to_json_property(red.first(), 2022).get('NDVI_2022')))
# the class map v4 at 30 m: what a pixel shows, and the class in its middle on the map's own grid
l = ee.Image('projects/corestack-datasets/assets/datasets/lulc_v4/pan_india/lulc_v4_2022_2023'); w = ee.Geometry.Point([78.05, 13.4]).buffer(1000).bounds()
mid = l.reproject(l.projection())
print('class map at 30 m', once('class map at 30 m', lambda: D({'same': l.eq(mid).reduceRegion(R.frequencyHistogram(), w, 30).values().get(0), 'at 30': l.reduceRegion(R.frequencyHistogram(), w, 30).values().get(0), 'middle': mid.reduceRegion(R.frequencyHistogram(), w, 30).values().get(0)})))
print(total())
