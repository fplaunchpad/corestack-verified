"""How many pixels of small real squares get an NDVI of -1 from the project's own series: the whole functions get_padded_ndvi_ts_image and Get_Padded_NDVI_TS_Image, year from July 2022."""
from made6 import *
begin(); H = code('computing/misc/hls_interpolated_ndvi.py', {}); B = code('computing/plantation/utils/harmonized_ndvi.py', {})
for m in (H, B): m.ee = ee
for place, p in (('reservoir', (76.52, 12.45)), ('Western Ghats', (75.7, 13.3))):
    box = ee.Geometry.Point(p).buffer(300).bounds()
    for name, make in (('HLS series', lambda: H.get_padded_ndvi_ts_image('2022-07-01', '2023-06-30', box, 14)), ('plantation series', lambda: B.Get_Padded_NDVI_TS_Image('2022-07-01', '2023-06-30', box))):
        def go():
            c = ee.ImageCollection(make()).select('gapfilled_NDVI_lsc'); low = c.map(lambda i: ee.Image(i).lt(-.999)).sum().rename('dates')
            return low.gt(0).rename('pixels').addBands(low).addBands(c.min().rename('least')).reduceRegion(ee.Reducer.sum().combine(ee.Reducer.count(), None, True).combine(ee.Reducer.min(), None, True), box, 30)
        print(place, name, ask(f'-1 in the series, {place}, {name}', go))
print('requests', total())
