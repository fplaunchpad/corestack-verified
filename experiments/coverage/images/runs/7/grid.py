"""Two facts of Earth Engine behind the vegetation condition index: the grid on which reduceRegions takes the mean of a composite, and a season without an image.
CORESTACK_KEY is the path of a key for a service account. Reads one square of about 3 km in Karnataka; writes nothing."""
import os
import ee
ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
area = ee.Geometry.Rectangle([78.00, 13.40, 78.03, 13.43]); modis = ee.ImageCollection('MODIS/061/MOD09A1').filterDate('2020-08-01', '2020-08-29').select('sur_refl_b01')
one, mean = modis.first(), modis.mean()
for name, image in (('one image', one), ('the mean of the images', mean)):
    p = image.projection().getInfo(); print(name, '| grid', p.get('crs') or 'sinusoidal, by its text', '| nominal scale', image.projection().nominalScale().getInfo())
f = ee.FeatureCollection([ee.Feature(area, {})]); count = ee.Reducer.count(); weight = ee.Reducer.sum(); ones = ee.Image(1)
own = one.projection(); deg = ee.Projection('EPSG:4326')
print('pixels in the square, of the mean, scale 500:', mean.reduceRegions(f, count, 500).first().get('count').getInfo())
print('                   the same with the grid of longitude and latitude:', mean.reduceRegions(f, count, 500, 'EPSG:4326').first().get('count').getInfo())
print('                   the same with the own grid of MODIS             :', mean.reduceRegions(f, count, None, own).first().get('count').getInfo())
print('mean of band 1: scale 500', *(mean.reduceRegions(f, ee.Reducer.mean(), *a).first().get('mean').getInfo() for a in ((500,), (500, 'EPSG:4326'), (None, own))), '(as the code, longitude and latitude, own grid)')
none = modis.filterDate('1990-01-01', '1990-02-01').mean(); print('bands of the mean of no image:', none.bandNames().getInfo())
try: print('and select of a band:', none.select('sur_refl_b01').bandNames().getInfo())
except ee.EEException as x: print('and select of a band is an error:', str(x)[:150])
a, b = (ee.FeatureCollection([ee.Feature(area, {})]) for _ in '12'); zero = ee.Image(0)
print('0 / 0 of two sums over an area without cropland:', ee.Number(zero.reduceRegions(a, weight, 500).first().get('sum')).divide(ee.Number(zero.reduceRegions(b, weight, 500).first().get('sum'))).getInfo())
