"""Does Dynamic World have images over India in the last days of June 2015? They would count for the trees of the year from July 2014. Read only, five requests."""
import os, ee
ee.Initialize(ee.ServiceAccountCredentials(None, os.path.expanduser('~/.config/corestack/core-stack-key.json')))
dw = ee.ImageCollection('GOOGLE/DYNAMICWORLD/V1'); india = ee.Geometry.Rectangle([69, 8, 97, 34]); s2 = ee.ImageCollection('COPERNICUS/S2_HARMONIZED')
print('world, 27 to 30 June 2015:', dw.filterDate('2015-06-27', '2015-07-01').size().getInfo())
print('India, July 2015:', dw.filterBounds(india).filterDate('2015-07-01', '2015-08-01').size().getInfo(), ' to 31 December 2015:', dw.filterBounds(india).filterDate('2015-07-01', '2016-01-01').size().getInfo())
f = dw.filterBounds(india).filterDate('2015-06-01', '2016-07-01').aggregate_min('system:time_start'); print('first over India:', ee.Date(f).format('YYYY-MM-dd').getInfo())
print('Sentinel-2 over India, 27 to 30 June 2015:', s2.filterBounds(india).filterDate('2015-06-23', '2015-07-01').size().getInfo())
