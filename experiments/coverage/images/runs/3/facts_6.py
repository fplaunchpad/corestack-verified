"""Entry 155 on one real watershed of Chintamani, 3_7453, the smallest (501 ha): the project's own series and masks beside the published layer, and the pixels themselves for an exact calculation."""
import json, datetime
from region import *
begin(); R = ee.Reducer; D = ee.Dictionary; ROOT = HERE.parents[4]; UID = '3_7453'
W = [f for f in json.loads((ROOT / 'native/build/india/watersheds.json').read_text())['features'] if f['properties']['uid'] == UID][0]['geometry']
roi = ee.FeatureCollection([ee.Feature(ee.Geometry(W), {'uid': UID})])
start = datetime.date(2017, 7, 1) + datetime.timedelta(364 * 5); days = [str(start + datetime.timedelta(14 * k)) for k in (8, 15, 24)]
n = project_module('computing/misc/hls_interpolated_ndvi.py')
series = lambda: n.get_padded_ndvi_ts_image(str(start), str(start + datetime.timedelta(364)), roi, 14).filter(ee.Filter.inList('system:time_start', [ee.Date(d).millis() for d in days])).select('gapfilled_NDVI_lsc')
def stack():
    l = ee.Image(f'projects/corestack-datasets/assets/datasets/lulc_v4/pan_india/lulc_v4_{start.year}_{start.year + 1}').clip(roi.geometry())
    m = {'crop': l.remap([8, 9, 10, 11], [1] * 4, 0), 'tree': l.eq(6).Or(l.eq(13)), 'shrub': l.eq(12)}
    return series().toBands().rename(days), m, l
def means(r):
    nd, m, l = stack(); return ee.Image.cat([nd.updateMask(m[c]).rename([f'{c}_{d}' for d in days]) for c in m]).reduceRegions(collection=roi, reducer=r, scale=30, tileScale=4).first().toDictionary()
got = {k: once(f'155 {UID} {k}', lambda: means(r)) for k, r in (('mean', R.mean()), ('sum', R.sum()), ('count', R.count()))}
B = ROOT / 'native/build/pipelines/B'
for c in ('crop', 'tree'):
    p = [f['properties'] for f in json.loads((B / f'ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_{c}.json').read_text())['features'] if f['properties']['uid'] == UID][0]
    for d in days: k = f'{c}_{d}'; print(k, 'published', p.get(d), 'here', got['mean'].get(k), 'weight of the pixels', round(got['sum'][k] / got['mean'][k], 2), 'count', got['count'].get(k))
for d in days: k = f'shrub_{d}'; print(k, got['mean'].get(k), got['count'].get(k))
def pixels():
    nd, m, l = stack(); return ee.Image.cat([ee.Image.pixelLonLat(), nd.select(1).unmask(-9), l.unmask(0)]).rename(['lon', 'lat', 'nd', 'class']).reduceRegion(R.toList(4), ee.Geometry(W).buffer(50, 1), 30, maxPixels=40000)
a = once(f'155 {UID} the pixels, and 50 m around', pixels); print('pixels', {k: len(v) if isinstance(v, list) else v for k, v in a.items()} if isinstance(a, dict) else a, total())
