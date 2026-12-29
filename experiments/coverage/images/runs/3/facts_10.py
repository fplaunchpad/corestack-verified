"""Entry 231: the project's own functions on two made-up square sites of 200 m, near Chintamani and in Punjab, beside the area on the ellipsoid. And entries 148 and 230: what the standard series writes for a site without a value."""
from region import *
begin(); D = ee.Dictionary; m = project_module('computing/plantation/utils/lulc_attachment.py'); m.GEE_DATASET_PATH = 'projects/corestack-datasets/assets/datasets'; m.INDIA_SAT_LULC_V3_PAN_INDIA = '/LULC_v3_river_basin/pan_india_lulc_v3_'; m.LAND_COVER_CLASSIFICATION_10_METER = 'GOOGLE/DYNAMICWORLD/V1'
import math
def square(x, y): d, e = 100 / (111319.49 * math.cos(math.radians(y))), 100 / 110700; return ee.Geometry.Polygon([[[x - d, y - e], [x + d, y - e], [x + d, y + e], [x - d, y + e]]])
sites = ee.FeatureCollection([ee.Feature(square(*p), {'uid': n}) for n, p in (('Chintamani', (78.05, 13.4)), ('Punjab', (75.8, 31.0)))])
def run():
    a = m.get_lulc_data(sites, 2022, 2022); return a.map(lambda f: ee.Feature(None, f.toDictionary()).set({'ha': f.geometry().area(.1).divide(10000), 'at': f.geometry().centroid(1).coordinates()}))
import json
for f in table('231 the project', run):
    print(f['uid'], [round(t, 3) for t in f['at']], 'ha', round(f['ha'], 4), {k: (round(sum(v for c, v in json.loads(f[k])[0].items() if c != 'year'), 3), json.loads(f[k])[0]) for k in ('IS_LULC', 'DW_LULC')})
# entry 230: the whole function with made-up images, of which the second has nothing in the site
n = project_module('computing/plantation/utils/ndvi_attachment.py'); i, j = columns(); kept = []
made = ee.ImageCollection([i.multiply(k).updateMask(int(k != 2)).rename('gapfilled_NDVI_lsc').set('system:time_start', ee.Date('2022-07-01').advance(16 * (k - 1), 'day').millis()) for k in (1, 2, 3)])
n.Get_Padded_NDVI_TS_Image = lambda *a: made; n.is_gee_asset_exists = lambda *a: False; n.export_vector_asset_to_gee = lambda fc, *a: kept.append(fc) or 'made-up'; n.check_task_status = lambda *a: None; n.merge_assets_chunked_on_year = lambda *a: None
# one band: Earth Engine names the figure `mean`, the function looks for the name of the band. The images of the project have three bands, so their figures have the names of the bands
few = made; more = made.map(lambda k: k.addBands(k.multiply(0).rename('SummaryQA')).addBands(k.rename('timestamp')).copyProperties(k, ['system:time_start']))
def series(images):
    global made
    made = images; n.get_ndvi_data(ee.FeatureCollection([ee.Feature(ee.Geometry.Polygon([[[78, 13.4], [78.001, 13.4], [78.001, 13.401], [78, 13.401]]]), {'uid': u}) for u in ('a', 'a', 'b')]), 2022, 2022, '', '')
    return kept[-1].map(lambda f: ee.Feature(None, f.toDictionary()))
print('one band', table('230 the project, a gap and a uid twice', lambda: series(few)))
print('three bands', table('230 the project, three bands', lambda: series(more)), total())
