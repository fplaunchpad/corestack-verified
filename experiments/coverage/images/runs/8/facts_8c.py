"""Request 3: which cells of GLDAS a pixel of the forest sees. Points only: a row of 1 degree near 13.4 N, and a row across the coast at Chennai."""
import pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from earth import *
ROW = [[round(77.55 + .1 * i, 3), 13.4] for i in range(11)]; COAST = [[round(80.0 + .05 * i, 3), 13.1] for i in range(13)]
def ask():
    scene = ee.ImageCollection('LANDSAT/LC08/C02/T1_L2').filterBounds(ee.Geometry.Point([78.05, 13.4])).filterDate('2022-12-01', '2023-02-01').first(); proj = scene.select('SR_B5').projection(); bands = ['Tair_f_inst', 'RootMoist_inst']
    g = ee.ImageCollection('NASA/GLDAS/V021/NOAH/G025/T3H').filterDate(scene.date().advance(-12, 'hour'), scene.date().advance(12, 'hour')).select(bands); own = g.first().projection(); mean = g.mean()
    def row(image, points): f = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(p), {'n': i}) for i, p in enumerate(points)]); r = f.map(lambda q: q.set(ee.Image(image).unmask(-9999).reduceRegion(ee.Reducer.first(), q.geometry(), 30))); return ee.Dictionary({b: r.aggregate_array(b) for b in bands})
    forms = {'as the code': mean.resample('bilinear').reproject(crs=proj, scale=30), 'cell of 0.25 degrees': mean.reproject(own), 'each image first, then the mean': g.map(lambda i: i.resample('bilinear').reproject(crs=proj, scale=30)).mean(), 'mean on its grid, then bilinear': mean.setDefaultProjection(own).resample('bilinear').reproject(crs=proj, scale=30)}
    return ee.Dictionary({'scene': scene.id(), 'time': scene.date().millis(), 'images': g.aggregate_array('system:time_start'), 'grid of one image': own.transform(), 'grid of the mean': mean.projection().transform(),
        'row': ee.Dictionary({k: row(v, ROW) for k, v in forms.items()}), 'coast': ee.Dictionary({k: row(v, COAST) for k, v in forms.items()})})
a = once('weather at points', ask)
if 'error' in a: print(a); raise SystemExit
print({k: v for k, v in a.items() if k not in ('row', 'coast')})
for w, pts in (('row', ROW), ('coast', COAST)):
    print(w, [p[0] for p in pts])
    for b in ('Tair_f_inst', 'RootMoist_inst'):
        for k, v in a[w].items(): print(f'  {b:15} {k:32}', [round(x, 2) for x in v[b]])
