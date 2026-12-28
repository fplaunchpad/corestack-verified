"""Which images give the greenness of 25 January to 9 February 2022 at surveyed fields of Uttar Pradesh? Looks at 150 fields drawn with a fixed seed. Prints a table."""
import os, json, ee, numpy as np, pathlib
from concurrent.futures import ThreadPoolExecutor
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'; key = os.path.expanduser(os.environ['CORESTACK_KEY']); i = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(i['client_email'], key), project=i['project_id'])
p, s = np.load(D / 'pixels.npz'), np.load(D / 'mustard_qa60.npz'); ix = np.random.default_rng(1).choice(s['pixel'], 150, replace=False)
F = [ee.Feature(ee.Geometry.Point([float(p['x'][k]) * 10 + 5, float(p['y'][k]) * 10 + 5], f"EPSG:{32600 + int(p['zone'][k])}"), {'i': int(k)}) for k in ix]
def ask(a):
    name, col, red, nir, qa, part = a; fc = ee.FeatureCollection(F[part * 50:part * 50 + 50]); c = ee.ImageCollection(col).filterDate('2022-01-25', '2022-02-10').filterBounds(fc)
    if name == 'Sentinel-2': c = c.linkCollection(ee.ImageCollection('GOOGLE/CLOUD_SCORE_PLUS/V1/S2_HARMONIZED'), ['cs_cdf'])
    def f(im):
        q = im.select('cs_cdf') if name == 'Sentinel-2' else ee.Image(1)
        return im.normalizedDifference([nir, red]).rename('v').addBands(im.select(qa).unmask(0).rename('q')).addBands(q.unmask(-1).rename('s')).reduceRegions(fc, ee.Reducer.first(), 10).filter(ee.Filter.notNull(['v'])).map(lambda g: ee.Feature(None, g.toDictionary()).set('d', im.date().format('MM-dd')))
    return name, [g['properties'] for g in c.map(f).flatten().getInfo()['features']]
jobs = [(n, c, r, k, q, t) for n, c, r, k, q in (('Landsat 7', 'LANDSAT/LE07/C02/T1_TOA', 'B3', 'B4', 'QA_PIXEL'), ('Landsat 8', 'LANDSAT/LC08/C02/T1_TOA', 'B4', 'B5', 'QA_PIXEL'), ('Sentinel-2', 'COPERNICUS/S2_HARMONIZED', 'B4', 'B8', 'QA60')) for t in range(3)]; out = {}
with ThreadPoolExecutor(6) as pool:
    for n, g in pool.map(ask, jobs): out.setdefault(n, []).extend(g)
print('                    looks  kept by the code  cloudy by the better mask, of those kept   median greenness: cloudy, clear')
for n, g in out.items():
    v, q, z = np.array([x['v'] for x in g]), np.array([int(x['q']) for x in g]), np.array([x['s'] for x in g]); keep = (q >> 10) & 3 == 0 if n == 'Sentinel-2' else (q >> 4) & 1 == 0; bad = z < .6 if n == 'Sentinel-2' else q & 15 != 0
    m = lambda a: f'{np.median(v[a]):6.2f}' if a.any() else '     -'; print(f'  {n:12}{len(g):10}{keep.mean():18.0%}{bad[keep].mean():30.0%}{"":28}{m(keep & bad)}{m(keep & ~bad)}')
    for t in sorted({x['d'] for x in g}): w = np.array([x['d'] == t for x in g]); print(f'      {t}{w.sum():9}{keep[w].mean():18.0%}{bad[w & keep].mean() if (w & keep).any() else 0:30.0%}{"":28}{m(w & keep & bad)}{m(w & keep & ~bad)}')
