"""Reads CoRE Stack's published classes and monthly Sentinel series at the surveyed fields, on Earth Engine. Read only, nothing is exported.
usage: earth.py maps | s2 | s1 | s2:YEAR | s1:YEAR  [FIRST_FIELD COUNT]     CORESTACK_KEY is the path of the key.

At most nine pixels of a field are read, spread over it. Writes earth_maps.npz (classes of each pixel) and earth_s2.npz, earth_s1.npz
(mean over the field's pixels, for each month from July 2021 to June 2022), or from July of YEAR, and then the name ends with YEAR."""
import json, os, pathlib, sys, time, ee, numpy as np
from concurrent.futures import ThreadPoolExecutor
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'
key = os.path.expanduser(os.environ['CORESTACK_KEY']); info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
what, _, first_year = sys.argv[1].partition(':'); ending = '_' + first_year if first_year else ''; first_year = int(first_year or 2021); first, count = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, 10**9)
p = np.load(D / 'pixels.npz'); u, start, n = np.unique(p['field'], return_index=True, return_counts=True); use = []
for i, m in list(zip(start, n))[first:first + count]: use += [i + int((j + .5) * m / min(m, 9)) for j in range(min(m, 9))]
use = np.array(use)
def months(): return [(first_year + (6 + k) // 12, (6 + k) % 12 + 1) for k in range(12)]
CORE = 'projects/corestack-datasets/assets/datasets/'
def image(region):
    if what == 'maps':
        return ee.Image.cat([ee.Image(CORE + a).select([0], [b]).unmask(-1).toFloat() for a, b in
            ((f'LULC_v3_river_basin/pan_india_lulc_v3_2021_2022', 'v3'), ('lulc_v4/pan_india/lulc_v4_2021_2022', 'v4'))]), ['v3', 'v4']
    out, names = [], []
    for y, m in months():
        a = ee.Date.fromYMD(y, m, 1); b = a.advance(1, 'month')
        if what == 's2':
            c = ee.ImageCollection('COPERNICUS/S2_SR_HARMONIZED').filterBounds(region).filterDate(a, b).linkCollection(ee.ImageCollection('GOOGLE/CLOUD_SCORE_PLUS/V1/S2_HARMONIZED'), ['cs_cdf'])
            bands = ['B2', 'B3', 'B4', 'B8', 'B11', 'B12']; empty = ee.Image.constant([0] * 6).rename(bands).toFloat().updateMask(0)
            i = ee.ImageCollection(c.map(lambda q: q.select(bands).toFloat().updateMask(q.select('cs_cdf').gte(.6)))).merge(ee.ImageCollection([empty])).median()
        else:
            c = ee.ImageCollection('COPERNICUS/S1_GRD').filterBounds(region).filterDate(a, b).filter(ee.Filter.eq('instrumentMode', 'IW')).filter(ee.Filter.listContains('transmitterReceiverPolarisation', 'VH'))
            bands = ['VV', 'VH']; empty = ee.Image.constant([0] * 2).rename(bands).toFloat().updateMask(0)
            i = ee.ImageCollection(c.select(bands).map(lambda q: q.toFloat())).merge(ee.ImageCollection([empty])).mean()
        names += [f'{b}_{y}_{m:02}' for b in bands]; out.append(i.rename([f'{b}_{y}_{m:02}' for b in bands]).unmask(-9999))
    return ee.Image.cat(out), names
def part(ix):
    z = int(p['zone'][ix[0]]); crs = f'EPSG:{32600 + z}'
    points = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([float(p['x'][i]) * 10 + 5, float(p['y'][i]) * 10 + 5], crs), {'i': int(i)}) for i in ix])
    i, names = image(points.geometry().bounds(1, 'EPSG:4326'))
    for attempt in range(4):
        try:
            f = i.reduceRegions(points, ee.Reducer.first() if len(names) > 1 else ee.Reducer.first().setOutputs(names), 10, crs).select(['i'] + names, None, False).getInfo()['features']; break
        except ee.EEException as e:
            if attempt == 3: raise
            time.sleep(5 * (attempt + 1))
    return names, [(q['properties']['i'], [q['properties'].get(k, -9999) for k in names]) for q in f]
if __name__ == '__main__':
    size = 900 if what == 'maps' else 300; begin = time.time()
    order = use[np.lexsort((p['y'][use] // 512, p['x'][use] // 512, p['zone'][use]))]; parts = [q for z in np.unique(p['zone'][order]) for l in [order[p['zone'][order] == z]] for q in np.array_split(l, -(-len(l) // size)) if len(q)]
    with ThreadPoolExecutor(6) as pool: got = list(pool.map(part, parts))
    names = got[0][0]; i = np.array([a for _, l in got for a, _ in l]); v = np.array([b for _, l in got for _, b in l], 'f4'); o = np.argsort(i); i, v = i[o], v[o]; v[v == -9999] = np.nan
    assert (i == np.sort(use)).all()
    np.savez(D / f'earth_{what}{ending}{"" if count == 10**9 else "_try"}.npz', pixel=i, field=p['field'][i], names=names, values=v)
    print(what, v.shape, f'{np.isnan(v).mean():.1%} missing, {time.time() - begin:.0f} s in {len(parts)} parts')
