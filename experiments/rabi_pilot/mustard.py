"""Why does the land cover map call winter mustard fallow? Runs CoRE Stack's own series of greenness (cropping_frequency.py, from its checkout, not copied here)
at surveyed fields, July 2021 to June 2022, with its cloud mask and with Cloud Score+ in its place. Read only on Earth Engine.
usage: mustard.py fetch qa60|cloudscore|landsat|both [PARTS]        CORESTACK_KEY is the path of the key. Writes mustard_MASK.npz: 23 values for each pixel
       mustard.py table                                the class of the nearest of the 41 curves, against the published map and the survey
One pixel in the middle of each field of wheat, mustard and fallow in Uttar Pradesh."""
import importlib.util, json, os, pathlib, sys, time, types, numpy as np
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; D = here.parents[1] / 'native/build/rabi_pilot'; CORE = here.parents[1] / '.tools/core-stack-backend'; START, END = '2021-07-01', '2022-06-30'
f, r, p = (np.load(D / n) for n in ('fields.npz', 'regions.npz', 'pixels.npz')); crop = dict(zip(f['field'].tolist(), f['crop'].tolist())); region = dict(zip(r['field'].tolist(), r['region'].tolist()))
u, start, n = np.unique(p['field'], return_index=True, return_counts=True); use = np.array([a + m // 2 for i, a, m in zip(u.tolist(), start, n) if region[i] == 3 and crop[i] in (1, 2, 4)])
def clear(f): return lambda i: f(i.updateMask(i.select('QA_PIXEL').bitwiseAnd(31).eq(0)))  # no fill, dilated cloud, cirrus, cloud or shadow
def fetch(mask, some):
    import ee
    key = os.path.expanduser(os.environ['CORESTACK_KEY']); info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
    sys.path.insert(0, str(CORE))
    # utilities/constants.py takes paths from Django's settings and from a configuration, which this series does not use.
    class Any(types.ModuleType):
        def __getattr__(s, name): return (pathlib.Path('none') if 'config' in s.__name__ else 'none') if not name.startswith('__') else super().__getattribute__(name)
    for name in ('nrm_app', 'nrm_app.settings', 'computing', 'computing.config_loader'): sys.modules[name] = Any(name)
    s = importlib.util.spec_from_file_location('cropping_frequency', CORE / 'computing/lulc/utils/cropping_frequency.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
    if mask == 'landsat': m.maskL7cloud, m.maskL8cloud = clear(m.maskL7cloud), clear(m.maskL8cloud)
    if mask in ('cloudscore', 'both'):
        bands, names = ['B2', 'B3', 'B4', 'B8', 'B11', 'B12'], ['BLUE', 'GREEN', 'RED', 'NIR', 'SWIR1', 'SWIR2']; old = m.Get_L7_L8_S2_ImageCollections; own = clear(m.maskL7cloud), clear(m.maskL8cloud)
        def images(a, b, roi):
            if mask == 'both': m.maskL7cloud, m.maskL8cloud = own
            l7, l8, _ = old(a, b, roi); s2 = ee.ImageCollection(m.SENTINEL2_LEVEL_1C_TOA).filterDate(a, b).filterBounds(roi).linkCollection(ee.ImageCollection('GOOGLE/CLOUD_SCORE_PLUS/V1/S2_HARMONIZED'), ['cs_cdf'])
            return l7, l8, s2.map(lambda i: i.updateMask(i.select('cs_cdf').gte(.6)).select(bands).rename(names))
        m.Get_L7_L8_S2_ImageCollections = images
    def part(ix):
        z = int(p['zone'][ix[0]]); crs = f'EPSG:{32600 + z}'; points = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([float(p['x'][i]) * 10 + 5, float(p['y'][i]) * 10 + 5], crs), {'i': int(i)}) for i in ix])
        roi = points.geometry().bounds(1, 'EPSG:4326').buffer(100).bounds(1, 'EPSG:4326'); image, _ = m.Get_Padded_NDVI_TS_Image(START, END, roi); names = [f'b{k}' for k in range(23)]
        for attempt in range(4):
            try: got = image.rename(names).unmask(-9999).reduceRegions(points, ee.Reducer.first(), 10, crs).select(['i'] + names, None, False).getInfo()['features']; break
            except ee.EEException as e:
                if attempt == 3: raise
                print('again:', str(e)[:80], flush=True); time.sleep(8 * (attempt + 1))
        return [(q['properties']['i'], [q['properties'].get(k, -9999) for k in names]) for q in got]
    o = use[np.lexsort((p['y'][use] // 256, p['x'][use] // 256))]; parts = np.array_split(o, len(o) // 40)[:some]; begin = time.time()
    with ThreadPoolExecutor(6) as pool: got = sum(pool.map(part, parts), [])
    i = np.array([a for a, _ in got]); v = np.array([b for _, b in got], 'f4'); np.savez(D / f'mustard_{mask}{"_try" if some else ""}.npz', pixel=i, field=p['field'][i], values=np.where(v == -9999, np.nan, v)); print(mask, v.shape, f'{(v == -9999).mean():.1%} missing, {time.time() - begin:.0f} s in {len(parts)} parts', flush=True)
def nearest(v, curves):
    """The class of the curve at the least squared distance, as cropping_frequency.py has it, over the values that are there."""
    d = np.nansum((v[:, None] - curves['v'][None]) ** 2, 2); return curves['c'][d.argmin(1)]
def table():
    q = [x for x in json.load(open(D / 'clusters.json')) if x['class'] != 12]; curves = {'v': np.array([[x[f'{k}_gapfilled_NDVI_lsc'] for k in range(23)] for x in q]), 'c': np.array([x['class'] for x in q])}
    m = np.load(D / 'earth_maps.npz'); at = {i: j for j, i in enumerate(m['pixel'].tolist())}; s = {n: np.load(D / f'mustard_{n}.npz') for n in ('qa60', 'cloudscore', 'both')}; common = sorted(set(at).intersection(*(a['pixel'].tolist() for a in s.values())))
    v = {n: a['values'][[{i: j for j, i in enumerate(a['pixel'].tolist())}[i] for i in common]] for n, a in s.items()}; g = {n: nearest(a, curves) for n, a in v.items()}; c = np.array([crop[k] for k in p['field'][common].tolist()]); maps = m['values'][[at[i] for i in common]].astype(int)
    farm = np.isin(maps, [8, 9, 10, 11]).all(1); print(f'{len(common)} pixels, {farm.sum()} of them cropland in both published maps, and only these are used'); second = lambda a: np.isin(a, [9, 10, 11])
    for j, n in enumerate(('v3', 'v4')): print(f'the class from the project\'s series is that of published {n}: {(g["qa60"] == maps[:, j])[farm].mean():.0%}; a winter crop or none, the same: {(second(g["qa60"]) == second(maps[:, j]))[farm].mean():.0%}')
    print('\nshare of pixels without a winter crop (class 8)      published v3  published v4   its masks   Sentinel right   both right')
    for k, name in ((1, 'wheat'), (2, 'mustard'), (4, 'fallow in the survey')): i = farm & (c == k); print(f'  {name:22}{i.sum():6}{"":20}' + ''.join(f'{(~second(a[i])).mean():12.0%}' for a in (maps[:, 0], maps[:, 1], g['qa60'], g['cloudscore'], g['both'])))
    days = [str(np.datetime64(START) + np.timedelta64(16 * k, 'D'))[5:] for k in range(23)]; print('\nmedian greenness' + ' ' * 22 + ' '.join(days))
    for k, name in ((1, 'wheat'), (2, 'mustard'), (4, 'fallow')):
        for n in v: i = farm & (c == k); print(f'  {name:10}{n:26}' + ' '.join(f'{x:5.2f}' for x in np.nanmedian(v[n][i], 0)))
    print('\nshare of pixels with greenness below 0.15, wheat and mustard')
    for n in v: i = farm & (c != 4); print(f'  {n:36}' + ' '.join(f'{x:5.0%}' for x in (v[n][i] < .15).mean(0)))
if __name__ == '__main__':
    if sys.argv[1] == 'fetch': fetch(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else None)
    if sys.argv[1] == 'table': table()
