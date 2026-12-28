"""The rule against the project's functions on real watersheds: villages play the aquifers and blocks; made-up farms on the real land cover."""
import random, sys, os, types, time
from project import *
from fractions import Fraction as F
from shared import of_json, rect
Q = R.parent.parent; rnd = random.Random(11)
load = lambda p: json.load(open(Q / p), parse_float=str)['features']
W = load('native/build/india/watersheds.json')[::4]; V = load('native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json')
num = lambda fs: [shape({'type': f['geometry']['type'], 'coordinates': json.loads(json.dumps(f['geometry']['coordinates']).replace('"', ''))}) for f in fs]
w, v = num(W), num(V); names = ['Granite', 'Alluvium', 'Basalt', 'Gneiss', '']; texts = [('Upto 2%', 200), ('Upto 6%', 600), ('1-1.5%', 150), ('-', None)]
nr = [rnd.randrange(5) for _ in V]; ty = [rnd.randrange(4) for _ in V]
a = aquifers(*[(names[i], texts[j][0], g) for i, j, g in zip(nr, ty, v)]); ws = gpd.GeoDataFrame({'uid': range(len(w))}, geometry=w, crs=4326)
out, sys.stdout = sys.stdout, open(os.devnull, 'w'); full = aq['_compute_aquifer_properties_for_watersheds'](ws, a); part = aq['compute_watershed_specific_yield'](ws, aq['_prepare_aquifers_for_intersection'](a))
so_ = so['_compute_soge_for_watersheds'](ws.copy(), gpd.GeoDataFrame({'class': [str(i) for i in range(len(v))], 'objectid': range(1, len(v) + 1)}, geometry=v, crs=4326)); sys.stdout = out
tree = shapely.STRtree(v); d = dict(whole=0, part=0, known=0, stage=0); cls = same = 0; tie = 0; dbl = 0
for i, f in enumerate(W):
    near = sorted(tree.query(w[i], predicate='intersects')); sh = of_json(f['geometry'])
    y = rule.yields(sh, [(texts[ty[k]][1], of_json(V[k]['geometry'])) for k in near], F(0)); o = rule.overlaps(sh, [(int(k) + 1, of_json(V[k]['geometry'])) for k in near]); l = rule.largest(o)
    d['whole'] = max(d['whole'], abs(full.total_weighted_yield[i] - y['whole'] / 1e6))
    if y['part'] is None: print('no yield known', i, part.weighted_avg_yeild[i])
    else: d['part'] = max(d['part'], abs(part.weighted_avg_yeild[i] - y['part'] / 1e6))
    if o['double'] == 0: d['known'] = max(d['known'], abs(part.yield_known_share[i] - y['known'] / 1e6))
    else: dbl += 1
    d['stage'] = max(d['stage'], abs(so_.pct_area_soge[i] / 100 - l['share'] / 1e6)); same += int(so_.soge_objectid[i]) == l['key'] or (print('other largest', i, so_.soge_objectid[i], l) or 0); tie += l['tie']
    n = rule.rocks(sh, [(nr[k] + 1 if nr[k] < 4 and texts[ty[k]][1] else 0, of_json(V[k]['geometry'])) for k in near], 2, 'polygon'); cls += n['cls'] == full.aquifer_class[i]
print(len(W), 'watersheds. Largest differences', {k: '%.1e' % x for k, x in d.items()}, '| places twice in', dbl, '| same largest', same, 'ties', tie, '| same class', cls)
# farms on the real land cover
years = range(2017, 2026); src = {y: rasterio.open(Q / f'native/build/india/{y}.tif') for y in years}; s0 = src[2017]; T = s0.transform; arr = {y: src[y].read(1) for y in years}
def paths(y, z, d=None): return [str(Q / f'native/build/india/{y}.tif')]
m = types.ModuleType('computing.local_compute_helper'); m.__dict__.update({k: h[k] for k in ('ALL_CROP_CLASSES', 'SINGLE_CROP_CLASSES', 'compute_cropping_intensity')}, LULC_BASE_DIR='', resolve_lulc_raster_paths=paths)
sys.modules['computing'] = types.ModuleType('computing'); sys.modules['computing.local_compute_helper'] = m
farms = []
while len(farms) < 60:
    r, c = rnd.randrange(500, s0.height - 500), rnd.randrange(500, s0.width - 500)
    if arr[2020][r, c] not in (8, 9, 10, 11): continue
    x, y = T * (c, r); e = rnd.choice([1e-4, 3e-4, 8e-4]); p = Polygon([(round(x + e * a + rnd.uniform(-e, e) / 3, 7), round(y + e * b + rnd.uniform(-e, e) / 3, 7)) for a, b in ((0, 0), (1, 0), (1, 1), (0, 1))])
    if p.is_valid: farms.append(p)
out, sys.stdout = sys.stdout, open(os.devnull, 'w'); ci = et['compute_farm_cropping_intensity'](gpd.GeoDataFrame({'farm_id': range(60)}, geometry=farms, crs=4326), years); sys.stdout = out
g = (T.c, T.f, T.a, -T.e, s0.height, s0.width); top = 0; n = 0; mt = 0; band = np.stack([arr[2017].astype('float32'), np.where(arr[2020] == 8, np.nan, arr[2020]).astype('float32')])
for i, p in enumerate(farms):
    sh = [[[(repr(x), repr(y)) for x, y in p.exterior.coords[:-1]]]]; maps = [lambda q, y=y: int(arr[y][q]) for y in years]
    A, I = rule.pixels(sh, g); keep = rule.pixels; rule.pixels = lambda *a: (A, I)
    for k, y in enumerate(years):
        z = rule.intensity(sh, g, maps, k, 'zero')['intensity']; q = ci[(ci.farm_id == i) & (ci.year == y)].crop_intensity.iloc[0]; top = max(top, abs(z / 1e4 - q)); n += 1
    got = et['_extract_farm_zonal_means'](band, p, T)
    for b, e in ((0, got[0]), (1, got[1])):
        z = rule.mean(sh, g, lambda q: None if np.isnan(band[(b, *q)]) else float(band[(b, *q)]))['mean']
        if (z is None) != bool(np.isnan(e)): print('one is empty', i, b, z, e)
        elif z is not None: mt = max(mt, abs(z / 1e4 - e))
    rule.pixels = keep
print('60 farms, 9 years: intensity differs by at most %.1e (half a unit is 5e-05), means by %.1e' % (top, mt))
