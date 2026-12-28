"""rule_1.md beside CoRE Stack's functions and the library that they call, on made-up input."""
import warnings; warnings.filterwarnings('ignore')
import json, random, logging, numpy as np, pandas as pd, geopandas as gpd, shapely
from affine import Affine
from rasterio.features import geometry_mask
from shapely.geometry import MultiPolygon, Point, Polygon, box as sbox
from pull import pull
from rule_1 import *
import rule_1 as T
rnd = random.Random(5); m = DEG // 1000
print('section 2: points of made-up rings, `side` beside buffer(0), `odd` beside make_valid')
tot = bad = odd = both = 0
def ring(k): return [(rnd.randint(0, 24) * m, rnd.randint(0, 24) * m) for _ in range(k)]
for case, make in (('one ring', lambda: [[ring(rnd.choice((4, 5, 6, 7)))]]), ('hole', lambda: [[ring(5), ring(3)]]), ('two parts', lambda: [[ring(3)], [ring(4)]]), ('parts and hole', lambda: [[ring(4), ring(3)], [ring(3)]])):
    k = tot = bad = odd = both = 0
    while k < 220:
        o = make(); f = lambda r: [(x / DEG, y / DEG) for x, y in r]
        if any(twice(r) == 0 for p in o for r in p): continue
        g = MultiPolygon([(f(p[0]), [f(r) for r in p[1:]]) for p in o])
        if g.is_valid: continue
        k += 1; b, v = g.buffer(0), shapely.make_valid(g); rs = [r for p in o for r in p]; R_ = regions(o)
        for _ in range(25):
            p = (rnd.randint(0, 24000) * m // 1000 + 137, rnd.randint(0, 24000) * m // 1000 + 71); q = Point(p[0] / DEG, p[1] / DEG)
            if g.boundary.distance(q) < 1e-9: continue
            t = tuple(turns(r, p) for r in rs); tot += 1; bad += b.contains(q) != R_['side'](t)
            w = v.intersects(q); parts = sum(sum(turns(r, p) % 2 for r in part) % 2 for part in o)
            both += parts > 1; odd += w != (parts == 1)
    print(f'  {case}: {tot} points, {bad} and {odd} differ, {both} in two parts')

print('section 3')
h = pull('computing/local_compute_helper.py', {'get_watershed_areas_in_hectares', 'filter_large_watersheds'}, gpd=gpd, pd=pd, np=np, MIN_WATERSHED_AREA_HA=400.0); bad = 0
for _ in range(300):
    k = rnd.randint(1, 6); st = [rnd.choice((None, 400, 399, 401, 500)) for _ in range(k)] if rnd.random() < .7 else [None] * k; w = [rnd.choice((.01, .02, .03)) for _ in range(k)]
    g = gpd.GeoDataFrame(dict(n=range(1, k + 1), area_in_ha=st), geometry=[sbox(78, 13, 78 + a, 13.02) for a in w], crs=4326)
    d = [near(a * 1e4) for a in g.to_crs(6933).area]
    bad += h['filter_large_watersheds'](g).n.tolist() != remain([(a, s and s * 10 ** 8) for a, s in zip(d, st)], 'column', 400 * 10 ** 8)[0]
print('  300 lists,', bad, 'differ')

print('section 4: pixels touched, beside rasterio with all_touched, which the local code uses through rasterstats')
bad = tot = 0
for _ in range(400):
    pts = [(rnd.uniform(0, 8), rnd.uniform(0, 8)) for _ in range(rnd.choice((3, 4, 5)))]; g = Polygon(pts)
    if not g.is_valid: continue
    o = [[[(round(x * m), round(y * m)) for x, y in pts]]]; a = ~geometry_mask([g], (8, 8), Affine(1, 0, 0, 0, -1, 8), all_touched=True)
    z = [[None] * 8 for _ in range(8)]
    for r in range(8):
        for c in range(8): z[r][c] = largest(o, 10 ** 8, 10 ** 8, 0, 0, 0, 'touched', [(c * m, (8 - r) * m, m, m, [[1]])])[0][1] == 1
    tot += 64; bad += int((np.array(z) != a).sum())
print(f'  {tot} pixels, {bad} differ')

print('section 5: names of villages')
vi = pull('computing/surface_water_bodies/swb3_local.py', {'add_village_name_flag'}, gpd=gpd, pd=pd, json=json, PAN_INDIA_VILLAGE_PATH='', PAN_INDIA_VILLAGE_NAME_FIELD='n', _load_reference=lambda *a: V)['add_village_name_flag']; bad = tot = 0
for _ in range(150):
    s = lambda k: [(rnd.randint(0, 12), rnd.randint(0, 12), rnd.randint(1, 5), rnd.randint(1, 5)) for _ in range(k)]
    b, v = s(5), s(8); nm = [rnd.choice(('Asha', 'Tara', 'Do"b', 'Kéré\\1', 'a\tb', None)) for _ in v]; bx = lambda t: sbox(t[0], t[1], t[0] + t[2], t[1] + t[3])
    V = gpd.GeoDataFrame(dict(n=nm), geometry=[bx(t) for t in v], crs=4326); g = vi(gpd.GeoDataFrame(geometry=[bx(t) for t in b], crs=4326)); ol = lambda t: [[[(x * m, y * m) for x, y in ((t[0], t[1]), (t[0] + t[2], t[1]), (t[0] + t[2], t[1] + t[3]), (t[0], t[1] + t[3]))]]]
    r = names([ol(t) for t in b], [], list(zip(nm, map(ol, v))), 'touch'); tot += 5
    bad += sum((x, y, z) != (a[4], a[5], a[6]) for x, y, z, a in zip(g.intersecting_villages_count, g.village_name, g.intersecting_villages, r))
print(f'  {tot} bodies, {bad} differ')

print('section 6')
ce = pull('computing/surface_water_bodies/swb4_local.py', {'waterbody_wbc_intersection_local', '_fill_missing_area', '_load_census_points', 'CENSUS_BUFFER_M'}, gpd=gpd, pd=pd, np=np, logger=logging.getLogger('x'), PAN_INDIA_WATERBODIES_CENSUS_PATH='')
kx, ky = 108_484_539, 110_630_490; bad = tot = skip = 0
for _ in range(120):
    bs = [(rnd.randint(0, 500), rnd.randint(0, 500), rnd.randint(10, 80), rnd.randint(10, 80)) for _ in range(6)]; ps = [(rnd.randint(-50, 600), rnd.randint(-50, 600)) for _ in range(8)]
    sz = rnd.sample(range(100, 90000), 14); u = 10 ** -5; f = DEG // 10 ** 5
    P = [(round(78 * DEG) + x * f, 13 * DEG + y * f, kx, ky, s if rnd.random() < .8 else M, [str(i), rnd.choice((None, 'dry')), rnd.choice((None, 'Asha'))]) for i, ((x, y), s) in enumerate(zip(ps, sz))]
    O = [[[[(78 * DEG + a * f, 13 * DEG + b * f) for a, b in ((x, y), (x + w, y), (x + w, y + q), (x, y + q))]]] for x, y, w, q in bs]
    if any(abs((distance2(o, p[:2], kx, ky) or 0) - 90_000 ** 2) < 90_000 * 2 * 100 for o in O for p in P): skip += 1; continue
    B = [(o, s, ['w%d' % i, 'mud']) for i, (o, s) in enumerate(zip(O, sz[8:]))]
    C = gpd.GeoDataFrame(dict(unique_id=[p[5][0] for p in P], state_name='x', water_spread_area_of_water_body=[p[4] and p[4] / 1e4 for p in P], storage_capacity_water_body_original=0., max_depth_water_body_fully_filled=0., bed=[p[5][1] for p in P], owner=[p[5][2] for p in P]), geometry=[Point(p[0] / DEG, p[1] / DEG) for p in P], crs=4326)
    C['water_spread_area_of_water_body'] = C['water_spread_area_of_water_body'].astype(float); ce['_load_census_points'] = lambda *a: C.copy()
    g = gpd.GeoDataFrame(dict(UID=[b[2][0] for b in B], bed='mud', area_ored=[b[1] / 1e4 for b in B]), geometry=[sbox(78 + x * u, 13 + y * u, 78 + (x + w) * u, 13 + (y + q) * u) for x, y, w, q in bs], crs=4326)
    r = ce['waterbody_wbc_intersection_local'](g, 'x'); _, k, head, rows = census(B, P, 90_000, 'zero', 'closest', ['UID', 'bed'], ['unique_id', 'bed', 'owner'])
    for i, row in enumerate(rows):
        tot += 1; z = r.iloc[i]; own = z.owner if isinstance(z.owner, str) else None
        bad += (z.census_id, z.bed, own) != (str(row[2]) if k[i] else 'NA', row[1], row[3] if k[i] else 'NA')
print(f'  {tot} bodies, {bad} differ, {skip} layouts with a distance within 0.1 m of 90 m left out')
