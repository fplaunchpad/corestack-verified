"""Runs the project's own local functions, read from the checkout, and compares them with second.py.

usage: project.py CHECKOUT RASTER_DIR LAYER_ZIP PIXELS.json WORK_DIR PUBLISHED [CASES] [SEED]
Only the imports of the project's files are left out: they need Django, Celery and Earth Engine, which
the arithmetic does not use. The functions run as they are. WORK_DIR is the folder of inputs.py.
Needs rasterio and geopandas. Exit status 1 when a label, a share, a landform or the area of a row differs
by more than what is stated.
"""
import ast, contextlib, io, json, logging, pathlib, random, sys, tempfile, typing
from collections import Counter
from contextlib import ExitStack
import geopandas as gpd, numpy as np, pandas as pd, rasterio
from rasterio.features import geometry_window
from rasterio.mask import mask
from rasterio.transform import Affine
from rasterio.warp import Resampling, reproject
from shapely.geometry import MultiPolygon, box, mapping
from shapely.ops import unary_union
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import inputs, second
from published import FIVE, SEVEN, exact, slack

repo, tifs, layer, index, work, folder = map(pathlib.Path, sys.argv[1:7])
number, seed = (int(v) for v in (sys.argv[7:] + ['600', '1'][len(sys.argv) - 7:]))
moved = []      # what the project's reproject writes: the landforms on the 10 m grid, then two years

def watched(*args, **kw):
    reproject(*args, **kw); moved.append(kw['destination'])

def load(path, more=()):
    """The assignments of plain values and the functions of one file of the project."""
    env = dict(np=np, pd=pd, gpd=gpd, rasterio=rasterio, mask=mask, mapping=mapping, typing=typing, ExitStack=ExitStack,
               Resampling=Resampling, reproject=watched, logger=logging.getLogger('project'), **dict(more))
    tree = ast.parse((repo / 'computing' / path).read_text())
    keep = [n for n in tree.body if isinstance(n, ast.ClassDef) or isinstance(n, ast.FunctionDef) and not n.decorator_list
            and n.name in WANTED or isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') in WANTED]
    tree.body = keep
    exec(compile(tree, path, 'exec'), env)
    return env

WANTED = {'TERRAIN_CLUSTER_CENTROIDS', 'PLAIN_CLASSES', 'VALLEY_CLASSES', 'HILL_SLOPES_CLASSES', 'RIDGE_CLASSES', 'SLOPY_CLASSES',
          'MIN_WATERSHED_AREA_HA', 'LULC_CLASSES', 'dummy_terrain_props', '_compute_cluster_id', '_fraction',
          'compute_terrain_properties_for_watersheds', 'get_watershed_areas_in_hectares', 'filter_large_watersheds',
          'compute_mode_lulc_array', 'compute_pixel_area_grid', 'aez_lulcXterrain_cluster_centroids', 'PLAIN_LULC_FIELD_MAPPING', 'SLOPE_LULC_FIELD_MAPPING',
          '_compute_plain_lulc_properties_for_feature', '_compute_slope_lulc_properties_for_feature',
          '_assign_plain_clusters', '_assign_slope_clusters'}
helper = load('local_compute_helper.py')
table = load('lulc_X_terrain/utils.py')['aez_lulcXterrain_cluster_centroids']
mode = {'_compute_mode_lulc_array': helper['compute_mode_lulc_array']}
SIDE = {'plains': (load('lulc_X_terrain/lulc_on_plain_cluster_local.py', mode)['_assign_plain_clusters'], 'LxP_cluster', [0, 1, 3]),
        'slopes': (load('lulc_X_terrain/lulc_on_slope_cluster_local.py', mode)['_assign_slope_clusters'], 'LxS_cluster', [0, 3])}


def theirs(zones, form, maps, table=table['aez8']):
    """Labels and shares of the project. The order of the steps is that of its run_ functions."""
    with contextlib.redirect_stdout(io.StringIO()):
        t = helper['compute_terrain_properties_for_watersheds'](zones, form)
        big = helper['filter_large_watersheds'](zones)
        again = helper['compute_terrain_properties_for_watersheds'](big, form) if len(big) else None
    out = {r.uid: {'terrain': r.terrainClusters, 'terrain_shares': [getattr(r, n) for n in FIVE],
                   'plains': -1, 'plains_shares': None, 'slopes': -1, 'slopes_shares': None} for r in t.itertuples()}
    for s, (assign, key, allowed) in SIDE.items():
        some = big[again.terrainClusters.isin(allowed).to_numpy()] if len(big) else big
        if not len(some): continue
        for r in assign(some.reset_index(drop=True), form, table[s], maps).itertuples():
            out[r.uid][s] = getattr(r, key); out[r.uid][s + '_shares'] = [getattr(r, n) for n in SEVEN[s]]
    return out


def compare(mine, them):
    """Which labels differ, and the largest gap of a share where both have shares."""
    wrong = [s for s in ('terrain', *SIDE) if mine[s] != them[s]]
    gap = max([0.0, *(abs(float(a) / 100 - b) for s in ('terrain', *SIDE) if mine[s + '_shares'] and them[s] != -1
                      for a, b in zip(mine[s + '_shares'], them[s + '_shares']))])
    return wrong, gap


count = second.DRAFT._replace(limit=0, **exact(work)); bad = 0

# ---- Chintamani ----
area = {f['properties']['uid']: f['properties']['area_in_ha'] for f in json.loads((folder / 'cluster.json').read_text())['features']}
zones = gpd.read_file(f'zip://{layer}')[['uid', 'geometry']].to_crs(4326); zones['area_in_ha'] = zones.uid.map(area)
form, maps = str(folder / 'landforms.tif'), [str(tifs / f'{y}.tif') for y in (2023, 2024, 2025)]
got = theirs(zones, form, maps)
big30 = {u: (l, i) for u, l, _, i in inputs.coarse(work)}
coarse = {u: second.terrain_of({k: int(((l == k) & i).sum()) for k in range(1, 12)}, count) for u, (l, i) in big30.items()}
fine = {u: (l, m, g, i) for u, l, m, g, i in inputs.windows(index, work / 'landform.bin', (2023, 2024, 2025))}
wrong, gap, wrong_draft, gap_draft, wrong_big, far = Counter(), 0.0, Counter(), 0.0, Counter(), 0
rough = {v['uid']: v for v in json.loads((work / 'coarse.json').read_text())['windows']}
with rasterio.open(form) as f: at_big, crs, size_big = f.transform, f.crs, f.shape
with rasterio.open(maps[0]) as f: at_fine, size_fine = f.transform, f.shape
for u, (l, m, g, i) in fine.items():
    lb, ib = big30[u]
    w, d = compare(second.tally(l, m, [1] * len(g), i, count, coarse[u]), got[u]); wrong.update(w); gap = max(gap, d)
    w, d = compare(second.tally(l, m, g, i), got[u]); wrong_draft.update(w); gap_draft = max(gap_draft, d)
    # The draft with the terrain from the 30 m pixels, by ground area: its shares have a bound.
    v = rough[u]; big = second.terrain_of({k: sum(int(n) * a for n, a in zip(((lb == k) & ib).sum(1), v['ground'])) for k in range(1, 12)})
    w, d = compare(second.tally(l, m, g, i, terrain=big), got[u]); wrong_big.update(w)
    far += d > slack(at_fine.f, -at_fine.e, (int((at_fine.f - at_big.f) / at_fine.e) + 3 * v['row'] - 3, int((at_fine.f - at_big.f) / at_fine.e) + 3 * (v['row'] + len(v['ground'])) + 3))
print(f'Chintamani, {len(fine)} watersheds, 2023 to 2025')
print(f'  numbers of pixels, exact centres, terrain at 30 m: labels that differ {dict(wrong)}, largest gap of a share {gap:.1e} points')
print(f'  the draft, all from 10 m pixels: labels that differ {dict(wrong_draft)}, largest gap of a share {gap_draft:.4f} points')
print(f'  the draft, terrain from 30 m pixels: labels that differ {dict(wrong_big)}, {far} watersheds with a share beyond the bound')
bad += sum(wrong.values()) + (gap > 1e-9) + sum(wrong_draft.values()) + sum(wrong_big.values()) + far

# The project's area of a pixel is on a sphere. On the ellipsoid it is less, by a factor that depends on
# the latitude only: (1 - e2) / (1 - e2 sin(latitude)^2)^2.
def apart(windows, at, size):
    sphere = helper['compute_pixel_area_grid'](at, size[0], 1, crs)[:, 0]; e2 = .0818191908426215 ** 2
    lat = np.radians(at.f + (np.arange(size[0]) + .5) * at.e); ours = sphere * (1 - e2) / (1 - e2 * np.sin(lat) ** 2) ** 2 * 1e4
    return max(float(np.abs(ours[v['row']:][:len(v['ground'])] - v['ground']).max()) for v in windows)
rows = apart(rough.values(), at_big, size_big), apart(json.loads(index.read_text())['windows'], at_fine, size_fine)
print(f'  area of a pixel against the project, brought from its sphere to the ellipsoid: at most {rows[0]:.3f} cm2 apart at 30 m, {rows[1]:.3f} at 10 m')
bad += max(rows) > .51

# The landform that the project gives each 10 m pixel, against landform.bin.
moved.clear(); one = zones.copy(); assign = SIDE['plains'][0]; assign(one, form, table['aez8']['plains'], maps)
pixels = off = 0
place = {v['uid']: v for v in json.loads(index.read_text())['windows']}
with rasterio.open(maps[0]) as r:
    for u, g, theirs_ in zip(one.uid, one.geometry, moved[::3]):
        win = geometry_window(r, [g]); v = place[u]; l, _, _, i = fine[u]
        dr, dc = v['row'] - int(win.row_off), v['col'] - int(win.col_off)
        t = theirs_[dr:dr + l.shape[0], dc:dc + l.shape[1]]
        if t.shape != l.shape: raise SystemExit(f'{u}: the window of the project is smaller')
        t = np.where(np.isfinite(t) & (t > 0), t, inputs.MISSING)
        pixels += int(i.sum()); off += int((i & (t != l)).sum())
print(f'  landform of a 10 m pixel: {off} of {pixels} differ from inputs.py'); bad += off

# ---- Random watersheds ----
def rasters(where, pixels):
    """Two maps: 10 m pixels side by side, three by three under one 30 m pixel of their landform."""
    n = len(pixels); wide = 20; tall = -(-n // wide)
    big = np.zeros((tall + 2, wide + 2), 'u1'); years = np.zeros((3, *big.shape), 'u1')
    boxes = []; fine_ = 0.0001; at = Affine(3 * fine_, 0, 78, 0, -3 * fine_, 13)
    for k, p in enumerate(pixels):
        r, c = k // wide + 1, k % wide + 1
        big[r, c] = p.landform
        for y in range(3): years[y, r, c] = p.years[y]
        if p.inside: boxes.append(box(*(at * (c, r + 1)), *(at * (c + 1, r))))
    def write(name, a, t):
        path = str(pathlib.Path(where) / f'{name}.tif')
        with rasterio.open(path, 'w', driver='GTiff', width=a.shape[1], height=a.shape[0], count=1, dtype='uint8',
                           nodata=0, crs='EPSG:4326', transform=t) as f: f.write(a, 1)
        return path
    small = lambda a: np.repeat(np.repeat(a, 3, 0), 3, 1)
    return write('form', big, at), [write(f'y{y}', small(years[y]), at * Affine.scale(1 / 3)) for y in range(3)], unary_union(boxes) if boxes else None


sorts, wrong, first_gone, other, gap = Counter(), Counter(), 0, 0, 0.0; above = 0; zones_seen = set()
logging.disable(logging.CRITICAL)
SORTS = [s for s in second.SORTS if not s.startswith('equal')]
rng = random.Random(seed)
with tempfile.TemporaryDirectory(dir=work) as where:
    for k in range(number):
        sort, pixels = second.case(rng, second.DRAFT, SORTS[k % len(SORTS)])
        # 255 as a landform is for pixels beyond a raster, so it is 0 here, as in the published raster.
        pixels = [p._replace(area=1, landform=p.landform if p.landform <= 11 else 0) for p in pixels[:300]]
        f, m, shape_ = rasters(where, pixels)
        if shape_ is None: continue
        ha = 400.0 if sort == 'at the limit' and k % 2 else 401.0
        z = gpd.GeoDataFrame({'uid': ['x'], 'area_in_ha': [ha]}, geometry=[shape_], crs=4326)
        zone = rng.choice(list(table)); them = theirs(z, f, m, table[zone])['x']
        # The size and the limit are the same at 400 ha, and at 401 the size is one pixel more.
        inside = sum(p.inside for p in pixels); zones_seen.add(zone)
        ch = count._replace(limit=inside - (ha > 400), zone=exact(work, zone[3:])['zone']); mine = second.watershed(pixels, ch)
        above += any(p.inside and p.landform in (5, 6) and min(p.years) > 13 for p in pixels)
        w, d = compare(mine, them); sorts[sort] += 1
        if not w and d < 1e-9: gap = max(gap, d); continue
        # The project's mask also takes away pixels whose first year has no data.
        kept = [p._replace(inside=p.inside and p.years[0] != 0) for p in pixels]
        again = second.watershed(kept, ch); again['terrain'], again['terrain_shares'] = mine['terrain'], mine['terrain_shares']
        for s in SIDE:      # the terrain label is from all pixels
            sides = Counter()
            for p in kept: sides[second.code(s, p.inside, p.landform, p.years, ch)] += 1
            again[s], again[s + '_shares'] = second.side_of(s, sides, mine['area'], mine['terrain'], ch)
        w2, d2 = compare(again, them)
        if not w2 and d2 < 1e-9:
            first_gone += 1; wrong.update(w)
        else: other += 1; print('  UNEXPLAINED', sort, w, d, w2, d2, mine, them)
print(f'\nRandom small watersheds, seed {seed}: {sum(sorts.values())} {dict(sorts)}')
print(f'  {sum(sorts.values()) - first_gone - other} the same (gap of a share at most {gap:.1e} points)')
print(f'  {first_gone} differ because the project leaves out a pixel when the first of the three years has no data; labels that differ {dict(wrong)}')
print(f'  {other} differ for another reason')
print(f'  zones used: {len(zones_seen)}; {above} have plains or slopes with only values above 13, which the project keeps in the divisor')
bad += other + (not above) + (len(sorts) < 7)

# One pixel without data in one of the three years, and the same in another order.
print('\nThe same land, with a year without data in another place: shares of the plains, project and second.py')
with tempfile.TemporaryDirectory(dir=work) as where:
    for y in range(3):
        pixels = [second.Pixel(5, (8, 8, 8), 1, True)] * 5 + [second.Pixel(5, tuple(0 if i == y else 6 for i in range(3)), 1, True)] * 5
        f, m, g = rasters(where, pixels)
        t = theirs(gpd.GeoDataFrame({'uid': ['x'], 'area_in_ha': [500.0]}, geometry=[g], crs=4326), f, m)['x']
        o = second.watershed(pixels, count); shares = [round(v, 2) for v in t['plains_shares']]
        bad += shares != ([0, 0, 0, 100, 0, 0, 0] if y == 0 else [0, 0, 0, 50, 0, 50, 0])
        print(f'  year {y + 1} without data: project label {t["plains"]} {[round(v, 2) for v in t["plains_shares"]]}; '
              f'second.py label {o["plains"]} {[round(float(v) / 100, 2) for v in o["plains_shares"]]}')

# Equal distances: whole shares that are equally far from two rounded centres, given to the project's comparison.
print('\nEqual distances to two centres of the terrain, with the rounded centres in floating point')
c = helper['TERRAIN_CLUSTER_CENTROIDS']; helper['TERRAIN_CLUSTER_CENTROIDS'] = np.array(second.TERRAIN) / 10_000
n = same = 0; empty = []
while n < 200:
    sort, pixels = second.case(rng, second.DRAFT, 'equal terrain')
    if sort != 'equal terrain': continue
    a = second.watershed(pixels); s = [v / 10_000 for v in a['terrain_shares']]
    n += 1; same += helper['_compute_cluster_id'](*s) == a['terrain']
helper['TERRAIN_CLUSTER_CENTROIDS'] = c
for y in (14, 0):
    pixels = [second.Pixel(5, (8, 8, 8), 1, True)] * 5 + [second.Pixel(5, (y, y, y), 1, True)] * 5
    with tempfile.TemporaryDirectory(dir=work) as where:
        f, m, g = rasters(where, pixels)
        t = theirs(gpd.GeoDataFrame({'uid': ['x'], 'area_in_ha': [500.0]}, geometry=[g], crs=4326), f, m)['x']['plains_shares'][3]
    empty.append((y, t, *(float(second.watershed(pixels, count._replace(empty=e))['plains_shares'][3]) / 100 for e in ('count', 'leave'))))
print(f'  the project takes the first centre in {same} of {n}; in the others rounding of floating point decides')
print('\nFive pixels of kharif crop and five of plains with one value in all years: share of kharif crop')
for y, t, a, b in empty: print(f'  value {y:2}: project {t:.0f}%; second.py {a:.0f}% with "count", {b:.0f}% with "leave"')
bad += [e[1:] for e in empty] != [(50, 50, 100), (100, 50, 100)]
print('no fault beside the first year' if not bad else f'{bad} FAULTS'); sys.exit(bool(bad))
