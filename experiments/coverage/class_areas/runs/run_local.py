"""The rule against the project's local functions, on the land cover of Chintamani and on made-up maps."""
import contextlib, io, os, tempfile
import numpy as np
import load
load.ready()
import geopandas as gpd, rasterio
from rasterio.features import geometry_mask
from rasterio.transform import from_origin
from rasterio.windows import Window
from shapely.geometry import box, mapping
import rule, tables
from rule import M

H = load.module('computing.local_compute_helper')
C = load.module('computing.cropping_intensity.cropping_intensity_local')
S = load.module('computing.soil_health.soil_health_helper')
F = load.module('computing.forest_additionality.afforestation_area_estimation')
G = load.module('computing.forest_additionality.FC_Change')
quiet = lambda: contextlib.redirect_stdout(io.StringIO())
rng = np.random.default_rng(7)
YEARS = range(2017, 2026)
paths = [str(load.BUILD / f'india/{y}.tif') for y in YEARS]


def cm2(m2): return np.rint(np.asarray(m2) * 1e4).astype(np.int64)
def worst(name, pairs, unit):
    pairs = list(pairs); print(f'{name}: {len(pairs)} figures, largest difference {max(abs(a - b) for a, b in pairs):.3g} {unit}')


# --- real maps -----------------------------------------------------------------------------------
g = gpd.read_file(load.BUILD / 'india/watersheds.json')[['uid', 'area_in_ha', 'geometry']]
with rasterio.open(paths[0]) as s: shape, tr, crs = s.shape, s.transform, s.crs
maps = np.stack([rasterio.open(p).read(1) for p in paths]).astype(np.int32)
ids = np.zeros(shape, np.int32); twice = 0
for i, geom in enumerate(g.geometry, 1):
    m = geometry_mask([mapping(geom)], shape, tr, invert=True); twice += int((m & (ids > 0)).sum()); ids[m] = i
print('pixels in two watersheds:', twice, ' pixels inside:', int((ids > 0).sum()))
print('pixels without a class inside, by year:', [int(((m == 0) & (ids > 0)).sum()) for m in maps])
maps[maps == 0] = M
area = cm2(H.compute_pixel_area_grid(tr, *shape, crs))
W = len(g)
mine = rule.fast(W, area, ids, maps, tables.crops(9))
with quiet():
    res = C._compute_yearly_area_columns(g.copy(), paths, 2017)
    res = C._compute_total_croppable_area(res, paths, 2025)
    res = C._compute_cropping_intensity_columns(res, 2017, 2025)
cols = ['total_cropable_area_ever_hydroyear_2017_2025'] + [f'{n}_{y}' for y in YEARS for n in (
    'single_kharif_cropped_area', 'single_non_kharif_cropped_area', 'doubly_cropped_area', 'triply_cropped_area', 'single_cropped_area', 'cropping_intensity')]
CI = [c.startswith('cropping_int') for c in cols]
worst('117, 118 areas', ((mine[i][1][k][0] / 1e8, res[c][i]) for i in range(W) for k, c in enumerate(cols) if not CI[k]), 'ha')
worst('118 intensity', ((mine[i][1][k][3] / 1e6, res[c][i]) for i in range(W) for k, c in enumerate(cols) if CI[k]), '')

sets = [(k,) for k in range(1, 14)] + [(8, 9, 10, 11), (2, 3, 4), (6, 13)]
defs = [{'values': list(s), 'label': str(s)} for s in sets]
mine = rule.fast(W, area, ids, maps[8:9], tables.classes(sets))
with quiet():
    a = H.compute_categorical_raster_areas_for_watersheds(g, paths[8], defs)
    q = H.compute_categorical_raster_percentages_for_watersheds(g, paths[8], defs)
worst('337 area', ((mine[i][1][k][0] / 1e8, a[str(s)][i]) for i in range(W) for k, s in enumerate(sets)), 'ha')
worst('337 percent', ((mine[i][1][k][3] / 1e4, q[str(s)][i]) for i in range(W) for k, s in enumerate(sets)), 'percent')
mine = rule.fast(W, area, ids, maps, tables.union(9, 2, 3, 4))
with quiet(): u = H.compute_union_categorical_area_across_rasters_for_watersheds(g, paths, [2, 3, 4], 'x')
worst('338 water in any year', ((mine[i][1][0][0] / 1e8, u['x'][i]) for i in range(W)), 'ha')

# most frequent of the last three years, by the project's function
mode = H.compute_mode_lulc_array([np.where(m == M, 0, m) for m in maps[-3:]]).astype(np.int32)
ell = cm2(S._compute_row_area(tr, shape[0]))[:, None]
mine = rule.fast(W, ell, ids, np.where(mode == 0, M, mode)[None], tables.SOIL)
part = 12                                                    # the project's function loops over all rows for each polygon
v = S.lulc_area_stats_for_geometries(g.iloc[:part], mode, dict(transform=tr))
worst('241', ((mine[i][1][k][0] / 1e8, v[c][i]) for i in range(part) for k, c in enumerate(('crop_cover_area', 'tree_shrub_area'))), 'ha')

# --- the published layer. Its areas are those of the sphere, so the local code has made it --------
pub = {f['properties']['uid']: f['properties'] for f in load.published()['features']}
P = lambda i, c: pub[g.uid[i]][c]
mine = rule.fast(W, area, ids, maps, tables.crops(9)); true = rule.fast(W, ell, ids, maps, tables.crops(9))
masked = maps.copy(); masked[:, (maps == M).any(0)] = M      # the other reading: a pixel without a class in one year never counts
other = rule.fast(W, area, ids, masked, tables.union(9, 8, 9, 10, 11))
def spread(name, x): x = np.sort(np.array(list(x))); print(f'published, {name}: least {x[0]:.5f}, median {x[len(x) // 2]:.5f}, largest {x[-1]:.5f}')
spread('yearly areas, percent of the watershed', (100 * (mine[i][1][k][0] / 1e8 - P(i, c)) / P(i, 'area_in_ha') for i in range(W) for k, c in enumerate(cols) if k and not CI[k]))
spread('ever cropped, percent', (100 * (mine[i][1][0][0] / 1e8 / P(i, cols[0]) - 1) for i in range(W)))
spread('ever cropped with the areas of the ellipsoid, percent', (100 * (true[i][1][0][0] / 1e8 / P(i, cols[0]) - 1) for i in range(W)))
spread('ever cropped if a gap in one year drops the pixel, percent', (100 * (other[i][1][0][0] / 1e8 / P(i, cols[0]) - 1) for i in range(W)))
spread('intensity', (mine[i][1][k][3] / 1e6 - P(i, c) for i in range(W) for k, c in enumerate(cols) if CI[k]))
print('published areas that are exactly 0:', sum(P(i, c) == 0 for i in range(W) for k, c in enumerate(cols) if not CI[k]),
      ' missing:', sum(P(i, c) is None for i in range(W) for c in cols), ' least ever cropped:', round(min(P(i, cols[0]) for i in range(W)), 1), 'ha')
print('open area of ever cropped, ha:', sum(mine[i][1][0][1] for i in range(W)) / 1e8)

# --- made-up maps --------------------------------------------------------------------------------
tmp = tempfile.TemporaryDirectory()
def write(name, a, t, crs='EPSG:4326', nodata=None):
    p = os.path.join(tmp.name, name)
    with rasterio.open(p, 'w', driver='GTiff', height=a.shape[0], width=a.shape[1], count=1, dtype=a.dtype, crs=crs, transform=t, nodata=nodata) as f: f.write(a, 1)
    return p
t = from_origin(78, 20, 0.001, 0.001); h, w = 60, 80
polys = [box(78 + 0.001 * x, 20 - 0.001 * (y + 15), 78 + 0.001 * (x + 20), 20 - 0.001 * y) for y in range(0, 60, 15) for x in range(0, 80, 20)] + [box(60, 10, 61, 11)]
gd = gpd.GeoDataFrame({'uid': range(17)}, geometry=polys, crs='EPSG:4326')
idm = np.zeros((h, w), int)
for i, p in enumerate(polys[:16], 1): idm[geometry_mask([p], (h, w), t, invert=True)] = i
ar = cm2(H.compute_pixel_area_grid(t, h, w, rasterio.crs.CRS.from_epsg(4326)))
for name, tab, codes, nodata in (('214 density', tables.DENSITY, [0, 1, 2, -9999], -9999), ('214 height', tables.HEIGHT, [0, 1, 2, 3, -9999], -9999),
                                 ('214 change', tables.CHANGE, [-2, -1, 0, 1, 2, 3, 4, 5, -9999], -9999), ('31', tables.STREAMS, range(12), 0)):
    a = rng.choice(np.array(codes, np.int16), (h, w)); a[:15, :20] = nodata
    p = write(name.replace(' ', '') + '.tif', a, t, nodata=nodata)
    cls = [tests[0][1] for (_, (_, tests)), in (f[0] for f in tab[1])]
    defs = [{'values': [c for lo, hi in s for c in range(lo, hi + 1)], 'label': str(k)} for k, s in enumerate(cls)]
    f = H.compute_categorical_raster_percentages_for_watersheds if name == '31' else H.compute_categorical_raster_areas_for_watersheds
    with quiet(): out = f(gd, p, defs)
    k, scale, unit = (3, 1e4, 'percent') if name == '31' else (0, 1e8, 'ha')
    mine = rule.fast(17, ar, idm, np.where(a == nodata, M, a.astype(np.int32))[None], tab)
    worst(name, ((mine[i][1][j][k] / scale, out[str(j)][i]) for i in range(16) for j in range(len(defs))), unit)
    print('   no pixel at all: rule', {x[0] for x in mine[16][1]}, ' code', set(out.iloc[16][[str(j) for j in range(len(defs))]]))

base = load.BUILD / 'deforestation-data/run_2010'
for f in ('made_2010', 'made_2015', 'made_2020', 'made_jurisdiction_mask'): os.symlink(base / f'{f}.tif', os.path.join(tmp.name, f'{f}.tif'))
with quiet():
    G.generate_afforestation_mask('made', 2010, 2015, 2020, tmp.name)
    out = F.get_afforestation_area_estimation('made', 2010, 2015, 2020, tmp.name, tmp.name)
read = lambda n: rasterio.open(os.path.join(tmp.name, n)).read(1).astype(np.int32)
start, jur, gain = read('made_2010.tif'), read('made_jurisdiction_mask.tif'), read('afforestation_2010_2020.tif')
(_, (e, a)), = rule.fast(1, np.int64(625 * 10**4), np.ones(start.shape, np.int32), [start, jur, gain], tables.GAIN)
print('201 rule:', e[0] / 1e8, a[0] / 1e8, a[3] / 1e6, ' code:', out['total_eligible_area_ha'], out['observed_afforestation_area_ha'], out['observed_afforestation_fraction'])
