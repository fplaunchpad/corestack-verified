"""The runs behind ../faults.md that need the local code. Those on Earth Engine code are in run_gee.py."""
import contextlib, io, os, tempfile
import numpy as np
import load
load.ready()
import geopandas as gpd, rasterio
from affine import Affine
from rasterio.features import geometry_mask
from rasterio.transform import from_origin
from shapely.geometry import box

H = load.module('computing.local_compute_helper'); S = load.module('computing.soil_health.soil_health_helper'); L = load.module('computing.soil_health.soil_health')
G = load.module('computing.forest_additionality.FC_Change'); F = load.module('computing.forest_additionality.afforestation_area_estimation')
quiet = lambda: contextlib.redirect_stdout(io.StringIO())
tmp = tempfile.TemporaryDirectory()
def write(name, a, t, crs='EPSG:4326', nodata=0):
    p = os.path.join(tmp.name, name)
    with rasterio.open(p, 'w', driver='GTiff', height=a.shape[0], width=a.shape[1], count=1, dtype='uint8', crs=crs, transform=t, nodata=nodata) as f: f.write(a.astype('uint8'), 1)
    return p


# 1. crops and trees of soil health: the grid of the land cover against coarser grids. 250 m is a guess for the grid of the soil maps
g = gpd.read_file(load.BUILD / 'india/watersheds.json')[['uid', 'geometry']]
paths = [str(load.BUILD / f'india/{y}.tif') for y in (2023, 2024, 2025)]
with rasterio.open(paths[0]) as s: t, h, w, crs = s.transform, s.height, s.width, s.crs
def soil(k, part):
    meta = dict(transform=t * Affine.scale(k), height=-(-h // k), width=-(-w // k), crs=crs)
    m = L._prepare_mode_lulc(meta, paths)
    row = S._compute_row_area(meta['transform'], meta['height']) / 1e4
    out = []
    for q in g.geometry:
        r = geometry_mask([q], m.shape, meta['transform'], invert=True)
        out.append([(row[:, None] * (r & np.isin(m, c))).sum() for c in ((8, 9, 10, 11), (6, 12, 13), (6, 13), (12,))])
    out = np.array(out)
    v = S.lulc_area_stats_for_geometries(g.iloc[:part], m, dict(transform=meta['transform']))
    assert np.allclose(v[['crop_cover_area', 'tree_shrub_area']], out[:part, :2])
    return out
fine = soil(1, 3)
for k in (3, 10, 25):
    c = soil(k, 10); d = c / fine - 1
    print(f'cells of {k * 10} m against 10 m: crops {100 * (c[:, 0].sum() / fine[:, 0].sum() - 1):+.1f}% in all, {100 * d[:, 0].min():+.0f} to {100 * d[:, 0].max():+.0f}% by watershed;'
          f' trees and shrubs {100 * (c[:, 1].sum() / fine[:, 1].sum() - 1):+.1f}%, {100 * d[:, 1].min():+.0f} to {100 * d[:, 1].max():+.0f}%')
print('tree_shrub_area on 10 m, ha: trees and plantation', round(fine[:, 2].sum()), ' shrubs', round(fine[:, 3].sum()), ' watersheds with more shrubs than trees', int((fine[:, 3] > fine[:, 2]).sum()))

# 2. a polygon that is half outside the raster: the percent is of the half inside
r = write('a.tif', np.full((10, 10), 3), from_origin(78, 20, .001, .001)); q = gpd.GeoDataFrame({'u': [1]}, geometry=[box(78.005, 19.99, 78.015, 20)], crs='EPSG:4326')
with quiet(): x = H.compute_categorical_raster_percentages_for_watersheds(q, r, [{'value': 3, 'label': '3'}])
print('half of the polygon outside the raster: percent of order 3', x['3'][0])

# 3. two rasters of the same size, the second moved by 0.4 cell: accepted, and joined by position
a = np.zeros((12, 12)); a[:, 6] = 8; q = gpd.GeoDataFrame({'u': [1]}, geometry=[box(78.003, 19.991, 78.009, 19.997)], crs='EPSG:4326')
p = [write('b.tif', a, from_origin(78, 20, .001, .001)), write('c.tif', a, from_origin(78.0004, 20, .001, .001))]
with quiet(): x = H.compute_union_categorical_area_across_rasters_for_watersheds(q, p, [8], 'x'); y = H.compute_union_categorical_area_across_rasters_for_watersheds(q, p[:1], [8], 'x')
print('union of two years, second grid moved by 0.4 cell: ha', round(x['x'][0], 4), ' first year alone', round(y['x'][0], 4))

# 4. a boundary in metres for soil health
m = np.full((10, 10), 8); q = gpd.GeoDataFrame({'u': [1]}, geometry=[box(78.002, 19.992, 78.008, 19.998)], crs='EPSG:4326')
for c in ('EPSG:4326', 'EPSG:32644'): print('soil health, boundary in', c, ': crops, ha', round(S.lulc_area_stats_for_geometries(q.to_crs(c), m, dict(transform=from_origin(78, 20, .001, .001)))['crop_cover_area'][0], 3))

# 5. forest without data in the last year: it is eligible and not gained. 255 is "no data"
d = from_origin(0, 1000, 25, 25)
for y, v in ((1, 0), (2, 0), (3, 255)): b = np.zeros((4, 4)); b[:, :2] = 1 if y == 3 else 0; b[:, 2:] = v; write(f'x_{y}.tif', b, d, 'EPSG:6933', None)
write('x_jurisdiction_mask.tif', np.ones((4, 4)), d, 'EPSG:6933', None)
with quiet(): G.generate_afforestation_mask('x', 1, 2, 3, tmp.name); x = F.get_afforestation_area_estimation('x', 1, 2, 3, tmp.name, tmp.name)
print('half of the land without data in the last year, the other half gained:', {k: v for k, v in x.items() if 'area' in k or 'frac' in k})

# 6. the stats sheet of soil health calls trees and shrubs tree cover. One function of the project, taken from its file
import ast, pandas as pd
from unittest.mock import MagicMock
path = load.CO / 'stats_generator/utils.py'; tree = ast.parse(path.read_text())
f = [n for n in tree.body if isinstance(n, ast.FunctionDef) and 'tree_shrub_area' in ast.unparse(n)]
space = dict(pd=pd, logger=MagicMock(), EXCEL_SHEET_BY_KEY=dict(soil_health='soil_health')); exec(compile(ast.Module(f, []), str(path), 'exec'), space)
kept = []
with quiet():
    v = S.lulc_area_stats_for_geometries(q, np.full((10, 10), 12), dict(transform=from_origin(78, 20, .001, .001)))
    old, pd.DataFrame.to_excel = pd.DataFrame.to_excel, lambda s, *a, **k: kept.append(s)
    space[f[0].name](dict(features=[dict(properties=dict(uid='1', area_in_ha=41.7, crop_cover_area=float(v['crop_cover_area'][0]), tree_shrub_area=float(v['tree_shrub_area'][0])))]), None)
    pd.DataFrame.to_excel = old
print('a watershed of shrubs only, row of the sheet:', kept[0].round(1).to_dict('records'))

# 7. the area of a pixel in soil health against the closed formula for the ellipsoid
import math
def q(d):
    a, f = 6378137.0, 1 / 298.257223563; e = math.sqrt(f * (2 - f)); s = math.sin(math.radians(d))
    return (a * (1 - f))**2 / 2 * (s / (1 - (e * s)**2) + math.atanh(e * s) / e)
row = S._compute_row_area(t, h); true = np.array([math.radians(t.a) * (q(t.f + r * t.e) - q(t.f + (r + 1) * t.e)) for r in range(h)])
print('pixel area of soil health against the closed formula, largest relative difference:', f'{np.abs(row / true - 1).max():.1g}')
