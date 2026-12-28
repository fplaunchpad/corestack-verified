"""Compares rule.py with the local code of CoRE Stack: the areas per watershed, and rain minus evapotranspiration.

Run with the Python that has rasterio, geopandas and shapely. A few seconds. Maps are written to a temporary folder.
"""
import os
import sys
import tempfile
from pathlib import Path

import geopandas as gpd
import numpy as np
import rasterio
from rasterio.features import geometry_mask
from rasterio.transform import from_origin
from shapely.geometry import Polygon

sys.path.append(str(Path(__file__).resolve().parents[2] / 'class_areas/runs'))
import load
from rule import M, areas, balance

load.ready()
load.package('computing.hazards'); load.package('computing.hazards.generate_spei')
code = load.module('computing.hazards.hazard_class_area_local')
from computing.local_compute_helper import compute_pixel_area_grid
ppet = load.module('computing.hazards.generate_spei.generate_ppet_multiband')
rng = np.random.default_rng(2)

with tempfile.TemporaryDirectory() as d:
    worst = cases = total = 0
    H, W, years, side = 60, 70, 5, 0.00026949
    for run in range(40):
        q = rng.integers(0, 5, (years, H, W)); s = np.where(q == 1, rng.integers(1, 6, q.shape), 0)
        T = from_origin(78, rng.uniform(9, 33), side, side); nodata = [None, -9999.0, 0.0][run % 3]
        path = f'{d}/{run}.tif'
        with rasterio.open(path, 'w', driver='GTiff', height=H, width=W, count=2 * years, dtype='float32', crs='EPSG:4326', transform=T, nodata=nodata) as f:
            for y in range(years):
                for j, (name, v) in enumerate((('resistance', q[y]), ('resilience', s[y]))):
                    v = v.astype('float32')
                    if nodata: v = np.where(q[y] == 0, nodata, v)
                    elif nodata is None: v = np.where(q[y] == 0, np.nan, v)
                    f.write(v, 2 * y + j + 1)
                    if run % 2: f.set_band_description(2 * y + j + 1, f'{name}_class_{2004 + y}')
        cut = np.sort(rng.uniform(5, 65, 2)); at = lambda c, r: (T.c + c * side, T.f - r * side)
        shapes = [Polygon([at(-3, 2), at(cut[0], 5), at(cut[1], 40), at(3, 58)]), Polygon([at(cut[1], 40), at(cut[0], 5), at(75, 3), at(66, 55)]),
                  Polygon([at(200, 200), at(210, 200), at(205, 210)])]
        table = code.compute_yearly_class_areas_for_micro_watersheds(gpd.GeoDataFrame({'uid': [1, 2, 3]}, geometry=shapes, crs=4326), [path], fallback_start_year=2004)
        size = np.round(compute_pixel_area_grid(T, H, W, rasterio.crs.CRS.from_epsg(4326)) * 10_000).astype(int)
        where = np.zeros((H, W), int)
        for k, g in enumerate(shapes): where[~geometry_mask([g], (H, W), T)] = k + 1
        pixels = [[(4 if q[y, i, j] else 2, 0, 0, int(q[y, i, j]), int(s[y, i, j])) for y in range(years)] for i in range(H) for j in range(W)]
        ours = areas(3, where.ravel().tolist(), size.ravel().tolist(), pixels)
        for w in range(3):
            for y in range(years):
                for pre, v in (('rt_c', ours[w][y]['q']), ('re_c', ours[w][y]['s'])):
                    for k, x in enumerate(v, 1):
                        x = 0 if x == M else x; total += x
                        worst = max(worst, abs(10_000 * table[f'{pre}{k}_{2004 + y}'][w] - x)); cases += 1
    print(f'areas of classes: {cases:,} figures, {total / 10_000:,.0f} ha in all, largest difference {worst:.2f} square metres')

    os.chdir(d); folder = Path('data/base_layers/spei/inputs/1/monthly')
    rain, pet = rng.integers(0, 900_000, (30, 20, 25)), rng.integers(0, 300_000, (30, 20, 25))
    gone = rng.random((2, 30, 20, 25)) < 0.1
    months = [(2004 + k // 12, k % 12 + 1) for k in range(30)]
    for name, prefix, v, g in (('chirps', 'CHIRPS', rain, gone[0]), ('modis_pet', 'MODIS_PET', pet, gone[1])):
        (folder / name).mkdir(parents=True)
        for k, (y, m) in enumerate(months):
            with rasterio.open(folder / name / f'{prefix}_{y}{m:02d}.tif', 'w', driver='GTiff', height=20, width=25, count=1, dtype='float32', crs='EPSG:4326',
                               transform=from_origin(78, 13, .05, .05), nodata=-9999) as f: f.write(np.where(g[k], [-9999, np.nan][k % 2], v[k] / 1000).astype('float32'), 1)
    sys.stdout = open(os.devnull, 'w'); out = ppet.ppet_multiband(1, 2004, 2005); sys.stdout = sys.__stdout__
    with rasterio.open(out) as f: have, names = f.read(), f.descriptions
    want = np.array(balance(np.where(gone[0], M, rain).ravel().tolist(), np.where(gone[1], M, pet).ravel().tolist())).reshape(rain.shape)
    lost = want == M
    print(f'rain minus evapotranspiration: {want.size:,} months, missing in the same places: {(lost == (have == -9999)).all()}, '
          f'largest difference {np.abs(1000 * have - want)[~lost].max():.2f} micrometres, names in order: {names == tuple(f"y{y}_m{m:02d}" for y, m in months)}')
