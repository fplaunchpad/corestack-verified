"""Compare the class areas of the native program with the function that the CoRE Stack ships.

usage: compare.py CORE_STACK_CHECKOUT RASTER_DIR LAYER_ZIP SPHERE.csv ELLIPSOID.csv
Needs rasterio, geopandas and pyproj. The project's code is read from the checkout and run as it is.
"""
import ast, contextlib, io, pathlib, sys, time
import geopandas as gpd, numpy as np, pandas as pd, rasterio
from rasterio.mask import mask
from shapely.geometry import mapping
repo, tifs, layer, sphere, ellipsoid = map(pathlib.Path, sys.argv[1:])
source = (repo / 'computing/local_compute_helper.py').read_text()
wanted = {'compute_pixel_area_grid', 'compute_categorical_raster_areas_for_watersheds'}
tree = ast.parse(source)
tree.body = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in wanted]
env = dict(np=np, pd=pd, rasterio=rasterio, mask=mask, mapping=mapping, ensure_file_exists=lambda *a: None)
exec(compile(tree, 'local_compute_helper.py', 'exec'), env)
zones = gpd.read_file(f'zip://{layer}')[['uid', 'geometry']]
labels = [f'class_{k}' for k in range(1, 14)]
classes = [dict(label=l, value=k) for k, l in enumerate(labels, 1)]
ours = pd.read_csv(sphere).set_index(['uid', 'year'])
exact = pd.read_csv(ellipsoid).set_index(['uid', 'year'])
worst = off = cells = 0; seconds = 0.0; empty = 0
for year in sorted(ours.index.levels[1]):
    t = time.time()
    with contextlib.redirect_stdout(io.StringIO()):
        theirs = env['compute_categorical_raster_areas_for_watersheds'](zones, tifs / f'{year}.tif', classes)
    seconds += time.time() - t
    theirs = theirs.set_index('uid')[labels] * 1e8          # hectares to square centimetres
    mine = ours.xs(year, level='year').loc[theirs.index, labels]
    d = (mine - theirs).abs().to_numpy()
    cells += d.size; worst = max(worst, d.max()); off += (d > 1e5).sum()      # more than 10 square metres
    for u, k in zip(*np.where(d > 1e5)):
        print(year, theirs.index[u], labels[k], 'ours', mine.iloc[u, k] / 1e8, 'theirs', theirs.iloc[u, k] / 1e8)
print(f'{cells} areas compared; largest difference {worst/1e4:.4f} m2; {off} differ by more than 10 m2')
print(f'project function: {seconds:.1f} s')
r = (ours[labels].sum(axis=1) / exact[labels].sum(axis=1))
print(f'sphere / ellipsoid: {r.min():.5f} to {r.max():.5f}')
print('missing data, share of the zone:', (ours.missing / ours.sum(axis=1)).describe()[['mean', 'max']].round(5).to_dict())
