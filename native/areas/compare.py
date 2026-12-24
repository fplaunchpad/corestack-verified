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
bad = []
def table(path):
    t = pd.read_csv(path)
    if t.isna().any().any(): bad.append(f'{path}: empty cells')
    if t.duplicated(['uid', 'year']).any(): bad.append(f'{path}: repeated rows')
    return t.set_index(['uid', 'year'])
ours, exact = table(sphere), table(ellipsoid)
years = sorted(int(p.stem) for p in tifs.glob('20*.tif'))
want = {(u, y) for u in zones.uid for y in years}
for t in (ours, exact):
    if set(t.index) != want: bad.append('watersheds or years are missing')
    if (t[labels + ['missing']].sum(axis=1) != t.total).any(): bad.append('parts do not add up')
worst = off = cells = zero = 0; seconds = 0.0
for year in years:
    tif = tifs / f'{year}.tif'
    t = time.time()
    with contextlib.redirect_stdout(io.StringIO()):
        theirs = env['compute_categorical_raster_areas_for_watersheds'](zones, tif, classes)
    seconds += time.time() - t
    theirs = theirs.set_index('uid')[labels] * 1e8          # hectares to square centimetres
    mine = ours.xs(year, level='year').loc[theirs.index, labels]
    d = (mine - theirs).abs().to_numpy()
    cells += d.size; zero += (theirs == 0).to_numpy().sum()
    worst = max(worst, d.max()); off += (~(d <= 1e5)).sum()               # 10 square metres
    for u, k in zip(*np.where(~(d <= 1e5))):
        print(year, theirs.index[u], labels[k], 'ours', mine.iloc[u, k] / 1e8, 'theirs', theirs.iloc[u, k] / 1e8)
    # Missing pixels, counted without either program.
    with rasterio.open(tif) as r:
        for z in zones.itertuples():
            v = mask(r, [mapping(z.geometry)], crop=True, filled=False)[0][0]
            n = ((v.data == 0) & ~v.mask).sum()
            if (n == 0) != (ours.missing[z.uid, year] == 0): bad.append(f'missing data in {z.uid} {year}')
print(f'{cells} areas compared, {zero} of them 0; largest difference {worst/1e4:.4f} m2; {off} differ by more than 10 m2')
print(f'project function: {seconds:.1f} s')
both = ours[labels].to_numpy() / exact[labels].where(exact[labels] > 0).to_numpy()
print(f'sphere / ellipsoid, each area: {np.nanmin(both):.5f} to {np.nanmax(both):.5f}')
if ((ours[labels] == 0) != (exact[labels] == 0)).any().any(): bad.append('sphere and ellipsoid differ in what is 0')
print('watersheds with missing data:', int((ours.missing > 0).sum()))
print('\n'.join(bad) or 'no other fault')
sys.exit(bool(bad or off))
