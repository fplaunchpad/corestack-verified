"""Run the project's local change detection on Chintamani and compare it with second.py.

usage: project.py CORE_STACK_CHECKOUT RASTER_DIR LAYER_ZIP SECOND.csv WORK_DIR [PUBLISHED_DIR]
The project's functions are read from the checkout and run as they are. Only the imports are left
out: they need Django, Celery and Earth Engine, which the arithmetic does not use.
"""
import ast, contextlib, io, os, pathlib, sys, uuid
from concurrent.futures import ThreadPoolExecutor
import geopandas as gpd, numpy as np, pandas as pd, rasterio
from rasterio.mask import mask
from rasterio.warp import Resampling, reproject
from shapely.geometry import mapping
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import second

repo, tifs, layer, table, work = map(pathlib.Path, sys.argv[1:6])
published = pathlib.Path(sys.argv[6]) if len(sys.argv) > 6 else None
work.mkdir(parents=True, exist_ok=True)

def functions(path, wanted, env):
    """Run the plain assignments and the wanted functions of a file of the project."""
    tree = ast.parse((repo / 'computing' / path).read_text())
    tree.body = [n for n in tree.body if isinstance(n, ast.Assign) or
                 isinstance(n, ast.FunctionDef) and not n.decorator_list and (wanted is None or n.name in wanted)]
    exec(compile(tree, path, 'exec'), env)
    return env

common = dict(np=np, pd=pd, gpd=gpd, rasterio=rasterio, mask=mask, mapping=mapping, os=os, uuid=uuid,
              Resampling=Resampling, reproject=reproject, ThreadPoolExecutor=ThreadPoolExecutor,
              ensure_file_exists=lambda *a: None, PRECOMPUTED_TEHSIL_WATERSHED_DIR=None)
helper = dict(common)
tree = ast.parse((repo / 'computing/local_compute_helper.py').read_text())
names = {'validate_geometry', 'get_union_geometry', 'compute_pixel_area_grid', 'compute_categorical_raster_areas_for_watersheds'}
tree.body = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in names]
exec(compile(tree, 'local_compute_helper.py', 'exec'), helper)
raster = functions('change_detection/change_detection_local.py', None, {**common, **{k: helper[k] for k in names}})
vector = functions('change_detection/change_detection_vector_local.py', set(), dict(common))

zones = gpd.read_file(f'zip://{layer}')[['uid', 'geometry']]
paths = [str(tifs / f'{y}.tif') for y in range(2017, 2026)]
with contextlib.redirect_stdout(io.StringIO()):
    arrays, meta = raster['_load_masked_lulc_arrays'](zones, paths[:3] + paths[-3:])
    outputs = raster['_compute_change_outputs'](arrays)

maps, at = second.load(tifs, [2017, 2018, 2019, 2023, 2024, 2025])
stack = list(maps.values()); before, after = second.triples(stack[:3]), second.triples(stack[3:])
c0, r0 = (round(v) for v in ~at * (meta['transform'].c, meta['transform'].f))
window = (slice(r0, r0 + meta['height']), slice(c0, c0 + meta['width']))
places = list(second.zones(layer, at, before.shape))
inside, twice = np.zeros(before.shape, bool), 0
for _, where, own in places:
    twice += int((inside[where] & own).sum()); inside[where] |= own
print(f'grid of the project: {meta["height"]} rows, {meta["width"]} columns, from row {r0}, column {c0} of the maps')
print(f'pixels in a watershed: {inside.sum()}; in two watersheds: {twice}; without data in a year:',
      int((inside & np.any([m == 0 for m in stack], axis=0)).sum()))

ours = pd.read_csv(table).set_index(['theme', 'code', 'uid'])
bad = worst = off = cells = 0
print('theme            pixels that differ   largest difference of an area, m2   total: project ha, second ha')
for theme, array in outputs.items():
    path = work / f'{theme}.tif'
    with contextlib.redirect_stdout(io.StringIO()):
        raster['_write_change_raster'](array, path, meta)
        definitions = vector['CHANGE_VECTOR_CLASS_DEFINITIONS'][theme]
        theirs = helper['compute_categorical_raster_areas_for_watersheds'](zones, path, definitions)
    mine = second.codes(theme, before, after)
    mine = np.where(inside & (mine < 10), mine, 0)[window]
    pixels = int((mine != array).sum()); bad += pixels
    most = 0.0
    for d in definitions:
        values = d['value'] if isinstance(d['value'], list) else [d['value']]
        a = sum(ours.loc[(theme, v), 'sphere_cm2'].reindex(theirs.uid).to_numpy() for v in values) / 1e4
        gap = np.abs(a - theirs[d['label']].to_numpy() * 1e4)
        cells += gap.size; off += int((~(gap <= 10)).sum()); most = max(most, float(gap.max()))
        if isinstance(d['value'], list): both = theirs[d['label']].sum(), a.sum() / 1e4
    worst = max(worst, most)
    print(f'{theme:15} {pixels:12} {most:28.6f} {both[0]:26.4f} {both[1]:12.4f}')
    if published:
        with rasterio.open(published / f'{theme}.tif') as r: whole = r.read(1)
        d = int((whole[window] != array).sum()); rest = whole.copy(); rest[window] = 0
        print(f'{"":15} published raster: {d} pixels differ from the project, {int((rest > 0).sum())} beyond its grid')
        bad += d
# Every combination of six classes 0..13, so also those that Chintamani does not have.
every = np.arange(14 ** 3, dtype=np.uint16)
x, y = np.meshgrid(every, every, indexing='ij')
six = [(p // d % 14).astype(np.int16) for p in (x, y) for d in (196, 14, 1)]
with contextlib.redirect_stdout(io.StringIO()): all_ = raster['_compute_change_outputs'](six)
for theme, array in all_.items():
    mine = second.codes(theme, x, y)
    d = int((np.where(mine < 10, mine, 0) != array).sum()); bad += d
    print(f'{theme:15} all {array.size} combinations of six classes: {d} differ')
print(f'{cells} areas compared; largest difference {worst:.6f} m2; {off} differ by more than 10 m2')
sys.exit(bool(bad or off))
