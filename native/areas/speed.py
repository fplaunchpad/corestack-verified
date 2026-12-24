"""Time the native program and the function that the CoRE Stack ships on the same maps.

usage: speed.py CORE_STACK_CHECKOUT RASTER_DIR LAYER_ZIP PROGRAM [RUNS]
The runs alternate. The program is timed from start to exit, with reading the polygons and writing the
table. The function is timed alone: imports and reading the polygons are not counted.
"""
import ast, contextlib, io, os, pathlib, resource, statistics, subprocess, sys, tempfile, time
import geopandas as gpd, numpy as np, pandas as pd, rasterio
from rasterio.mask import mask
from shapely.geometry import mapping
repo, tifs, layer, program = map(pathlib.Path, sys.argv[1:5])
runs = int(sys.argv[5]) if len(sys.argv) > 5 else 7
wanted = {'compute_pixel_area_grid', 'compute_categorical_raster_areas_for_watersheds'}
tree = ast.parse((repo / 'computing/local_compute_helper.py').read_text())
tree.body = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in wanted]
env = dict(np=np, pd=pd, rasterio=rasterio, mask=mask, mapping=mapping, ensure_file_exists=lambda *a: None)
exec(compile(tree, 'local_compute_helper.py', 'exec'), env)
zones = gpd.read_file(f'zip://{layer}')[['uid', 'geometry']]
classes = [dict(label=f'class_{k}', value=k) for k in range(1, 14)]
years = sorted(p.stem for p in tifs.glob('20*.tif'))
out = pathlib.Path(tempfile.mkdtemp()) / 'out.csv'
def native():
    before = resource.getrusage(resource.RUSAGE_CHILDREN); t = time.perf_counter()
    subprocess.run([program.resolve(), 'sphere', tifs, tifs / 'watersheds.json', layer, ','.join(years), out], check=True)
    t = time.perf_counter() - t; after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return t, after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
def project():
    t, c = time.perf_counter(), time.process_time()
    with contextlib.redirect_stdout(io.StringIO()):
        for y in years: env['compute_categorical_raster_areas_for_watersheds'](zones, tifs / f'{y}.tif', classes)
    return time.perf_counter() - t, time.process_time() - c
native(); project()
got = {'native': [], 'project': []}
for _ in range(runs):
    got['native'].append(native()); got['project'].append(project())
print(f'{len(zones)} watersheds, {len(years)} years, {runs} runs, load {os.getloadavg()[0]:.1f}')
for k, v in got.items():
    for i, what in enumerate(('elapsed', 'processor')):
        x = [r[i] for r in v]; print(f'{k:8} {what:9} median {statistics.median(x):.2f} s, from {min(x):.2f} to {max(x):.2f}')
