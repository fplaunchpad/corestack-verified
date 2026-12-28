"""rule_2.md beside CoRE Stack's functions, on made-up input. usage: compare_2.py SCRATCH"""
import ast, contextlib, io, json, os, random, sys, numpy as np, shapely
from affine import Affine
from shapely import geometry
from pull import pull, R
from rule_2 import *
rnd = random.Random(7); tmp = sys.argv[1]
def silent(f, *a):
    with contextlib.redirect_stdout(io.StringIO()): return f(*a)

gg = pull('computing/crop_grid/crop_grid.py', {'gen_grids'}, json=json, geometry=geometry)['gen_grids']; k = bad = tot = 0
while k < 40:
    rings = []
    for _ in range(rnd.choice((1, 2))):
        c = shapely.MultiPoint([(78 + rnd.uniform(0, .02), 13 + rnd.uniform(0, .02)) for _ in range(6)]).convex_hull if rnd.random() < .5 else shapely.Polygon([(78 + rnd.uniform(0, .02), 13 + rnd.uniform(0, .02)) for _ in range(5)])
        if c.is_valid and c.geom_type == 'Polygon': rings.append([list(p) for p in c.exterior.coords][:-1])
    if not rings: continue
    k += 1; silent(gg, os.path.join(tmp, 'g'), [r + r[:1] for r in rings]); o = [[[(int(F(x) * DEG), int(F(y) * DEG)) for x, y in r]] for r in rings]
    for i, (mine, _) in enumerate(cells(o, 4 * 10 ** 12, 300, 'parts', 'fill')):
        x0, y0 = min(p[0] for p in rings[i]), min(p[1] for p in rings[i]); f = json.load(open(os.path.join(tmp, f'g_grids_without_LULC_{i + 1}.geojson')))['features']
        code = {(round((q['geometry']['coordinates'][0][0][0] - x0) / .004), round((q['geometry']['coordinates'][0][0][1] - y0) / .004)) for q in f}
        m = {c[:2] for c in mine}; bad += len(code ^ m); tot += len(m)
print(f'119: {k} outlines, {tot} cells, {bad} differ')

h = pull('computing/local_compute_helper.py', {'compute_mode_lulc_array', 'compute_pixel_area_grid'}, np=np, LULC_CLASSES=np.arange(1, 14, dtype=np.int16))
bad = tot = 0
for Y in (1, 2, 3, 5, 8):
    a = np.array([[[rnd.choice((0, 6, 7, 8, 10, 12, 13)) for _ in range(80)] for _ in range(10)] for _ in range(Y)], dtype='float32'); m = h['compute_mode_lulc_array'](list(a))
    for i in np.ndindex(10, 80): bad += m[i] != (usual([int(v) or M for v in a[(slice(None), *i)]], 'skip', 'low')[0] or 0); tot += 1
print(f'343: {tot} pixels, {bad} differ')

t = next(n for n in ast.walk(ast.parse((R / 'computing/tree_health/ltp_stp/generate_ltp_stp_local.py').read_text())) if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == 'modal' and isinstance(n.value, ast.Call) and 'where' in ast.dump(n.value))
bad = 0; al = [255, *range(1, 14)]; e = {'np': np}; q = np.array([[x, y, z] for x in al for y in al for z in al]); e.update(a=q[:, 0], b=q[:, 1], c=q[:, 2]); exec(compile(ast.Module([t], []), 'modal', 'exec'), e)
for r, v in zip(q, e['modal']): bad += int(v) != (usual([M if c == 255 else int(c) for c in r], 'vote', 'middle')[0] or 255)
print(f'215: {len(q)} pixels, all that there are, {bad} differ')

class Dst:
    def __enter__(s): return s
    def __exit__(s, *a): pass
    def write(s, a, b): Dst.got = a
class Rio: open = staticmethod(lambda *a, **k: Dst())
so = pull('computing/soil_health/soil_health.py', {'_apply_lulc_mask_and_write'}, np=np, rasterio=Rio)['_apply_lulc_mask_and_write']; v = np.array([rnd.choice((-9999, 0, 280, 310)) for _ in range(3000)]).reshape(60, 50); l = np.array([rnd.randint(0, 13) for _ in range(3000)]).reshape(60, 50)
so(v, {'nodata': -9999, 'dtype': 'int32'}, '', l, (8, 9, 10, 11)); m = on_land([None if x == -9999 else int(x) for x in v.flat], [int(x) or None for x in l.flat], (8, 9, 10, 11))[0]
print('239, the mask: 3000 pixels,', sum(int(a) != (-9999 if b is None else b) for a, b in zip(Dst.got.flat, m)), 'differ')

g = pull('computing/plantation/utils/process_profile.py', {'generate_labels_and_ranges'})['generate_labels_and_ranges']; bad = 0
for _ in range(4000):
    p = []
    for _ in range(rnd.randint(1, 4)):
        a, b = sorted(rnd.sample(range(0, 40), 2)); p.append(rnd.choice((f'{a / 2}-{b / 2}', f'{a}-{b}', f'<{a}', f'>{b}')))
    c, l = g(', '.join(p)); iv = c.split(','); code = ([round(float(s.split('-')[1]) * 10 ** 6) for s in iv[:-1]], list(map(int, l.split(',')))); bad += code != ranges(', '.join(p))
print('235: 4000 texts,', bad, 'differ')

class Cp:                                   # numpy in the place of cupy; the kernels are named and not used here
    def __getattr__(s, k): return (lambda *a, **q: None) if k == 'RawKernel' else getattr(np, k)
cn = pull('computing/hydrology_gpu/algorithms/runoff.py', {'LegacyCodes'}, cp=Cp())['LegacyCodes'].compute_cn1(np.arange(0, 10001) / 100.); print('11: 10,001 numbers, largest difference', round(max(abs(float(a) - dry(i) / 100) for i, a in enumerate(cn)), 5))
print('336: 30 m pixel', h['compute_pixel_area_grid'](Affine(30, 0, 0, 0, -30, 0), 1, 1, type('C', (), {'is_geographic': False})())[0, 0], 'm2, rule', flat(30 * 10 ** 9, 0, 0, -30 * 10 ** 9) / 1e4)
import math
print('12: gradient by degrees and 3.141592, against the tangent, relative, at 5, 20 and 60 degrees:', ['%.1e' % (1 - math.tan(d * 3.141592 / 180) / math.tan(math.radians(d))) for d in (5, 20, 60)])
