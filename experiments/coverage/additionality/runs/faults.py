"""The runs behind ../faults.md. See project.py for the Python; the argument is a folder for scratch files. About a minute."""
import contextlib, io, os, sys, tempfile, warnings
import numpy as np, rasterio
import project as p, rule_1 as one, rule_2 as two
from rasterio.features import rasterize
from project import ROOT, load, manager, save
warnings.simplefilter('ignore')
T = tempfile.mkdtemp(dir=sys.argv[1]); os.chdir(T)
quiet = lambda: contextlib.redirect_stdout(io.StringIO())
D = ROOT / 'native/build/pipelines/D'
v = p.VulnerabilityMap()


def risk(a, n=30, mask=None):
    a = np.array([a]); save('v.tif', a); save('m.tif', np.ones_like(a, 'uint8') if mask is None else np.array([mask], 'uint8')); save('f.tif', np.ones_like(a, 'uint8'))
    return v.geometric_classification_alternative('v.tif', n, 'm.tif', 'f.tif')[0].tolist()


print('1 the highest risk')
print('   risk 0, 0.5, 0.9, 0.999, 1.0 ->', risk([0, .5, .9, .999, 1.0]))
print('   highest risk outside the mask ->', risk([0, .5, .9, 1.0], mask=[1, 1, 1, 0]))
print('   no risk anywhere ->', risk([0., 0., 0.]))

print('2 slope')
r, c = np.mgrid[:5, :5]
for name, step, down, crs, rise in (('30 m, 3 m a pixel to the east', 30, 30, 'EPSG:32644', 3), ('0.00027 degrees, the same', .00026949458523585647, None, 'EPSG:4326', 3), ('0.00027 degrees, 1 m a pixel', .00026949458523585647, None, 'EPSG:4326', 1)):
    save('z.tif', (100. + rise * c), x0=78 if crs == 'EPSG:4326' else 5e5, y0=13.5 if crs == 'EPSG:4326' else 1.5e6, step=step, down=down, crs=crs)
    with quiet(): manager.compute_slope('z.tif', 's.tif')
    print('  ', name, '->', round(float(load('s.tif')[2, 2]), 4), 'degrees')
save('z.tif', 100. + 3 * c, step=30, down=20)
with quiet(): manager.compute_slope('z.tif', 's.tif')
print('   pixels 30 m wide and 20 m high, 3 m a pixel to the east ->', round(float(load('s.tif')[2, 2]), 4), 'right', one.degrees(one.tangent2((10_000 + 300 * c).tolist(), 2, 2, [30_000] * 5, [20_000] * 5)) / 1000)
z = np.full((5, 5), 100, 'int16'); z[2, 2] = -32768; save('z.tif', z, step=30, nodata=-32768)
with quiet(): manager.compute_slope('z.tif', 's.tif')
print('   flat land with a pixel of no data in the middle ->', np.round(load('s.tif')[2], 2).tolist())

print('3 cells')
def run(inside, g, loss=None):
    save('m.tif', inside); save('l.tif', inside * 0 if loss is None else loss); save('d.tif', (inside * 0.).astype('float64'))
    e = p.Evaluation(); e.set_working_directory(T); e.create_mask_polygon('m.tif')
    with quiet(): t = e.create_thiessen_polygon((25 * g) ** 2 / 10_000 + 1e-6, 'm.tif', 'd.tif', 'l.tif', 'r.png', 'r.tif')
    return len(t), [round(x / 625) for x in t.geometry.area]
yy, xx = np.mgrid[:40, :40]; small = ((yy - 20) ** 2 + (xx - 20) ** 2 < 90).astype('uint8')
print('   district of', int(small.sum()), 'pixels, cells of 20 by 20 = 400 ->', run(small, 20), ' the rule, whole 0:', two.cells(small.tolist(), 20, 0), ' whole 1:', two.cells(small.tolist(), 20, 1))
half = np.zeros((40, 40), 'uint8'); half[:, :9] = 1
print('   strip of 9 columns, cells of 20 by 20 ->', run(half, 20), ' the rule:', two.cells(half.tolist(), 20, 0))
strip = np.zeros((40, 40), 'uint8'); strip[:, 31:] = 1
try: print('   the same strip at the east side ->', run(strip, 20), ' the rule:', two.cells(strip.tolist(), 20, 0))
except Exception as e: print('   the same strip at the east side ->', type(e).__name__, e, ' the rule:', two.cells(strip.tolist(), 20, 0))

print('4 forest that grew back, Chik Ballapur, 25 m')
import json
F = [51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185]; geo = json.load(open(D / 'district.geojson'))['features'][0]['geometry']
m = {}
for y in (2005, 2010, 2015, 2020):
    with rasterio.open(D / f'glc_{y}.tif') as r: a, pr = r.read(1), r.profile
    ins = rasterize([(geo, 1)], out_shape=a.shape, transform=pr['transform'], dtype='uint8'); pr.update(nodata=None, dtype='uint8')
    for name, b in ((str(y), np.isin(a, F) & (ins == 1)), ('in', ins)):
        with rasterio.open('g.tif', 'w', **pr) as w: w.write(b.astype('uint8'), 1)
        with quiet(): manager.resample_raster('g.tif', 'h.tif')
        m[name] = load('h.tif')
ha = lambda b: round(float(b.sum()) * .0625, 1)
def nrt(f, l):
    save('f.tif', f)
    with quiet(): manager.euclidean_dist_calc('f.tif', 'd.tif')
    save('l.tif', l.astype('uint8')); save('m.tif', m['in']); return v.nrt_calculation('d.tif', 'l.tif', 'm.tif'), v.mrt_calculation('d.tif', 'l.tif', 'm.tif'), load('d.tif')
for a, b, c in ((2005, 2010, 2015), (2010, 2015, 2020)):
    x, y, z = (m[str(k)] == 1 for k in (a, b, c)); y2, z2 = x & y, x & y & z
    print('  ', a, b, c)
    for what, s, t in (('forest at the middle', y, y2), ('forest at the end', z, z2), ('lost start to end', x & ~z, x & ~z2), ('lost middle to end', y & ~z, y2 & ~z2)): print(f'      {what:22} code {ha(s):9} ha, method {ha(t):9} ha')
    n1, h1, d0 = nrt(x.astype('uint8'), x & ~z); n2, h2, _ = nrt(x.astype('uint8'), x & ~z2)
    print('      threshold 99.5% code', n1, 'method', n2, '; half', h1, h2)
    dist = d0[x & ~z].tolist(); print('      rule', one.threshold(dist, 995), one.threshold(dist, 500))
for g, h in ((400, 10_000), (1264, 100_000)):
    R, C = np.nonzero(m['in']); k, n = np.unique(((2 * R + 1 + g) // (2 * g)) * 1000 + (2 * C + 1 + g) // (2 * g), return_counts=True)
    print(f'   cells of {h} ha: side {two.side(h)}, found {len(n)}, kept by the code {int((1000 * n > 999 * n.max()).sum())}, whole {int((n == g * g).sum())}, largest {n.max() / g / g:.4f} of a cell')

print('5 rows at the south and east that the moved map lacks or has too many')
rng = np.random.default_rng(1); step = 30 / 111319.49079327358; lost = extra = 0; N = 300
for k in range(N):
    H, W = (int(q) for q in rng.integers(50, 400, 2)); x0, y0 = float(rng.uniform(68, 97)), float(rng.uniform(8, 37))
    with rasterio.open('s.tif', 'w', driver='GTiff', width=W, height=H, count=1, dtype='uint8', crs='EPSG:4326', transform=rasterio.Affine(step, 0, x0, 0, -step, y0)) as w: w.write(np.ones((H, W), 'uint8'), 1)
    with quiet(): manager.resample_raster('s.tif', 'o.tif')
    h, w = load('o.tif').shape; u = one.UNIT; rows, cols = one.grid('degrees', round(x0 * u), round(y0 * u), round(step * u), round(step * u), H, W)
    lost += sum(q >= 0 for q in rows[h:]) > 0 or sum(q >= 0 for q in cols[w:]) > 0; extra += h > len(rows) or w > len(cols)
print(f'   of {N} maps {lost} lack a row or column whose centre lies on the source, {extra} have one too many')

print('6 the area check without forest or without loss')
z = np.zeros((4, 4), 'uint8'); o = z + 1
for name, s, l in (('nothing eligible', z, z), ('nothing lost', o, z)):
    save('X_2.tif', s); save('X_jurisdiction_mask.tif', o); save('deforestation_map_2_3.tif', l); save('Acre_Adjucted_Density_Map_VP.tif', np.full((4, 4), .01, 'float32'))
    with contextlib.suppress(FileNotFoundError): os.remove('deforestation_area_estimates.csv')
    with quiet(): p.get_deforestation_area_estimation('X', 1, 2, 3, T, T)
    print('  ', name, '->', open('deforestation_area_estimates.csv').read().splitlines()[1])
