"""Potential and CLART class of Chintamani by the built program, for rock classes 1, 2, 3 everywhere and no lineament (ASSUMED). Density of each watershed from place.py. T from SRTM heights with `heights`. Pixels: those of the height map."""
import os
import json, math, pathlib, subprocess, struct, numpy as np, rasterio
from rasterio.features import rasterize
from shapely.geometry import shape
O = pathlib.Path(__file__).resolve().parent; RUN = O/'base/native/build/recharge/recharge'; P = pathlib.Path(os.environ['REPO']+'/native/build/pipelines'); D = O/'place'
z = np.load(D/'dens.npz'); wt = np.round(z['wt'] * 1e6).astype('<i8'); area = z['area']; F = json.load(open(P/'B/drought.chik_ballapur_chintamani_drought.json'))['features']
with rasterio.open(P/'E/elevation.tif') as d: H = d.read(1); T = d.transform
id_ = rasterize([(shape(f['geometry']), k + 1) for k, f in enumerate(F)], H.shape, transform=T, fill=0, dtype='int16').ravel(); reg = id_ > 0; h, w = H.shape
def ground(lat):
    f = math.radians(lat); e2 = 0.00669437999014; a = 6378137.0; s = 1 - e2 * math.sin(f)**2; return a * math.cos(f) / math.sqrt(s) * math.pi / 180, a * (1 - e2) / s**1.5 * math.pi / 180
size = [ground(T.f + (r + .5) * T.e) for r in range(h)]; pix = np.array([a * b * T.a**2 / 1e4 for a, b in size]).repeat(w)
run = lambda how, b: ((D/'in').write_bytes(b), subprocess.run([RUN, how, D/'in', D/'out'], check=True, capture_output=True), (D/'out').read_bytes())[2]
t = np.frombuffer(run('heights', struct.pack('<6q', h, w, h, h, h, w) + np.array([round(a * T.a * 1000) for a, _ in size], '<i8').tobytes() + np.array([round(b * T.a * 1000) for _, b in size], '<i8').tobytes() + (H.astype('<i4') * 100).tobytes()), 'u1').reshape(-1, 32)
def potential(wt, rock):
    a = np.zeros(h * w, [('d', '<i8'), ('r', 'u1'), ('l', 'u1'), ('k', 'u1')]); a['d'] = np.where(reg, wt[id_ - 1], -10**18); a['r'] = reg; a['k'] = rock; return np.frombuffer(run('potential', struct.pack('<4q', 0, 0, 0, h * w) + a.tobytes()), 'u1')
def clart(p, top=None):
    a = np.zeros((h * w, 34), 'u1'); a[:, 0] = reg; a[:, 1] = p; a[:, 2:] = t; return np.frombuffer(run('clart', struct.pack('<4q', 1, 0 if top is None else 1, top or 0, h * w) + a.tobytes()), 'u1')
ha = lambda m: round(float(pix[m].sum()))
print('region', ha(reg), 'ha')
for rock in (1, 2, 3):
    p = potential(wt, rock); c = clart(p); print('rock', rock, 'potential', {k: ha(reg & (p == k)) for k in (1, 2, 3)}, 'CLART', {int(k): ha(reg & (c == k)) for k in np.unique(c[reg])})
p = potential(wt, 2); drop = np.argsort(wt)[-2:]; r0 = reg.copy(); q = potential(wt, 2)
reg = r0 & ~np.isin(id_, drop + 1); q = potential(wt, 2); print('rock 2, without the two densest watersheds (', round(area[drop].sum()), 'ha): potential of', ha(reg & (p != q)), 'of', ha(reg), 'ha changes', {(int(a), int(b)): ha(reg & (p == a) & (q == b)) for a in (1, 2, 3) for b in (1, 2, 3) if a != b and ha(reg & (p == a) & (q == b))}); reg = r0
rng = np.random.default_rng(1)
for e in (.005, .01, .02):
    v = []
    for k in range(20): q = potential(np.round(wt * (1 + rng.uniform(-e, e, len(wt)))).astype('<i8'), 2); v.append(ha(reg & (p != q)))
    print('densities off by at most', e, ': potential changes on', min(v), 'to', max(v), 'ha, mean', round(np.mean(v)))
