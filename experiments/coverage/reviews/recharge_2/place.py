"""Real place: Chintamani. Streams: the raster of stream orders (so_thinned2, pipelines/E/distToDrainage.tif), joined pixel to pixel. Watersheds: the drought layer. Heights: SRTM.
ASSUMED: rock class 2 everywhere (a factor of 10 to 15%, as is usual for gneiss and granite), no lineament. Every figure of sections 2 to 6 comes from the built program."""
import os
import json, math, struct, subprocess, pathlib, collections, sys
import numpy as np, rasterio
from shapely.geometry import shape, box
from shapely.strtree import STRtree
O = pathlib.Path(__file__).resolve().parent; RUN = O/'base/native/build/recharge/recharge'; P = pathlib.Path(os.environ['REPO']+'/native/build/pipelines'); U = 10**15
with rasterio.open(P/'E/distToDrainage.tif') as d: S = d.read(1); T = d.transform
with rasterio.open(P/'E/elevation.tif') as d: H = d.read(1)
F = json.load(open(P/'B/drought.chik_ballapur_chintamani_drought.json'))['features']; print(len(F), {k: v for k, v in F[0]['properties'].items() if 'area' in k.lower() or k == 'uid'})
S = np.where(S == 255, 0, S); h, w = S.shape; print('stream pixels by order', dict(zip(*np.unique(S, return_counts=True))))
segs = []; xy = lambda r, c: (T.c + (c + .5) * T.a, T.f + (r + .5) * T.e)
for r, c in zip(*np.nonzero(S)):
    for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
        a, b = r + dr, c + dc
        if a < h and 0 <= b < w and S[a, b]:
            if dr and dc and (S[r, b] or S[a, c]): continue
            segs.append((int(min(S[r, c], S[a, b])), xy(r, c), xy(a, b)))
boxes = [box(min(p[0], q[0]), min(p[1], q[1]), max(p[0], q[0]), max(p[1], q[1])) for _, p, q in segs]; tree = STRtree(boxes); i = lambda v: round(v * U)
def ground(lat):
    f = math.radians(lat); e2 = 0.00669437999014; a = 6378137.0; s = 1 - e2 * math.sin(f)**2
    return round(a * math.cos(f) / math.sqrt(s) * math.pi / 180 * 1000), round(a * (1 - e2) / s**1.5 * math.pi / 180 * 1000)
def outline(g):
    parts = list(g.geoms) if g.geom_type == 'MultiPolygon' else [g]; l = [len(parts)]; n = 0
    for p in parts:
        rings = [p.exterior, *p.interiors]; l.append(len(rings)); n += 1
        for q in rings: c = list(q.coords)[:-1]; l.append(len(c)); n += 1 + len(c); l += [i(v) for x in c for v in x[:2]]
    return n, l
lines = []; G = []
for f in F:
    g = shape(f['geometry']); G.append(g); by = collections.defaultdict(list)
    for k in tree.query(g): o, p, q = segs[k]; by[o].append((p, q))
    kx, ky = ground(g.centroid.y); n, l = outline(g); st = [len(by)]; n += len(by)
    for o, L in sorted(by.items()): st += [o, len(L)]; n += 3 * len(L); st += [v for p, q in L for v in (2, i(p[0]), i(p[1]), i(q[0]), i(q[1]))]
    lines.append(' '.join(map(str, [2, kx, ky, round(f['properties']['area_in_ha'] * 1e8), 1, n, *l, *st])))
(O/'place').mkdir(exist_ok=True); (O/'place/streams.txt').write_text('\n'.join(lines) + '\n'); subprocess.run([RUN, O/'place/streams.txt', O/'place/density.txt'], check=True)
D = [list(map(int, l.split())) for l in (O/'place/density.txt').read_text().splitlines()]; assert all(d[0] == 0 and len(d) == 26 for d in D), [d for d in D if d[0]]
area = np.array([f['properties']['area_in_ha'] for f in F]); plain = np.array([d[13] for d in D]) / 1e6; wt = np.array([d[25] for d in D]) / 1e6
np.savez(O/'place/dens.npz', plain=plain, wt=wt, area=area); print('plain', np.percentile(plain, [0, 10, 50, 90, 100])); print('weighted', np.sort(wt).round(4))
lo, hi = wt.min(), wt.max(); sc = np.where((wt - lo) <= .334 * (hi - lo), 1, np.where((wt - lo) <= .667 * (hi - lo), 2, 3))
for k in (1, 2, 3): print('score', k, (sc == k).sum(), 'watersheds', round(area[sc == k].sum()), 'ha', 'plain from', plain[sc == k].min() if (sc == k).any() else '', 'to', plain[sc == k].max() if (sc == k).any() else '')
order = np.argsort(wt)
for j in [*order[:4], *order[-6:]]: print(F[j]['properties']['uid'], round(area[j], 1), 'ha weighted', wt[j].round(4), 'plain', plain[j].round(3), 'km by order', [round(v / 1e6, 1) for v in D[j][1:12]])
for drop in (1, 2, 3):
    k = order[:-drop]; a, b = wt[k].min(), wt[k].max(); s2 = np.where((wt[k] - a) <= .334 * (b - a), 1, np.where((wt[k] - a) <= .667 * (b - a), 2, 3)); print('without the', drop, 'highest:', (s2 != sc[k]).sum(), 'watersheds and', round(area[k][s2 != sc[k]].sum()), 'of', round(area[k].sum()), 'ha change score')
