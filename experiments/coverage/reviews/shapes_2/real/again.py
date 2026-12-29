"""The figures of the second review of the shapes proof, worked out a second time. Run from the root of the repository, with shapely."""
import json, collections, numpy as np, shapely
from shapely.geometry import shape
D = 'native/build/pipelines/'; L = lambda f: json.load(open(D + f))['features']
wb, mws, vil = L('A/swb.surface_waterbodies_chik_ballapur_chintamani.json'), L('B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'), L('C/panchayat_boundaries.chik_ballapur_chintamani.json')
S, M, V = ([shape(f['geometry']).buffer(0) for f in l] for l in (wb, mws, vil)); P = [f['properties'] for f in wb]
U = shapely.unary_union(V); W = shapely.unary_union(M); print('villages cover of the watersheds %.1f%%' % (100 * U.intersection(W).area / W.area))
tree = shapely.STRtree(V); met = [[int(j) for j in tree.query(s) if V[j].intersects(s)] for s in S]; none = [i for i, m in enumerate(met) if not m]
print(len(S), 'bodies, without a village here', len(none), 'of these with a published count above 0:', sum((P[i]['intersecting_villages_count'] or 0) > 0 for i in none))
ids, names = [f['properties']['vill_ID'] for f in vil], [f['properties']['vill_name'] for f in vil]; by = collections.defaultdict(set)
for i, n in zip(ids, names):
    if i: by[n].add(i)
print(len(vil), 'lines, number 0:', sum(not i for i in ids), 'names with several numbers:', sum(len(v) > 1 for n, v in by.items() if n))
part = [min(V[j].intersection(S[i]).area / S[i].area for j in m) if m else 1 for i, m in enumerate(met)]; print('bodies with less than 1% in some village', sum(p < .01 for p in part), 'near the limit', [round(p, 5) for p in part if .0095 < p < .0105])
a = np.array([float(p['area_ored']) * 1e4 for p in P]); o = np.array([p['max_stream_order'] for p in P])
for n, k in (('below 900 m2', a < 900), ('from 900 m2', a >= 900), ('900 to 1,800 m2', (a >= 900) & (a < 1800))): print(n, k.sum(), 'order 4 or more', (o[k] >= 4).sum(), '%.1f%%' % (100 * (o[k] >= 4).mean()))
d = 30 / 111319.49079327358; big = [i for i in np.nonzero(a >= 900)[0]]; out = []
rng = np.random.default_rng(7)
for x0, y0 in [(0, 0)] + [tuple(rng.random(2) * d) for _ in range(12)]:
    n = []
    for i in big:
        w, s, e, t = S[i].bounds; x = np.arange(np.floor((w - x0) / d), np.ceil((e - x0) / d) + 1) * d + x0; y = np.arange(np.floor((s - y0) / d), np.ceil((t - y0) / d) + 1) * d + y0; X, Y = np.meshgrid(x, y)
        if not shapely.contains_xy(S[i], X.ravel(), Y.ravel()).any(): n.append(i)
    out.append((len(n), round(max(a[n]))))
print('bodies from 900 m2 without a centre, and the largest, by place of the grid', out)
