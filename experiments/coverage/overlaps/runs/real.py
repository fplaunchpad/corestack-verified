"""The 114 watersheds and 443 village shapes of Chintamani: exact areas against Shapely, EPSG:6933 and the ellipsoid."""
import json, pathlib, sys, time
import geopandas as gpd, numpy as np, shapely
from shapely.geometry import shape
from shared import *
R = pathlib.Path(__file__).resolve().parents[4]
W = json.load(open(R / 'native/build/india/watersheds.json'), parse_float=str)['features']
V = json.load(open(R / 'native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json'), parse_float=str)['features']
num = lambda g: shape({'type': g['type'], 'coordinates': json.loads(json.dumps(g['coordinates']).replace('"', ''))})
w = [num(f['geometry']) for f in W]; v = [num(f['geometry']) for f in V]
wm, vm = (gpd.GeoSeries(s, crs=4326).to_crs(6933).values for s in (w, v))
tree = shapely.STRtree(v); t0 = time.time()
rows = []; whole = []; multi = 0; second = [0, 0]
for i, f in enumerate(W):
    cand = sorted(tree.query(w[i], predicate='intersects')); shapes = [of_json(f['geometry'])] + [of_json(V[k]['geometry']) for k in cand]
    A = {s: atoms(shapes, s) for s in ('steps', 'degrees')}
    tot = {s: sum(a.values()) for s, a in A.items()}; true = true_area(shapes)
    stored = float(f['properties']['area_in_ha'])
    whole.append((float(tot['steps']) / 1e8, true / 1e8, wm[i].area / 1e4, stored))
    multi += float(sum(a for s, a in A['steps'].items() if len(s) > 2)) > 0
    for n, k in enumerate(cand, 1):
        e = {s: sum((a for q, a in A[s].items() if n in q), F(0)) for s in A}
        ov = w[i].intersection(v[k])
        rows.append((i, k, e['steps'], e['steps'] / tot['steps'], e['degrees'] / tot['degrees'], true_area(shapes, lambda q: n in q) / true,
                     ov.area / w[i].area, wm[i].intersection(vm[k]).area / wm[i].area, float(e['degrees']), ov.area))
        if i % 12 == 0:
            second[0] += 1; second[1] += by_edges(shapes[0], shapes[n]) == e['degrees']
print('seconds', round(time.time() - t0), 'pairs that touch', len(rows), 'shared area above 0', sum(r[2] > 0 for r in rows))
print('second exact method: equal on', second[1], 'of', second[0])
g = lambda c: max(abs(float(r[c]) - float(r[5])) for r in rows)
print('largest error of a share against the ellipsoid: steps %.1e, degrees %.1e, EPSG:6933 %.1e' % (g(3), g(4), g(7)))
print('Shapely in degrees against exact degrees, share: %.1e; area relative for pairs above 1e-6: %.1e' %
      (max(abs(r[6] - float(r[4])) for r in rows), max(abs(r[8] - r[9]) / r[8] for r in rows if r[4] > 1e-6)))
q = np.array(whole)
for n, c in (('steps', 0), ('EPSG:6933', 2), ('stored', 3)): print('area of a watershed,', n, 'against the ellipsoid: largest relative difference %.1e' % np.max(np.abs(q[:, c] / q[:, 1] - 1)))
print('exactly 0 but Shapely above 0:', sum(r[2] == 0 and r[9] > 0 for r in rows), ' exactly above 0 but Shapely 0:', sum(r[2] > 0 and r[9] == 0 for r in rows))
for lim in (1, 10, 100, 1000): print('shared areas above 0 and below', lim, 'm2:', sum(0 < r[2] < lim * 10**4 for r in rows))
print('below 0.001 of the watershed:', sum(0 < r[3] < F(1, 1000) for r in rows))
print('watersheds with places in two villages:', multi)
best = 0; ties = 0; little = 0; tie_ex = None
for i in range(len(W)):
    r = sorted((x for x in rows if x[0] == i and x[2] > 0), key=lambda x: (-x[2], x[1]))
    if len(r) > 1 and r[0][2] == r[1][2]: ties += 1; tie_ex = tie_ex or (W[i]['properties']['uid'], [(x[1], V[x[1]]['properties'].get('vill_ID'), float(x[3])) for x in r[:3]])
    if r and r[0][3] < F(1, 2): little += 1
    if r and max(r, key=lambda x: x[4])[2] != r[0][2]: best += 1
print('largest village: ties', ties, tie_ex, ' below half', little, ' other largest in degrees', best)
