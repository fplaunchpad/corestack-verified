from real import *
import collections, statistics
W = V[V.vill_ID > 0]
for k, g in W.groupby('vill_ID'):
    if len(g) > 1 and k != 803231: print(k, list(g.vill_name), 'touch', g.geometry.iloc[0].distance(g.geometry.iloc[1]))
print('803231', sorted(set(V[V.vill_ID == 803231].vill_name))[:6]); z = V[V.vill_ID == 0]; print('ID 0:', len(z), list(z.vill_name)[:8], 'area share', z.area.sum() / V.area.sum(), 'population', z.TOT_P.sum(), V.TOT_P.sum())
# overlaps of village shapes
import itertools
s = V.sindex; pairs = [(i, j) for i, j in zip(*s.query(V.geometry, predicate='overlaps')) if i < j]; ar = [V.geometry[i].intersection(V.geometry[j]).area / min(V.geometry[i].area, V.geometry[j].area) for i, j in pairs]
print('overlapping pairs', len(pairs), 'largest', sorted(ar)[-3:]); print('union/sum', V.union_all().area / V.area.sum())
# section 7
K = 111195
dist = []; same = 0
for (n, _, o), g, name in zip(vil, V.geometry, V.vill_name):
    a, _ = go(((7,), dict(one=[(None, [], o)]))); x, y = (int(v) / 1e15 for v in a[1]); r = g.representative_point(); same += abs(r.x - x) < 1e-12 and abs(r.y - y) < 1e-12
    p = shapely.Point(x, y); c = g.centroid; dist.append((g.boundary.distance(p) * K, name, math.hypot((c.x - x) * .973, c.y - y) * K, math.sqrt(g.area * .973) * K, g.boundary.distance(shapely.maximum_inscribed_circle(g).coords and shapely.Point(shapely.maximum_inscribed_circle(g).coords[0])) * K))
print('same as shapely', same, 'of', len(vil)); dist.sort(); print('nearest to the border (m, name, m from centroid, size m, inscribed radius)', [tuple(round(v) if isinstance(v, float) else v for v in d) for d in dist[:8]]); print('median', statistics.median(d[0] for d in dist), 'below 50 m', sum(d[0] < 50 for d in dist), 'below 100', sum(d[0] < 100 for d in dist))
print('ratio to the inscribed radius below a quarter', sum(d[0] < d[4] / 4 for d in dist), 'largest from centroid', sorted(d[2] for d in dist)[-3:])
