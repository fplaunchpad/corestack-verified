from real import *
import collections
c = collections.defaultdict(list)
for i, g in enumerate(V.geometry): c[g.normalize().wkb].append(i)
d = [v for v in c.values() if len(v) > 1]; print('outlines that stand more than once', [(len(v), sorted(set(zip(V.vill_name[v], V.vill_ID[v])))[:4]) for v in d]); 
p = V.sindex.query(V.geometry, predicate='contains'); print('one in another, other outline', [(V.vill_name[i], int(V.vill_ID[i]), V.vill_name[j], int(V.vill_ID[j])) for i, j in zip(*p) if i != j and not V.geometry[i].equals(V.geometry[j])][:10])
print('rows', len(V), 'different outlines', len(c), 'population of all rows', V.TOT_P.sum(), 'of different outlines', V.iloc[[v[0] for v in c.values()]].TOT_P.sum())
N = gpd.read_file(P/'C/nrega_assets.chik_ballapur_chintamani.json'); pt = gpd.GeoSeries(gpd.points_from_xy(N.lon, N.lat)); print(N.columns.tolist()); b = V.total_bounds; box = (N.lon.between(b[0], b[2])) & (N.lat.between(b[1], b[3])); print('works in the rectangle of the villages', box.sum(), 'of', len(N))
u_ = V.union_all(); w_ = M.union_all(); print('watersheds inside the villages, km2', w_.intersection(u_).area * 111.2**2 * .973, 'villages', u_.area * 111.2**2 * .973, 'watersheds', w_.area * 111.2**2 * .973)
q = pt[~pt.intersects(w_)].distance(w_) * 111; print('km from the watersheds of the works outside: median', q.median(), 'within 1 km', (q < 1).sum(), 'beyond 5 km', (q > 5).sum())
