from real import *
import collections, json, numpy as np
A = ['KARNATAKA', 'CHIK BALLAPUR', 'CHINTAMANI']
N = gpd.read_file(P/'C/nrega_assets.chik_ballapur_chintamani.json')
pts = [None if not (x == x and y == y) else (u(x), u(y)) for x, y in zip(N.lon, N.lat)]
c = collections.Counter(pts); print('works', len(pts), 'without', c[None], 'different positions', len(c)); print('most common', [(k[0]/1e15, k[1]/1e15, n) if k else n for k, n in c.most_common(6)])
print('works at a position shared by 10 or more', sum(n for n in c.values() if n >= 10), 'by 50', sum(n for n in c.values() if n >= 50))
pts = [p if p and abs(p[1]) <= 60 * DEG and abs(p[0]) <= 180*DEG else None for p in pts]
work = [(None, [], p) for p in pts]
a, t = go(((5,), dict(one=[(None, [], o) for _, _, o in mws], two=work))); print('in the watersheds', a[1], t); b, t = go(((5,), dict(one=[(None, [], o) for _, _, o in vil], two=work))); print('in the villages', b[1], t)
f = [(i + 1, ['w'], p) for i, p in enumerate(pts)]
d, t = go(((6,), dict(one=mws, two=f))); print('watersheds as villages: held, in two, repeats, without', d[1], t)
d, t = go(((6,), dict(one=vil, two=f))); k = collections.Counter(int(r[1]) for r in d[2:]); print('by vill_ID', d[1], 'in 0:', k[0], 'largest', k.most_common(4))
z = collections.Counter(n for n in N.Total_pers); print(z.most_common(3))
# corners of the watersheds as positions: how many hold each
cs = sorted({c for _, _, o in mws for part in o for r in part for c in r}); d, t = go(((6,), dict(one=mws, two=[(i + 1, ['w'], p) for i, p in enumerate(cs)]))); h = collections.Counter(collections.Counter(r[0] for r in d[2:]).values()); print('corners', len(cs), 'held by n', h, 'by none', len(cs) - sum(h.values()))
print('gaps and overlaps of the watersheds: union/sum', M.union_all().area / M.area.sum(), 'holes in the union', sum(len(p.interiors) for p in (M.union_all().geoms if hasattr(M.union_all(), 'geoms') else [M.union_all()])))
