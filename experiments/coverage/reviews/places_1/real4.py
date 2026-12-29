from real import *
import collections, random
S = gpd.read_file(P/'A/swb.surface_waterbodies_chik_ballapur_chintamani.json')
sw = [out(g) for g in S.geometry]
f = [(None, [], o) for o in sw]
a, t = go(((4, 0), dict(one=mws, two=f))); r = a[1:]; print('water bodies', len(r), 'states', collections.Counter(x[0] for x in r), t, 's')
got = [x for x in r if x[0] == '1']; print('others', collections.Counter(int(x[3]) for x in got)); print('others > 0 with share >= 99%', sum(int(x[3]) > 0 and int(x[2]) >= 990000 for x in got), 'share 1000000 with others', sum(int(x[3]) > 0 and int(x[2]) == 1000000 for x in got), 'share < 1/2', sum(int(x[2]) <= 500000 for x in got))
print('largest share small:', sorted((int(x[2]), i) for i, x in enumerate(r) if x[0] == '1')[:8])
b, t = go(((4, 1), dict(one=mws, two=f))); q = b[1:]; print('first: another watershed than largest', sum(x[0] == '1' and x[1] != y[1] for x, y in zip(q, r)), 'share of those', sorted(int(x[2]) for x, y in zip(q, r) if x[0] == '1' and x[1] != y[1])[:5], t)
# sites near the edge of the layer: state 1 with a small share while most of the site is outside all watersheds
# the same sites as one point (their representative point)
p = [(None, [], (u(g.representative_point().x), u(g.representative_point().y))) for g in S.geometry]
c, t = go(((4, 0), dict(one=mws, two=p))); print('by one point: another watershed', sum(x[1] != y[1] for x, y in zip(c[1:], r)), 'none', sum(x[0] == '2' for x in c[1:]))
