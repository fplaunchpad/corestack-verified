import io, contextlib
s = io.StringIO()
with contextlib.redirect_stdout(s): exec(open('figures.py').read())
import statistics
print('stored/outline median', statistics.median(a / b for a, b in zip(st, geo)))
none = [i for i in range(len(wb)) if not res['touch'][i]]; print('no village here: published', collections.Counter(P[i]['intersecting_villages_count'] for i in none)); 
import shapely
U = shapely.unary_union(SV); W = shapely.unary_union(SM); print('villages cover of watersheds', U.intersection(W).area / W.area, 'bodies outside all villages by shapely', sum(not U.intersects(SW[i]) for i in range(len(wb))), 'sum of village areas over union', sum(v.area for v in SV) / U.area)
d = collections.Counter()
for i in range(len(wb)):
    if i in set(none): continue
    names = {NA[j] for j in res['touch'][i] if NA[j]}; pub = P[i]['covering_village_names']; d[(len(names) == P[i]['intersecting_villages_count'], ', '.join(sorted(names)) == pub)] += 1
print('where there is a village: count equal, text equal', d)
f = []
for i in range(len(wb)):
    l = [SW[i].intersection(SV[j]).area / SW[i].area for j in res['touch'][i]]
    if l and min(l) < .02: f.append(min(l))
f.sort(); print('shares near 1%', [round(x, 5) for x in f if .007 < x < .013], len(f)); o = [i for i in range(len(wb)) if 0 < len(res['touch'][i]) and any(SW[i].intersection(SV[j]).area < .01 * SW[i].area for j in res['touch'][i])]; print('in several villages', sum(len(x) > 1 for x in res['touch']), 'published more than one', sum(P[i]['intersecting_villages_count'] > 1 for i in range(len(wb))), '; bodies in the 1% group with one village only', sum(len(res['touch'][i]) == 1 for i in o))
# watersheds: the published key against the outlines
near2 = STRtree(SM); dif = collections.Counter(); idm = [x['properties']['uid'] for x in mws]
for i in range(len(wb)):
    for m in (0,): 
        l = sorted(int(j) for j in near2.query(SW[i].buffer(1e-6))); a = ask([[5, 0, 1, *num(OW[i]), len(l), *(w for j in l for w in [1, 0x4e00 + j, *num(OM[j])]), -1]])[0] if i < 0 else None
    k = [idm[j] for j in l if SM[j].intersects(SW[i])]; dif[len(k), P[i]['mws_uid_list'] == '_'.join(k)] += 1
print('watersheds met, published key equal', dif); ar = sorted(area); print('largest areas m2', [round(x) for x in ar[-3:]])
big3 = [a for a, x in zip(area, res['touch'])]
# whether the census record fits: spread against outline and distance is not told
q = [i for i in m]; 
print('depth/kept: matched bodies below 900 m2', sum(area[i] < 900 for i in [i for i, p in enumerate(P) if p['census_id'] not in (None, '', 'NA')]))
