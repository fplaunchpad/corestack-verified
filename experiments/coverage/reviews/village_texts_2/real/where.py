"""Point 2: how many of the published works lie in the shapes of the tehsil; and what the years and kinds say there. where.py ROOT. Reads places, stamps and kinds only."""
import json, sys, re, collections as c
from shapely.geometry import shape, Point; from shapely import STRtree
p = sys.argv[1] + '/native/build/pipelines/C/'; S = [shape(f['geometry']).buffer(0) for f in json.load(open(p + 'panchayat_boundaries.chik_ballapur_chintamani.json'))['features'] if f['geometry']]
W = [f['properties'] for f in json.load(open(p + 'nrega_assets.chik_ballapur_chintamani.json'))['features']]; t = STRtree(S)
year = lambda s: int(s[:4]) if s[4] == '-' else 2000 + int(s[7:9])
inside = [w for w in W if w['lat'] is not None and len(t.query(Point(float(w['lon']), float(w['lat'])), 'intersects'))]
print('works', len(W), 'in a shape of the tehsil', len(inside), 'boxes', min(float(w['lat']) for w in W), max(float(w['lat']) for w in W), min(float(w['lon']) for w in W), max(float(w['lon']) for w in W))
for n, l in (('all', W), ('tehsil', inside)):
    y = c.Counter(year(w['creation_t']) for w in l); print(n, sorted(y.items()), '2016 and 2017: %.0f%%' % (100 * (y[2016] + y[2017]) / len(l)), 'since 2022: %.1f%%' % (100 * sum(v for k, v in y.items() if k > 2021) / len(l)), 'no kind: %.1f%%' % (100 * sum(w['WorkCatego'] in ('', 'Un Identified', None) for w in l) / len(l)))
    r = c.Counter((w['creation_t'], w['lat'], w['lon']) for w in l); print('   same stamp and place', sum(v - 1 for v in r.values()), '| same place', sum(v - 1 for v in c.Counter((w['lat'], w['lon']) for w in l).values()))
