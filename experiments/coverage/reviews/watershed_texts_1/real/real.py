"""Figures of section 14 from the published layers of Chintamani. real.py PROGRAM. Needs shapely and pyproj ($PY after places_env.sh)."""
import os
import json, sys, math, subprocess, pathlib, collections
from fractions import Fraction as F
from statistics import median
from decimal import Decimal as D
B = pathlib.Path(os.environ['REPO']+'/native/build'); O = pathlib.Path(__file__).resolve().parent; RUN = sys.argv[1]
def layer(p): return json.load(open(B/p))['features']
def props(p): return {f['properties']['uid']: f['properties'] for f in layer(p)}
def ask(lines):
    (O/'tmp/real.in').write_text('\n'.join(lines) + '\n'); subprocess.run([RUN, O/'tmp/real.in', O/'tmp/real.out'], check=True, capture_output=True)
    return [l.split() for l in (O/'tmp/real.out').read_text().splitlines()]
def cm2(ha): return round(ha * 10**8)
from pyproj import Geod, Transformer
from shapely.geometry import shape
from shapely.ops import unary_union, transform
geod = Geod(ellps='WGS84'); mer = Transformer.from_crs(4326, 3857, always_xy=True).transform
cl = props('terrain-scout/published/cluster.json'); feats = layer('terrain-scout/published/cluster.json')
geo = {f['properties']['uid']: shape(f['geometry']) for f in feats}; area = {u: p['area_in_ha'] for u, p in cl.items()}
T = sum(area.values()); print('watersheds', len(cl), 'area ha', round(T))
# --- 7 landforms
K = ['plain_area', 'ridge_area', 'slopy_area', 'valley_area', 'hill_slopes_area']
mean = [sum(cl[u][k]*area[u] for u in cl)/T for k in K]; print('tehsil percent', [round(m, 3) for m in mean])
def div(p, q):
    sp, sq = sum(p), sum(q); p = [x/sp for x in p]; q = [x/sq for x in q]; t = 0
    for a, b in zip(p, q):
        m = (a+b)/2
        if a: t += a*math.log(a/m)/2
        if b: t += b*math.log(b/m)/2
    return t
ds = {u: div([cl[u][k] for k in K], mean) for u in cl}
print('differ distance', sum(d > .01 for d in ds.values()), 'divergence', sum(d > .1 for d in ds.values()), 'largest D', max(ds.values()), 'nearest to .01', min(abs(d-.01) for d in ds.values()))
def cells(v): return ' '.join(f'{round(x*10000)} 0' for x in v)
for on in (0, 1):
    a = ask([f'7 {on} 100 5 5 {cells([cl[u][k] for k in K])} {cells(mean)}' for u in cl]); print('program: on', on, 'differ', sum(x[1] == '1' for x in a))
print('largest landform', collections.Counter(max(K, key=lambda k: cl[u][k]) for u in cl), 'second', collections.Counter(sorted(K, key=lambda k: -cl[u][k])[1] for u in cl))
rest = sorted(cl[u]['valley_area']+cl[u]['ridge_area']+cl[u]['hill_slopes_area'] for u in cl); print('valleys+ridges+hills: median', median(rest), 'max', rest[-1])
sl = props('terrain-scout/published/lulc_slope.json'); pl = props('terrain-scout/published/lulc_plain.json'); print('slopes lines', len(sl), 'plains', len(pl), 'area share', 100*sum(area[u] for u in sl)/T, 'with any slopes', sum(cl[u]['slopy_area'] > 0 for u in cl), 'clusters', collections.Counter(cl[u]['terrainClusters'] for u in cl))
sw = sum(area[u]*cl[u]['slopy_area'] for u in cl); print('part of all slope land in these five', 100*sum(area[u]*cl[u]['slopy_area'] for u in sl)/sw, 'sh/tree', [sum(area[u]*sl[u][k] for u in sl)/sum(area[u] for u in sl) for k in ('shrub_scrub', 'forests')])
# --- 4 compactness
def ring(g): return [r for p in (g.geoms if g.geom_type != 'Polygon' else [g]) for r in [p.exterior]]
C, lines = {}, []
for u, g in geo.items():
    P = sum(geod.line_length(*zip(*[c[:2] for c in r.coords])) for r in ring(g)); A = abs(geod.geometry_area_perimeter(g)[0])
    gm = transform(mer, g); steps = [(x2-x1, y2-y1) for r in ring(g) for (x1, y1), (x2, y2) in zip([c[:2] for c in r.coords], [c[:2] for c in r.coords][1:])]
    flat = sum(abs(a) < 1e-9 or abs(b) < 1e-9 for a, b in steps)/len(steps); s = g.simplify(.0003); Ps = sum(geod.line_length(*zip(*[c[:2] for c in r.coords])) for r in ring(s)); As = abs(geod.geometry_area_perimeter(s)[0])
    C[u] = (100*P/(2*math.sqrt(math.pi*A)), 100*gm.length/(2*math.sqrt(math.pi*gm.area)), flat, 100*Ps/(2*math.sqrt(math.pi*As)), A/1e4/area[u], gm.length/P)
    lines.append(f'4 {round(P*1000)} 0 {round(A*1e4)} 0')
a = ask(lines); print('compactness program = own', all(abs(int(x[1]) - C[u][0]) <= .5001 for x, u in zip(a, C)))
v = sorted(c[0] for c in C.values()); print('compactness min/med/max', v[0], median(v), v[-1], 'in 3857 med', median(c[1] for c in C.values()), 'steps along axes', median(c[2] for c in C.values()), 'simplified 30 m med', median(c[3] for c in C.values()), 'ratio med/max', median(c[0]/c[3] for c in C.values()), max(c[0]/c[3] for c in C.values()), 'length 3857/ground', median(c[5] for c in C.values()), 'parts', collections.Counter(g.geom_type for g in geo.values()))
r1 = sorted(C, key=lambda u: C[u][0]); r2 = sorted(C, key=lambda u: C[u][3]); print('rank moves by up to', max(abs(r1.index(u)-r2.index(u)) for u in C))
# --- 5 side
whole = unary_union([g.buffer(0) for g in geo.values()]); c = whole.centroid; print('centre', c.x, c.y, 'inside', whole.contains(c), 'parts of the outline', len(getattr(whole, 'geoms', [whole])))
q = lambda t: round(t*10**9); ax = [ask([f'5 {k} {q(c.x)} 0 {q(c.y)} 0 {q(g.centroid.x)} 0 {q(g.centroid.y)} 0' for g in geo.values()]) for k in (0, 1)]
print('sides', collections.Counter(x[1] for x in ax[0]), 'same with single', ax[0] == ax[1])
# how many are within 22.5 degrees of a compass point other than the diagonal that they are given
wrong = 0; near = 0
for g in geo.values():
    az, _, dist = geod.inv(c.x, c.y, g.centroid.x, g.centroid.y); wrong += round(az/45) % 2 == 0; near += dist < 1000
print('nearer to north, east, south or west than to the diagonal that is said', wrong, 'of', len(geo), '; within 1 km', near)
