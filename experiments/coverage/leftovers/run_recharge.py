"""294, length of rivers inside a watershed: native/recharge, section 2, beside CoRE Stack. The scales are those that native/zones gives.
usage: . .tools/kept/scripts/places_env.sh; $PY experiments/coverage/leftovers/run_recharge.py SCRATCH"""
from base import *
import geopandas as gpd, pandas as pd
from shapely.geometry import Polygon, LineString, MultiLineString, box

DEG = 10 ** 15
G = pull('dpr/gen_mws_report.py', ['filter_within_boundary', 'calculate_river_length', 'create_gdf'], gpd=gpd, pd=pd)
at = lambda v: near(Q(float(v)) * DEG)
run_of = lambda c: [len(c), *(at(v) for xy in c for v in xy[:2])]
def scales(sheds):
    """kx and ky at the centre of each outline, in mm for a degree, from the program of native/zones."""
    q = ['outlines', len(sheds)]
    for g in sheds:
        ps = list(getattr(g, 'geoms', [g])); q += ['body', 'shape', 'none', '-', len(ps)]
        for p in ps:
            q.append(1 + len(p.interiors))
            for r in (p.exterior, *p.interiors): q.append(len(r.coords)); q += [repr(float(v)) for xy in r.coords for v in xy[:2]]
    (TMP / 'zones').write_text('\n'.join(map(str, q)) + '\n')
    out = [l.split() for l in run('zones_proof/build/zones', TMP / 'zones').splitlines()]; assert out[0] == ['accepted'], out[0]
    z = [l for l in out if l[0] == 'zone']; assert len(z) == len(sheds)
    return [(int(l[6]), int(l[7])) for l in z]
def ask(shed, scale, rivers):
    """Rivers are pairs of an order and a line. Lengths in mm of the orders 1 to 11, and of all others together."""
    ps = list(getattr(shed, 'geoms', [shed])); o, total = [len(ps)], len(ps)
    for p in ps:
        rs = (p.exterior, *p.interiors); o.append(len(rs)); total += len(rs)
        for r in rs: o += run_of(r.coords); total += len(r.coords)
    l = [len(rivers)]; total += len(rivers)
    for k, g in rivers:
        gs = list(getattr(g, 'geoms', [g])); l += [k, len(gs)]; total += len(gs)
        for r in gs: l += run_of(r.coords); total += len(r.coords)
    return [2, *scale, 1, 1, total, *o, *l]
def compare(name, cases, limit=1e-3):
    """Cases of a watershed and its rivers with their names, None for none. Names 1 to 11 are given out here, in the order in which they come."""
    sc = scales([s for s, _ in cases]); questions, names = [], []
    for (shed, rivers), k in zip(cases, sc):
        n = list(dict.fromkeys(a for a, _ in rivers if a is not None)); assert len(n) <= 11; names.append(n)
        questions.append(ask(shed, k, [(n.index(a) + 1 if a is not None else 0, g) for a, g in rivers]))
    answers = [[int(v) for v in a] for a in lines('recharge/recharge', questions)]; assert all(a[0] == 0 for a in answers), [a for a in answers if a[0]][:3]
    a, b, c, lost = Tally(f'{name}: code in EPSG:3857, times the cosine of the latitude, relative'), Tally(f'{name}: the same function on a flat map around the centre, relative'), Tally(f'{name}: which rivers have a length'), 0
    for (shed, rivers), n, w in zip(cases, names, answers):
        gdf = G['create_gdf']([dict(name=x, geometry=g) for x, g in rivers])
        flat = f'+proj=aeqd +lat_0={shed.centroid.y} +lon_0={shed.centroid.x} +datum=WGS84'
        def code(crs=None):
            if not len(gdf): return {}
            _, inside, _ = G['filter_within_boundary'](gdf, gpd.GeoDataFrame(dict(uid=['1']), geometry=[shed], crs=4326), shed)
            return {r['name']: r['length'] for r in G['calculate_river_length'](inside, **({'target_crs': crs} if crs else {}))}
        own = {x: w[1 + i] / 1000 for i, x in enumerate(n) if w[1 + i] > 10}; web, true = code(), code(flat); lost += w[12] / 1000
        c.equal(set(own), {k for k, v in web.items() if v > .01})
        for k in set(own) & set(web): a.close(web[k] / own[k] * math.cos(math.radians(shed.centroid.y)), 1, .01, k); b.close(true[k] / own[k], 1, limit, k)
    a.say(); b.say(); c.say(); print(f'      without a name, in no line of the code: {lost / 1000:.2f} km'); return questions
rng = random.Random(294); num = lambda v: round(v, 9); cases = []
for k in range(220):
    x, y, w = num(rng.uniform(74, 85)), num(rng.uniform(9, 30)), .05
    shed = Polygon([(x, y), (num(x + w), num(y + rng.uniform(-.01, .01))), (num(x + w * .9), num(y + w)), (x, num(y + w * rng.uniform(.7, 1)))], [[(num(x + .01), num(y + .012)), (num(x + .02), num(y + .012)), (num(x + .015), num(y + .02))]] if k % 4 == 1 else [])
    rivers = []
    for _ in range(0 if k == 0 else rng.randint(1, 8)):
        p = [(num(x + rng.uniform(-.02, w + .02)), num(y + rng.uniform(-.02, w + .02))) for _ in range(rng.randint(2, 7))]
        g = LineString(p) if rng.random() < .8 else MultiLineString([p, [(num(a + .003), num(b + .001)) for a, b in p]])
        rivers.append((rng.choice(('A', 'B', 'C', 'D', None)), g))
    if k % 5 == 1: rivers += [('Twice', LineString([(x, y), (num(x + .03), num(y + .03))]))] * 2
    if k % 7 == 1: rivers += [('Far', LineString([(num(x - 1), y), (num(x - .9), y)]))]
    cases.append((shed, rivers))
print('294, length of the rivers with each name'); questions = compare('220 made-up watersheds', cases)
i = next(i for i, c in enumerate(cases) if i and c[1]); q = questions[i]; r = [*q]; r[1] += 10 ** 6
print('   control: kx 1 km longer:', lines('recharge/recharge', [q])[0][1:5], 'and', lines('recharge/recharge', [r])[0][1:5])
sheds = gpd.read_file(shed_file()); roads = [g for g in gpd.read_file(BUILD / 'pipelines/E/roads.geojson').geometry if g.geom_type.endswith('LineString')]
R = gpd.GeoSeries(roads, crs=4326)
print('roads of the district in the place of rivers, as there are no river lines here; made-up names')
compare('114 watersheds of Chintamani', [(g, [(('P', 'Q', 'R', 'S', None)[i % 5], R.iloc[i]) for i in R.index[R.intersects(box(*g.bounds))]]) for g in sheds.geometry])
one = box(78, 13, 78.01, 13.01)
for name, l in (('along the west side', [(78, 13), (78, 13.01)]), ('along the east side', [(78.01, 13), (78.01, 13.01)])):
    gdf = G['create_gdf']([dict(name='A', geometry=LineString(l))]); _, ins, _ = G['filter_within_boundary'](gdf, gpd.GeoDataFrame(dict(uid=['1']), geometry=[one], crs=4326), one)
    print('   a river', name, '| code, m', [round(v['length'], 1) for v in G['calculate_river_length'](ins)], '| program, m', int(lines('recharge/recharge', [ask(one, scales([one])[0], [(1, LineString(l))])])[0][1]) / 1000)
