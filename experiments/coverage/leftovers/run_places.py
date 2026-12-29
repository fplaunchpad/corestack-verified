"""325, watershed of a settlement and of a well, and the centre of a plan: native/places, section 4, and native/zones beside CoRE Stack.
The database of the plans is a stand-in: nothing here comes from a real plan.
usage: . .tools/kept/scripts/places_env.sh; $PY experiments/coverage/leftovers/run_places.py SCRATCH"""
from base import *
import geopandas as gpd, pandas as pd
from types import SimpleNamespace as NS
from unittest.mock import MagicMock
from shapely.geometry import Polygon, MultiPolygon, Point, box, mapping
sys.path.insert(0, str(ROOT / 'native/places'))
import ask as words

DEG = 10 ** 15
at = lambda v: near(Q(float(v)) * DEG)
outline = lambda g: [[[(at(c[0]), at(c[1])) for c in r.coords] for r in (p.exterior, *p.interiors)] for p in getattr(g, 'geoms', [g])]
def watershed_of(pick, sheds, points):
    """sheds: pairs of a number and a shape. For each point the state and the number of the watershed. pick: 0 largest, 1 first."""
    out = words.ask(BUILD / 'places/places', words.question(4, pick, one=[(n, [], outline(g)) for n, g in sheds], two=[(None, [], None if p is None else (at(p[0]), at(p[1]))) for p in points]), TMP).split('\n')[:-1]
    assert out[0] == '0', out[:2]; return [tuple(map(int, l.split()[:2])) for l in out[1:]]
def centres(groups):
    """The centre of each list of shapes, taken as the parts of one outline, in 10^-9 degree: native/zones, section 4."""
    q = ['outlines', len(groups)]
    for gs in groups:
        ps = [p for g in gs for p in getattr(g, 'geoms', [g])]; q += ['watershed', 'stored', 'none', '-', len(ps)]
        for p in ps:
            q.append(1 + len(p.interiors))
            for r in (p.exterior, *p.interiors): q.append(len(r.coords)); q += [repr(float(v)) for c in r.coords for v in c[:2]]
    (TMP / 'zones').write_text('\n'.join(map(str, q)) + '\n'); out = [l.split() for l in run('zones_proof/build/zones', TMP / 'zones').splitlines()]
    assert out[0] == ['accepted'], out[0]; return [(int(l[2]), int(l[3])) for l in out[1:]]

plan = NS(id=1, village_name='', gram_panchayat='', tehsil_soi=NS(tehsil_name=''), district_soi=NS(district_name=''), state_soi=NS(state_name=''))
now = {}
class Rows(list):
    def filter(s, **k): return s
    exclude = filter
D = pull('dpr/gen_dpr.py', ['get_mws_uid_for_settlement_gdf', 'get_all_wells_with_mws', 'get_all_waterbodies_with_mws'], Point=Point, ODK_well=NS(objects=type('O', (), {'filter': lambda s, **k: now['wells']})()), ODK_waterbody=NS(objects=type('O', (), {'filter': lambda s, **k: now['wells']})()))
B = pull('dpr/get_dpr_sectionwise_data.py', ['get_section_b_data'], gpd=gpd, to_utf8=str, get_settlement_coordinates_for_plan=lambda i: now['settlements'], get_mws_uid_for_settlement_gdf=D['get_mws_uid_for_settlement_gdf'])
def plan_by_code(shapes, homes, wells):
    now['settlements'] = [('S', y, x) for x, y in homes]; now['wells'] = Rows(NS(longitude=x, latitude=y) for x, y in wells)
    text, pairs, gdf = B['get_section_b_data'](plan, len(homes), dict(features=[dict(type='Feature', properties=dict(uid=f'7_{i + 1}'), geometry=mapping(g)) for i, g in enumerate(shapes)]))
    own = [D['get_mws_uid_for_settlement_gdf'](gdf, y, x) for x, y in homes]; ids = {p['mws_id'] for p in pairs}
    a = [m for _, m in D['get_all_wells_with_mws'](plan, ids, gdf)]; assert a == [m for _, m in D['get_all_waterbodies_with_mws'](plan, ids, gdf)]
    return [int(u.split('_')[1]) if u else 0 for u in own], [0 if m == 'N/A' else int(m.split('_')[1]) for m in a], text['village_coordinates']

def compare(name, cases, wrong=False):
    """Cases of shapes, settlements and wells. Three calls: settlements with `first`, wells with `largest` among the watersheds that have a settlement, the centre of these."""
    t, w, e, c, only = Tally(f'   {name}: settlements'), Tally(f'   {name}: wells and water bodies, not on a border'), Tally(f'   {name}: wells on a border'), Tally(f'   {name}: centre of the plan, degrees'), 0; groups, texts = [], []
    for k, (shapes, homes, wells) in enumerate(cases):
        code_h, code_w, centre = plan_by_code(shapes, homes, wells); numbered = [(i + 1, g) for i, g in enumerate(shapes)]
        h = [n for _, n in watershed_of(1, numbered[::-1] if wrong else numbered, homes)]
        for i, (a, b) in enumerate(zip(h, code_h)): t.equal(a, b, (k, i))
        chosen = [(n, g) for n, g in numbered if n in set(h)]                                    # done here, and in no proof
        for i, (a, b) in enumerate(zip(watershed_of(0, chosen, wells), code_w)): (e if any(g.boundary.distance(Point(wells[i])) == 0 for g in shapes) else w).equal(a[1], b, (k, i))
        if chosen: groups.append([g for _, g in chosen]); texts.append(centre)
        else: only += 1; c.equal(centre, 'Not available', k)
    for k, ((x, y), s) in enumerate(zip(centres(groups), texts)): lat, lon = map(float, s.split(', ')); c.close(x / 1e9, lon, 5.6e-9, k); c.close(y / 1e9, lat, 5.6e-9, k)
    for x in (t, w, e, c): x.say()
    if only: print('      plans without a watershed, "Not available" in the code:', only)
rng = random.Random(325); G = 1 / 1024                                                           # corners on a grid of 1/1024 degree, so that a point can lie exactly on a side
def made(k):
    X, Y = rng.randint(70 * 1024, 90 * 1024), rng.randint(9 * 1024, 34 * 1024); n = rng.randint(1, 3); m = rng.randint(1, 3); s = 16
    P = {(i, j): ((X + i * s + (0 if k % 2 else rng.randint(-5, 5))) * G, (Y + j * s + (0 if k % 2 else rng.randint(-5, 5))) * G) for i in range(n + 1) for j in range(m + 1)}
    shapes = [Polygon([P[i, j], P[i + 1, j], P[i + 1, j + 1], P[i, j + 1]]) for i in range(n) for j in range(m)]; rng.shuffle(shapes)
    if k % 6 == 1: a = shapes[0].bounds; shapes[0] = Polygon(shapes[0].exterior.coords, [[(a[0] + 4 * G, a[1] + 4 * G), (a[0] + 9 * G, a[1] + 4 * G), (a[0] + 6 * G, a[1] + 9 * G)]])
    if k % 6 == 3 and len(shapes) > 2: shapes = [MultiPolygon([shapes[0], box(P[0, 0][0] - 1, P[0, 0][1], P[0, 0][0] - 1 + 8 * G, P[0, 0][1] + 8 * G)]), *shapes[1:]]
    def point():
        r = rng.random()
        if r < .25: return rng.choice(list(P.values()))
        if r < .4: a, b = rng.choice([(P[i, j], P[i + 1, j]) for i in range(n) for j in range(m + 1)] + [(P[i, j], P[i, j + 1]) for i in range(n + 1) for j in range(m)]); return (a[0] + b[0]) / 2, (a[1] + b[1]) / 2
        return X * G + rng.uniform(-.004, n * s * G + .004), Y * G + rng.uniform(-.004, m * s * G + .004)
    return shapes, [point() for _ in range(0 if k % 10 == 0 else rng.randint(1, 4))], [point() for _ in range(rng.randint(0, 6))]
cases = [made(k) for k in range(240)]
print('325'); compare('240 made-up plans', cases)
compare('control: the list of watersheds turned round', cases[:80], wrong=True)
sheds = gpd.read_file(shed_file()); shapes = list(sheds.geometry); works = [f['properties'] for f in layer('pipelines/C/nrega_assets.chik_ballapur_chintamani.json')]      # only the positions are read
spots = sorted({(float(p['lon']), float(p['lat'])) for p in works if p['lon'] is not None and p['lat'] is not None}); rng.shuffle(spots)
real = [(shapes, spots[40 * i:40 * i + 3], spots[40 * i + 3:40 * i + 23]) for i in range(20)]
print('   positions of public works stand for settlements and wells, 20 plans of 3 and 20 in the 114 watersheds of Chintamani'); compare('Chintamani', real)
t = Tally('   centre of each of the 114 watersheds, as in the table of the plan')
for (x, y), g in zip(centres([[g] for g in shapes]), shapes): t.close(x / 1e9, g.centroid.x, 1e-9); t.close(y / 1e9, g.centroid.y, 1e-9)
t.say()
one, two = box(78, 13, 78.02, 13.01), box(78.01, 13, 78.03, 13.01); c = gpd.GeoSeries([one, two]).union_all().centroid
print('   two watersheds that overlap by half: centre by the union', round(c.x, 9), '| with both as parts', centres([[one, two]])[0][0] / 1e9); one = box(78, 13, 78.02, 13.01); far = box(78.015, 13, 78.017, 13.01); print('   a small one inside a large one: by the union', round(one.union(far).centroid.x, 9), '| as parts', centres([[one, far]])[0][0] / 1e9)
print('   a settlement without a position: state', watershed_of(1, [(1, one)], [None])[0][0], '| code', end=' ')
try: plan_by_code([one], [(None, None)], [])
except TypeError: print('TypeError (#417)')
print('   a well in a watershed without a settlement: among all watersheds', watershed_of(0, [(1, box(78, 13, 78.01, 13.01)), (2, box(78.01, 13, 78.02, 13.01))], [(78.015, 13.005)])[0], '| code', plan_by_code([box(78, 13, 78.01, 13.01), box(78.01, 13, 78.02, 13.01)], [(78.005, 13.005)], [(78.015, 13.005)])[1], '(#112)')

print('   the centre of the plan when the name of a settlement holds a colon or a semicolon (create_table_village_brief)')
def brief(names):
    """The text of the row for the position of the village, with a stand-in for the document."""
    rows = [NS(cells=[MagicMock(), MagicMock()]) for _ in range(8)]; doc = MagicMock(); doc.add_table.return_value = NS(rows=rows, style=None)
    E = pull('dpr/gen_dpr.py', ['add_section_b', 'create_table_village_brief', 'get_mws_uid_for_settlement_gdf'], gpd=gpd, Point=Point, to_utf8=str, get_settlement_coordinates_for_plan=lambda i: [(n, 13.005, 78.005) for n in names])
    try: E['add_section_b'](doc, plan, len(names), dict(features=[dict(type='Feature', properties=dict(uid='7_1'), geometry=mapping(box(78, 13, 78.01, 13.01)))]))
    except Exception as e: return f'{type(e).__name__}: {e}'
    return rows[7].cells[1].text
for names in (['North'], ['Ward 2: North'], ['North; South']): print('     ', names, brief(names))
