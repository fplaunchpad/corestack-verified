"""Sections 2 to 6 of rule_3.py beside CoRE Stack's functions at 800ff992, on made-up data, and the watersheds of Chintamani. Tests and no proofs. Run as faults.py, with a folder for temporary files as the first argument."""
import contextlib, io, random, sys
with contextlib.redirect_stdout(io.StringIO()): from faults import *
import rule_3 as R
from shapely.geometry import MultiPolygon, shape
from shapely.ops import unary_union
Q, D = R.Q, R.DEG; TMP = Path(sys.argv[1]); rng = random.Random(3); ROOT = Path(__file__).resolve().parents[4]
at = lambda x, y: (int(Q(repr(float(x))) * D), int(Q(repr(float(y))) * D))
def outline(g): return [[[at(*p) for p in list(r.coords)[:-1]] for r in (q.exterior, *q.interiors)] for q in getattr(g, 'geoms', [g])]
rect = lambda *b: Polygon([(b[0], b[1]), (b[2], b[1]), (b[2], b[3]), (b[0], b[3])])

print('== 295 and 296: both reports with stand-ins for GeoServer, the sheet and the database')
class Rows:
    def __init__(s, reply): s.objects = s; s.reply = reply
    def filter(s, **k): return s
    def first(s): return NS(overpass_response=s.reply)
def report(which, sheds, things, uid='1_1', spy=None):
    """things: (tags with a name, geometry)"""
    f = TMP / 'sheds.json'; gpd.GeoDataFrame(dict(uid=[f'1_{i + 1}' for i in range(len(sheds))]), geometry=sheds, crs=4326).to_file(f, driver='GeoJSON'); nodes, rest = [], []
    for tags, g in things:
        if g.geom_type == 'Point': nodes.append(dict(type='node', id=len(nodes), lon=g.x, lat=g.y, tags=tags)); continue
        ids = []; c = list((g.exterior if g.geom_type == 'Polygon' else g).coords)
        for x, y in (c[:-1] if g.geom_type == 'Polygon' else c): nodes.append(dict(type='node', id=len(nodes), lon=x, lat=y)); ids.append(len(nodes) - 1)
        rest.append(dict(type='way', nodes=ids + ids[:1] * (g.geom_type == 'Polygon'), tags=tags))
    path, main, read = dict(mws=('dpr/gen_mws_report.py', 'get_osm_data', 'read_excel_sheet'), tehsil=('dpr/gen_tehsil_report.py', 'get_tehsil_data', 'read_sheet'))[which]
    s = pull(path, [main, 'create_gdf', 'filter_within_boundary', 'calculate_river_length', 'calculate_area', 'check_point_position'] + ['display_name'] * (which == 'mws'), DATA_DIR_TEMP='', get_geojson=lambda *a: str(f), Overpass_Block_Details=Rows(dict(elements=nodes + rest)), unary_union=unary_union, MultiPolygon=MultiPolygon, Polygon=Polygon, LineString=LineString, **{read: lambda *a: pd.DataFrame(dict(area_in_ha=[100.0]))})
    if spy is not None: g = s['check_point_position']; s['check_point_position'] = lambda r, p: spy.append((r, p, g(r, p))) or spy[-1][2]
    return s[main]('S', 'D', 'b', *([uid] if which == 'mws' else []))
lake = lambda n, *b: (dict(name=n, natural='water'), rect(*b)); wood = lambda n, *b: (dict(name=n, natural='wood'), rect(*b))
A, B = rect(78, 13.5, 78.01, 13.51), rect(78.03, 13.5, 78.04, 13.51)                # two pieces of a tehsil, 2.2 km apart
feats = [wood('Small wood', 78.001, 13.501, 78.003, 13.503), wood('Great wood', 78.003, 13.503, 78.009, 13.509), lake('Long lake', 78.004, 13.506, 78.036, 13.507), lake('Outer lake', 78.011, 13.502, 78.014, 13.505), (dict(name='Asha', place='town'), Point(78.012, 13.505)), (dict(name='Bela', place='town'), Point(78.0349, 13.505)), (dict(name='Kala', natural='ridge'), LineString([(77.99, 13.505), (78.02, 13.505)]))]
seen = []; print('tehsil:', report('tehsil', [A, B], feats, spy=seen)); print('places as the code sees them:', [(round(p.x, 4), w) for _, p, w in seen], 'and in the text above no side is named'); both = report('mws', [A, B], feats); print('watershed, about the tehsil:', both[0]); print('watershed, about itself:', both[1])
o = outline(A) + outline(B); T = [outline(g) for _, g in feats[2:4]]; P = [at(78.012, 13.505), at(78.0349, 13.505)]
for w in (0, 5 * 10**12): r = R.named(o, T, [[[at(77.99, 13.505), at(78.02, 13.505)]]], P, w, 16, 'area', 10**8, 5, 10**7); print('rule, margin', w, 'lakes', r['chosen'], 'towns', r['points'], 'ridge', r['lines'])
print('sides by the rule, whole outline', R.sides(o, P, 'centre')['sides'], 'first piece alone', R.sides(outline(A), P, 'centre')['sides'])
print('six lakes, watershed:', report('mws', [A], [lake(f'L{i}', 78.001, 13.5 + i * .0015, 78.001 + .001 * (2 + i % 3), 13.501 + i * .0015) for i in range(6)])[0])

print('== 296, the margin of GEOS beside D, in square degrees')
worst = {4: 0, 16: 0, 64: 0}; gb = 0; far = 0
for _ in range(60):
    c = [(rng.uniform(0, .02) if i else rng.uniform(0, .02), rng.uniform(0, .02)) for i in range(3)]; g = Polygon([(78 + x, 13.5 + y) for x, y in c])
    if g.area < 1e-5: continue
    code = g.buffer(.005); fine = g.buffer(.005, quad_segs=2000).area
    for n in worst: u = unary_union([Polygon([(x / D, y / D) for x, y in p[0]]) for p in R.wider(outline(g), 5 * 10**12, n)]); worst[n] = max(worst[n], abs(u.area - fine) / fine); far = max(far, u.symmetric_difference(code).area / fine) if n == 16 else far
    gb = max(gb, abs(code.area - fine) / fine)
print('largest relative error of the area of the widened outline: GEOS as the code uses it', f'{gb:.1e}', {n: f'{v:.1e}' for n, v in worst.items()}, 'D of 16 beside GEOS', f'{far:.1e}')

print('== 315: the engine')
J = json.loads(subprocess.run(['git', '-C', str(CODE), 'show', '800ff992:dpr/utils/block_patterns.json'], capture_output=True, text=True, check=True).stdout); book = {}
def sheet(f, s):
    if s not in book: raise KeyError(s)
    return book[s].copy()
eng = pull('dpr/gen_tehsil_report.py', ['get_pattern_intensity'], DATA_DIR_TEMP='', read_sheet=sheet, load_block_patterns=lambda: J)['get_pattern_intensity']
K = ['Soil and water conservation', 'Land restoration', 'Plantations', 'Irrigation on farms', 'Other farm works', 'Off-farm livelihood assets', 'Community assets']; MILL = 10**6
# columns: 0 change of the groundwater, 1 moderate, 2 severe, 3 dry spell, 4 rabi, 5 whole, 6 to barren, 7 to scrub, 8 crops changed, 9 trees lost, 10 mines, 11 works
FIG = [('name', 0, 'skip', 'groundwater'), ('trend', 0, 'skip', None), ('years', [1, 2], 'skip', 5 * MILL), ('mean', 3, 'skip', None), ('part', [4, 5], 'skip', None), ('trend', 5, 'skip', None), ('total', [6, 7], 'strict', None), ('total', [8], 'strict', None), ('total', [9], 'strict', None), ('there', 10, 'skip', None), ('village', 0, 'skip', None), ('village', 1, 'skip', None), ('total', [11], 'skip', None)]
TAB = [(1, [(0, '!=', 0), (1, '=', -1)]), (1, [(2, '>=', 2), (3, '>=', 2 * MILL)]), (1, [(4, '<', Q(3, 10)), (5, '=', -1)]), (1, [(6, '>', 30 * MILL), (7, '>', 30 * MILL)]), (1, [(8, '>', 50 * MILL)]), (1, [(9, '=', 1)]), (0, [(10, '>', 17 * MILL), (11, '>', 33 * MILL)]), (0, [(12, '<', 100 * MILL)])]
ORDER = ['groundwater_stress', 'high_drought_incidence', 'high_irrigation_risk', 'low_yield', 'forest_degradation', 'mining_presence', 'caste', 'nrega']
def made(W, Y, blank, many):
    b = lambda v: nan if rng.random() < blank else v; col = lambda f, y: [[b(f(w, j)) for j in range(y)] for w in range(W)]; down = [rng.random() < .6 for _ in range(W)]
    return dict(cls=[None if rng.random() < blank else rng.choice(['Safe', 'Critical', 'Semi-Critical', 'Over-Exploited']) for _ in range(W)], g=col(lambda w, j: round((-j if down[w] else 0) + rng.uniform(-1, 1), 2), Y), mo=col(lambda w, j: rng.choice((0, 2, 3, 5)), Y), se=col(lambda w, j: rng.choice((0, 2, 3)), Y), dr=col(lambda w, j: rng.choice((1, 2, 3)), Y),
        rabi=col(lambda w, j: rng.choice((0, 3, 1.5, 9)), Y), whole=col(lambda w, j: rng.choice((10, 12, 0)) if not down[w] else 30 - j, Y), ba=col(lambda w, j: rng.choice((10, 15, 30)), 1), sc=col(lambda w, j: rng.choice((15, 15.01, 30)), 1), ci=col(lambda w, j: rng.choice((30, 30.01)), 1), tr=col(lambda w, j: rng.choice((50, 50.01)), 1), mine=[rng.random() < .3 for _ in range(W)],
        lists=[[rng.randint(1, 3 * W) for _ in range(rng.randint(0, 3 if not many else 40))] for _ in range(W)], sc_=[b(rng.choice((17, 17.01, 5, 60))) for _ in range(3 * W)], st_=[b(rng.choice((33, 33.01, 5, 60))) for _ in range(3 * W)], work=col(lambda w, j: rng.choice((0, 25, 33, 50)), 3))
def write(m, W, Y):
    book.clear(); i = [f'u{w}' for w in range(W)]; yr = lambda n, c: {f'{n}{2017 + j}': [r[j] for r in m[c]] for j in range(len(m[c][0]))}; F = lambda **k: pd.DataFrame(k)
    book.update(croppingIntensity_annual=F(UID=i), soge_vector=F(UID=i, class_name=[c or nan for c in m['cls']]), hydrological_annual=F(UID=i, **yr('G_in_mm_', 'g')), croppingDrought_kharif=F(UID=i, **yr('Moderate_in_weeks_', 'mo'), **yr('Severe_in_weeks_', 'se'), **yr('drysp_unit_4_weeks_', 'dr')), surfaceWaterBodies_annual=F(UID=i, **yr('total_area_in_ha_', 'whole'), **yr('rabi_area_in_ha_', 'rabi')),
        change_detection_degradation=F(UID=i, farm_to_barren_area_in_ha=[r[0] for r in m['ba']], farm_to_scrub_land_area_in_ha=[r[0] for r in m['sc']]), change_detection_cropintensity=F(UID=i, total_change_crop_intensity_area_in_ha=[r[0] for r in m['ci']]), change_detection_deforestation=F(UID=i, total_deforestation_area_in_ha=[r[0] for r in m['tr']]), mining=F(UID=[u for u, k in zip(i, m['mine']) if k]),
        mws_intersect_villages=pd.DataFrame({'MWS UID': i, 'Village IDs': [str(l) for l in m['lists']]}), social_economic_indicator=F(village_id=list(range(1, 3 * W + 1)), SC_percent=m['sc_'], ST_percent=m['st_'], total_population=[1] * 3 * W), nrega_annual=pd.DataFrame({'mws_id': i} | {f'{k}_count_{2017 + j}': [r[j] if k == 'Plantations' else 0 for r in m['work']] for k in K for j in range(3)}))
c1 = lambda v: ('M', 4) if v is None or v != v else R.known(R.R(Q(repr(float(v))) * MILL)); cc = lambda rows: [[c1(v) for v in r] for r in rows]
def ask(m, W, unknown='fails'):
    cols = [cc(m[k]) for k in ('g', 'mo', 'se', 'dr', 'rabi', 'whole', 'ba', 'sc', 'ci', 'tr')] + [[[R.known(1) if k else R.gone(2)] for k in m['mine']], cc(m['work'])]
    val = lambda k: [(i + 1, c1(v)[0]) for i, v in enumerate(m[k])]
    return R.engine(W, cols, [[R.gone(4) if t is None else R.known(t) for t in m['cls']]], [(w + 1, l) for w, l in enumerate(m['lists'])], [val('sc_'), val('st_')], FIG, TAB, unknown)
def beside(times, blank, many=False, sizes=(1, 8)):
    n = bad = held = blankclass = nobody = 0
    for _ in range(times):
        W, Y = rng.randint(*sizes), rng.randint(5, 8); m = made(W, Y, blank, many); write(m, W, Y); c = eng('S', 'D', 'b'); r = ask(m, W); keys = c['pattern_display_mapping']
        for w in range(W):
            for i, k in enumerate(ORDER[:6]):
                x = r['states'][w][i] == (1, 0); y = k in c['mws_active_patterns'][f'u{w}']; n += 1; held += x
                if x != y: blankclass += i == 0 and m['cls'][w] is None; bad += not (i == 0 and m['cls'][w] is None)
            n += 1; bad += r['intensity'][w][0] != c['intensity'][f'u{w}'] and m['cls'][w] is not None
        for i, k in enumerate(ORDER):
            x = r['patterns'][i][0] > 0; n += 1; empty = k == 'nrega' and not any(m['lists'][w] for w in range(W) if r['states'][w][7] == (1, 0)); nobody += x and empty; bad += x != (k in keys) and not (i == 0 and None in m['cls']) and not empty
    return n, 'figures,', held, 'patterns hold, differ', bad, '; blank class of extraction, held only in the code:', blankclass, '; few works, but in watersheds without a village, listed only by the rule:', nobody
print('nothing blank:', *beside(300, 0)); print('a tenth blank:', *beside(300, .1)); print('most blank, 60 to 90 watersheds, long lists:', *beside(6, .7, True, (60, 90)))
m = made(3, 6, 0, False); write(m, 3, 6); m['g'] = [[-1.0 * j for j in range(6)]] * 3; m['cls'] = ['Critical'] * 3; write(m, 3, 6); a = eng('S', 'D', 'b')['active_patterns']; del book['hydrological_annual']; b = eng('S', 'D', 'b')['active_patterns']; print('without the sheet of the water balance:', set(a) - set(b), 'is no longer listed, and nothing is said of it')

print('== 335: buffer(0) beside the edges of the repaired shape, `side`')
bad = n = wrong = 0; asked = 0
for _ in range(400):
    c = [(rng.randint(0, 6), rng.randint(0, 6)) for _ in range(rng.randint(4, 8))]; g = Polygon(c)
    if g.is_valid: continue
    f = pull('computing/local_compute_helper.py', ['validate_geometry'])['validate_geometry'](gpd.GeoDataFrame(geometry=[g])); code = f.geometry.iloc[0] if len(f) else Polygon()
    o = [[[(x * D, y * D) for x, y in c]]]; E = R.repair([o], 'side')['edges'][0]; mine = Polygon()
    for r in R.rings(E): mine = mine.symmetric_difference(Polygon([(float(x / D), float(y / D)) for x, y in r]))
    n += 1; bad += mine.symmetric_difference(code).area > 1e-9
    for k in ('odd', 'round', 'side'):
        E = R.repair([o], k)['edges'][0]; f = R.shapes.regions(o)[k]; ends = [p for x in E for p in x]; wrong += any(E.count(x) > 1 for x in E) or any(ends.count(p) % 2 for p in ends) or R.Q(sum(a[0] * b[1] - b[0] * a[1] for a, b in E)) != 2 * sum(a for a, t in R.shapes.pieces([r for q in o for r in q]) if f(t))
        for _ in range(20): p = (rng.randint(0, 6 * 10**6) * 10**9 + 7, rng.randint(0, 6 * 10**6) * 10**9 + 11); asked += 1; wrong += (sum((a[1] > p[1]) != (b[1] > p[1]) and a[0] + Q(p[1] - a[1]) * (b[0] - a[0]) / (b[1] - a[1]) > p[0] for a, b in E) % 2 == 1) != bool(f(tuple(R.shapes.turns(r, p) for q in o for r in q)))
print(n, 'made-up shapes that are not valid, another set of points than buffer(0) in', bad, ';', asked, 'points asked of the edges for all three, and their area, corners and ends: wrong', wrong)
s = [f for f in json.load(open(ROOT / 'native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features'] if not shape(f['geometry']).is_valid]
for f in s:
    o = outline(shape(f['geometry'])); e = {k: R.repair([o], k)['edges'][0] for k in ('odd', 'round', 'side')}; print('published water body', f['properties'].get('UID'), 'corners', len(R.corners(o)), 'edges', {k: len(v) for k, v in e.items()}, 'rings', len(R.rings(e['odd'])), 'corners that are no whole units', len({p for x in e['odd'] for p in x if any(Q(v).denominator > 1 for v in p)}))

print('== 309: the watersheds of Chintamani')
W = json.load(open(ROOT / 'native/build/india/watersheds.json'))['features']; ks = []; long = []; steps = flat = 0; multi = sum(len(outline(shape(f['geometry']))) > 1 for f in W); holes = sum(len(p) > 1 for f in W for p in outline(shape(f['geometry'])))
import pyproj; from shapely.ops import transform
merc = pyproj.Transformer.from_crs(4326, 3857, always_xy=True).transform; geod = pyproj.Geod(ellps='WGS84'); off = []
for f in W:
    g = shape(f['geometry']); o = outline(g); a = round(float(f['properties']['area_in_ha']), 2); r = R.compact(o, R.R(Q(repr(a)) * 10**8), 'stored'); e = [(p, q) for u in o for ring in u for p, q in zip(ring, ring[1:] + ring[:1])]
    P = transform(merc, g).length / 1000; code = round(P / (.2 * math.sqrt(math.pi * a)), 2); ks.append((r['k'][0], round(100 * code))); off.append(abs(r['perimeter'] / 1000 / sum(geod.line_length(*q.xy) for p in getattr(g, 'geoms', [g]) for q in (p.exterior, *p.interiors)) - 1)); flat += sum(min(abs(p[0] - q[0]), abs(p[1] - q[1])) <= D // 10**8 for p, q in e); steps += len(e)
print(len(W), 'watersheds,', multi, 'in several parts,', holes, 'with a hole;', flat, 'of', steps, 'edges go due north or east to 10^-8 degree; compactness by the rule', min(k for k, _ in ks), 'to', max(k for k, _ in ks), 'median', sorted(k for k, _ in ks)[len(ks) // 2], '; that of the code is larger by', min(c - k for k, c in ks), 'to', max(c - k for k, c in ks), '; perimeter beside the ellipsoid', f'{max(off):.1e}')
V = [shape(f['geometry']) for f in W]; u, v = unary_union([g.buffer(.005) for g in V]), unary_union(V); print('296: with the margin of the code the tehsil is', u.geom_type, 'and', f'{100 * (u.area / v.area - 1):.1f}% larger; without it', len(v.geoms), 'pieces')
