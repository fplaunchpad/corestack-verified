"""rule.py beside CoRE Stack's own functions, on made-up sheets with random figures. usage: .tools/venv/bin/python compare.py SCRATCH"""
import contextlib, importlib, io, logging, os, random, sys, warnings
from fractions import Fraction as Q
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
H = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(H + '/../../../../..')
sys.path[:0] = [H, ROOT + '/native/build/pipelines/B-scout']
import harness, pandas as pd, pymannkendall as mk
from rule import *
from examples import TABLE
OUT = sys.argv[1].rstrip('/') + '/'; os.makedirs(OUT + 'S/D', exist_ok=True)
U, I, G = harness.load(OUT); harness.stub('environ'); T = importlib.import_module('dpr.gen_tehsil_report'); T.DATA_DIR_TEMP = OUT
logging.disable(logging.CRITICAL)
g = random.Random(2); nan = float('nan'); YEARS = range(2017, 2025); n = 0
def book(**sheets):
    global n; n += 1
    with pd.ExcelWriter(OUT + f'S/D/d_r{n}.xlsx', engine='openpyxl') as w:
        for k, v in sheets.items(): pd.DataFrame(v).to_excel(w, sheet_name=k, index=False)
    return 'S', 'D', f'r{n}'
def quiet(f, *a):
    with contextlib.redirect_stdout(io.StringIO()): return f(*a)
hole = lambda x, p=.03: nan if g.random() < p else x
c = lambda x: gone(4) if x != x else known(x)
N = 300; ids = [f'1_{i}' for i in range(N)]
lean = lambda: (lambda s: [g.randrange(0, 60) + s * i for i in range(8)])(g.choice((-15, -4, 0, 4)))
rows = dict(cls=[g.choice(('Safe', 'Critical', 'Over Exploited', 'Safe')) for _ in ids], G=[[hole(x) for x in lean()] for _ in ids], mod=[[hole(g.randrange(7)) for _ in YEARS] for _ in ids], sev=[[g.randrange(4) for _ in YEARS] for _ in ids],
            dry=[[hole(g.randrange(5)) for _ in YEARS] for _ in ids], tot=[[hole(max(0, x + 100)) for x in lean()] for _ in ids], deg=[[hole(g.choice((0, 14, 15, 16, 40))) for _ in range(2)] for _ in ids], inten=[hole(g.choice((29, 30, 31, 60))) for _ in ids], fell=[hole(g.choice((49, 50, 51, 90))) for _ in ids])
rows['rabi'] = [[hole(int(x * g.choice((0.1, .2, .3, .5)))) if x == x else 3 for x in r] for r in rows['tot']]
mines = set(g.sample(ids, 40)); col = lambda p, v: {f'{p}{y}': x for y, x in zip(YEARS, v)}
b = book(croppingIntensity_annual=[dict(UID=u, sum_area_in_ha=1) for u in ids], soge_vector=[dict(UID=u, class_name=x) for u, x in zip(ids, rows['cls'])], hydrological_annual=[dict({'UID': u}, **col('G_in_mm_', x)) for u, x in zip(ids, rows['G'])],
         croppingDrought_kharif=[dict({'UID': u}, **col('Moderate_in_weeks_', a), **col('Severe_in_weeks_', s), **col('drysp_unit_4_weeks_', d)) for u, a, s, d in zip(ids, rows['mod'], rows['sev'], rows['dry'])],
         surfaceWaterBodies_annual=[dict({'UID': u}, **col('total_area_in_ha_', a), **col('rabi_area_in_ha_', s)) for u, a, s in zip(ids, rows['tot'], rows['rabi'])],
         change_detection_degradation=[dict(UID=u, farm_to_barren_area_in_ha=x[0], farm_to_scrub_land_area_in_ha=x[1]) for u, x in zip(ids, rows['deg'])], change_detection_cropintensity=[dict(UID=u, total_change_crop_intensity_area_in_ha=x) for u, x in zip(ids, rows['inten'])],
         change_detection_deforestation=[dict(UID=u, total_deforestation_area_in_ha=x) for u, x in zip(ids, rows['fell'])], mining=[dict(UID=u) for u in mines])
def trend(v):
    v = [x for x in v if x == x]; return known({'increasing': 1, 'decreasing': -1, 'no trend': 0}[mk.original_test(v).trend]) if len(v) >= 3 else gone(5)
def mean(v): v = [x for x in v if x == x]; return known(Q(sum(v), len(v))) if v else gone(4)
facts = []
for i, u in enumerate(ids):
    share = [Q(int(r), int(t)) for r, t in zip(rows['rabi'][i], rows['tot'][i]) if r == r and t == t and t > 0]
    facts.append([known(0 if rows['cls'][i] == 'Safe' else 2), trend(rows['G'][i]), vote([c(a + s) for a, s in zip(rows['mod'][i], rows['sev'][i])], '>=', 5, (0, 1), 'at_least', 'skip')['c'], mean(rows['dry'][i]),
                  known(sum(share) / len(share)) if share else gone(5), trend(rows['tot'][i]), parts([c(x) for x in rows['deg'][i]], 1, '>', 30)['sum'], c(rows['inten'][i]), c(rows['fell'][i]), known(int(u in mines)), [], [], known(100)])
got = quiet(T.get_pattern_intensity, *b); mine = patterns(TABLE, facts, 'fails'); names = ['groundwater_stress', 'high_drought_incidence', 'high_irrigation_risk', 'low_yield', 'forest_degradation', 'mining_presence']
diff = [u for i, u in enumerate(ids) if got['intensity'][u] != mine[i][2] or sorted(got['mws_active_patterns'][u]) != sorted(k for k, s in zip(names, mine[i][0]) if s == (1, 0))]
print('patterns of', N, 'watersheds, `fails`: different', len(diff), ' how many meet each', {k: sum(r[0][j] == (1, 0) for r in mine) for j, k in enumerate(names)}, ' unknown with `open`', sum(r[3] for r in patterns(TABLE, facts, 'open')))

d = 0
for _ in range(60):
    p = [[g.randrange(1, 40) for _ in range(5)] for _ in range(3)]
    b = book(terrain=[dict(UID=f'1_{i}', area_in_ha=1000, plain_area_percent=r[0], ridge_area_percent=r[1], slopy_area_percent=r[2], valley_area_percent=r[3], hill_slope_area_percent=r[4], terrain_description='Mostly Plains') for i, r in enumerate(p)])
    a = quiet(G.get_terrain_data, *b, '1_0')[3]; f = mix([x * 9999 for x in p[0]], [sum(r[k] for r in p) * 3333 for k in range(5)], 'distance', 100)[0][0]
    d += ('differs' in a) != bool(f)
print('terrain mix, 60 cases: different', d)

d = 0
for _ in range(40):
    names = ['single_kharif_cropped_area_in_ha_', 'doubly_cropped_area_in_ha_', 'triply_cropped_area_in_ha_', 'single_non_kharif_cropped_area_in_ha_']
    t = [[[0 if g.random() < .5 else g.randrange(1, 90) for _ in range(4)] for _ in names] for _ in range(2)]
    b = book(croppingIntensity_annual=[dict({'UID': f'1_{i}'}, **{f'{k}{2021 + y}': r[j][y] for j, k in enumerate(names) for y in range(4)}) for i, r in enumerate(t)])
    a = quiet(G.get_cropping_water_hydro_data, *b, '1_0'); s = [v for v, _ in latest(t, 1, [[1, 2, 3], [4, 2, 3], [3]], 'nonzero', 'own')[1]]
    if any(all(all(r[j][y] == 0 for r in t) for y in range(4)) for j in range(4)): continue
    d += [float(a[k]) for k in ('crop_kharif', 'crop_rabi', 'crop_zaid')] != s
print('latest year, 40 cases: different', d)

d = 0
for _ in range(60):
    w = [(g.randrange(5), g.randrange(4)) for _ in YEARS]; x = [g.randrange(1000, 2500) for _ in YEARS]
    b = book(croppingIntensity_annual=[dict({'UID': '1_0', 'sum_area_in_ha': 1}, **col('cropping_intensity_unit_less_', [v / 1000 for v in x]))], croppingDrought_kharif=[dict({'UID': '1_0'}, **col('Moderate_in_weeks_', [v[0] for v in w]), **col('Severe_in_weeks_', [v[1] for v in w]))])
    a = quiet(G.get_cropping_intensity, *b, '1_0')[1]; r = years([(p, q, v, 0) for (p, q), v in zip(w, x)], 5, 'at_least', 'strict', 200, 'sums', 'percent')
    d += bool(a) != (r['flag'][0] == 1)
print('cropping intensity in drought years, 60 cases: different', d)
