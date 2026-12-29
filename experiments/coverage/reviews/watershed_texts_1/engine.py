"""CoRE Stack's own get_pattern_intensity on made-up sheets beside the program: engine.py PROGRAM (needs pandas). Nothing of its text is copied: it is read and run."""
import os
import ast, json, random, subprocess, sys, types, pathlib, logging, math, collections
from fractions import Fraction as F
import pandas as pd
O = pathlib.Path(__file__).resolve().parent; C = pathlib.Path(os.environ['REPO']+'/.tools/core-stack-backend/dpr'); random.seed(3)
def mk_trend(v):
    v = [float(x) for x in v]; n = len(v); s = sum((v[j] > v[i])-(v[j] < v[i]) for i in range(n) for j in range(i+1, n)); t = collections.Counter(v); var = (n*(n-1)*(2*n+5)-sum(k*(k-1)*(2*k+5) for k in t.values()))/18
    z = 0 if s == 0 else (abs(s)-1)/math.sqrt(var); return 'no trend' if z <= 1.959964 else 'increasing' if s > 0 else 'decreasing'
src = ast.parse((C/'gen_tehsil_report.py').read_text()); fs = [n for n in src.body if isinstance(n, ast.FunctionDef) and n.name == 'get_pattern_intensity']
Y = [f'{y}' for y in range(2017, 2025)]; U = [f'1_{i}' for i in range(400)]; R = random.choice; S = {}
def sheet(cols): return pd.DataFrame({'UID': U, **cols})
nan = float('nan'); gap = lambda v, p=.1: nan if random.random() < p else v
S['croppingIntensity_annual'] = sheet({}); S['soge_vector'] = sheet({'class_name': [R(['Safe', 'Semi-Critical', 'Critical', 'Over-exploited', 'Not Assessed']) for _ in U]})
sl = {u: R([-9, -3, 0, 5]) for u in U}; S['hydrological_annual'] = sheet({f'G_in_mm_{y}': [sl[u]*i+random.randint(-9, 9) for u in U] for i, y in enumerate(Y)})
S['croppingDrought_kharif'] = sheet({**{f'Moderate_in_weeks_{y}': [gap(R([0, 1, 2, 3])) for _ in U] for y in Y}, **{f'Severe_in_weeks_{y}': [gap(R([0, 1, 2])) for _ in U] for y in Y}, **{f'drysp_unit_4_weeks_{y}': [gap(R([0, 1, 2, 3, 4])) for _ in U] for y in Y}})
base = {u: R([4, 8, 40]) for u in U}; tr = {u: R([-1, 0, 1]) for u in U}; tot = {(u, y): R([0, 1])*0 if random.random() < .05 else base[u]*8+tr[u]*base[u]*i+R([0, 1, 2]) for u in U for i, y in enumerate(Y)}; rab = {k: v*R([1, 2, 3, 4])/8 for k, v in tot.items()}
S['surfaceWaterBodies_annual'] = sheet({**{f'total_area_in_ha_{y}': [tot[u, y] for u in U] for y in Y}, **{f'rabi_area_in_ha_{y}': [rab[u, y] for u in U] for y in Y}})
S['change_detection_degradation'] = sheet({'farm_to_barren_area_in_ha': [gap(R([0, 10, 15, 15.25])) for _ in U], 'farm_to_scrub_land_area_in_ha': [gap(R([0, 15, 20])) for _ in U]})
S['change_detection_cropintensity'] = sheet({'total_change_crop_intensity_area_in_ha': [gap(R([29.75, 30, 30.25, 99])) for _ in U]})
S['change_detection_deforestation'] = sheet({'total_deforestation_area_in_ha': [gap(R([49.75, 50, 50.25])) for _ in U]})
S['mining'] = pd.DataFrame({'UID': random.sample(U, 90)})
V = {i: (gap(R([10, 17, 17.5, 30])), gap(R([10, 33, 33.5]))) for i in range(300)}; I = {u: random.sample(sorted(V), R([1, 1, 2, 3])) for u in U}
S['mws_intersect_villages'] = pd.DataFrame({'MWS UID': U, 'Village IDs': [str(I[u]) for u in U]}); S['social_economic_indicator'] = pd.DataFrame({'village_id': list(V), 'SC_percent': [v[0] for v in V.values()], 'ST_percent': [v[1] for v in V.values()], 'total_population': [100]*len(V)})
names = ["Soil and water conservation_count_", "Land restoration_count_", "Plantations_count_", "Irrigation on farms_count_", "Other farm works_count_", "Off-farm livelihood assets_count_", "Community assets_count_"]
S['nrega_annual'] = pd.DataFrame({'mws_id': U, **{n+'2020': [R([10, 14, 15, 16]) for _ in U] for n in names}})
env = {'pd': pd, 'json': json, 'DATA_DIR_TEMP': '', 'load_block_patterns': lambda: json.load(open(C/'utils/block_patterns.json')), 'read_sheet': lambda f, s: S[s], 'mk': types.SimpleNamespace(original_test=lambda v: types.SimpleNamespace(trend=mk_trend(v))), 'logger': logging.getLogger('x'), 'print': lambda *a: None}
exec(compile(ast.Module(fs, []), 'code', 'exec'), env); got = env['get_pattern_intensity']('a', 'b', 'c')
def row(s, u): d = S[s]; return d[d['UID' if 'UID' in d else 'mws_id'] == u].iloc[0]
one = lambda v: 'M M 4' if v != v else (lambda f: f'{f.numerator} {f.denominator} 0')(F(v)); ls = []
for u in U:
    d = row('croppingDrought_kharif', u); w = [(d[f'Moderate_in_weeks_{y}'], d[f'Severe_in_weeks_{y}']) for y in Y]; dry = [F(d[f'drysp_unit_4_weeks_{y}']) for y in Y if d[f'drysp_unit_4_weeks_{y}'] == d[f'drysp_unit_4_weeks_{y}']]
    sh = [F(rab[u, y])/F(tot[u, y]) for y in Y if tot[u, y] > 0]; t = lambda v: {'decreasing': -1, 'no trend': 0, 'increasing': 1}[mk_trend(v)]; g = row('change_detection_degradation', u); ha = lambda v: one(v*10**8)
    lst = lambda k: f'1 {len(I[u])} ' + ' '.join(one(V[i][k]) for i in I[u]); n = row('nrega_annual', u)
    ls.append('120 1 1 ' + ' '.join([one(['Safe', 'Semi-Critical', 'Critical', 'Over-exploited', 'Not Assessed'].index(row('soge_vector', u)['class_name'])), one(t([row('hydrological_annual', u)[f'G_in_mm_{y}'] for y in Y])),
        one(sum(a+b >= 5 for a, b in w)), one(sum(dry)/len(dry)) if dry else 'M M 4', one(sum(sh)/len(sh)) if sh else 'M M 5', one(t([tot[u, y] for y in Y])), ha(g['farm_to_barren_area_in_ha']+g['farm_to_scrub_land_area_in_ha']), ha(row('change_detection_cropintensity', u)['total_change_crop_intensity_area_in_ha']), ha(row('change_detection_deforestation', u)['total_deforestation_area_in_ha']), one(int(u in set(S['mining']['UID']))), lst(0), lst(1), one(sum(n[k+'2020'] for k in names))]))
(O/'tmp/e.in').write_text('\n'.join(ls)+'\n'); subprocess.run([sys.argv[1], O/'tmp/e.in', O/'tmp/e.out'], check=True, capture_output=True); ans = [l.split() for l in (O/'tmp/e.out').read_text().splitlines()]
N = ['groundwater_stress', 'high_drought_incidence', 'high_irrigation_risk', 'low_yield', 'forest_degradation', 'mining_presence', 'caste', 'nrega']
def find(o):
    if isinstance(o, dict): 
        if '1_0' in o: yield o
        for v in o.values(): yield from find(v)
    elif isinstance(o, (list, tuple)):
        for v in o: yield from find(v)
ds = list(find(got)); print(type(got), 'tables by watershed', [type(d['1_0']).__name__ for d in ds]); inten = next(d for d in ds if isinstance(d['1_0'], int)); act = next((d for d in ds if isinstance(d['1_0'], list)), None)
print('intensity differs', sum(int(a[25]) != inten[u] for a, u in zip(ans, U)), 'of', len(U), 'values', sorted(collections.Counter(inten.values()).items()))
if act: print({n: (sum((a[1+3*i] == '1') != (n in act[u]) for a, u in zip(ans, U)), sum(n in act[u] for u in U)) for i, n in enumerate(N[:6])})
print('villages patterns said by the code', [x for x in got if not isinstance(x, dict)] if isinstance(got, tuple) else {k: v for k, v in got.items() if not isinstance(v, dict)}, 'ours hold', [sum(a[1+3*i] == '1' for a in ans) for i in (6, 7)])
