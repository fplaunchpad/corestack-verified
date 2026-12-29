"""beside_code.py REPO COUNT: the functions of CoRE Stack at 800ff992 on made-up sheets, run in memory, beside own.py. Exact figures against text with two decimals."""
import sys, subprocess, ast, random, re, logging, math, warnings
sys.path.insert(0, __file__.rsplit('/', 1)[0]); warnings.filterwarnings('ignore')
import numpy as np, pandas as pd, pymannkendall as mk, own
from collections import *
src = subprocess.run(['git', '-C', sys.argv[1], 'show', '800ff992:dpr/gen_mws_report.py'], capture_output=True, text=True, check=True).stdout
want = {'get_surface_Water_bodies_data', 'get_terrain_data', 'extract_years', 'get_rainfall_type'}
code = ast.Module([n for n in ast.parse(src).body if isinstance(n, ast.FunctionDef) and n.name in want], [])
import scipy.spatial.distance as sd
sheets = {}
class Log:
    def info(self, *a): last.append(a)
last = []
ns = dict(pd=pd, np=np, mk=mk, re=re, DATA_DIR_TEMP='', logger=Log(), read_excel_sheet=lambda p, s: sheets[s].copy(), get_mws_area_from_cropping_sheet=lambda *a: AREA, get_waterbody_stats=lambda *a: (1, 0, 0), jensenshannon=sd.jensenshannon, defaultdict=defaultdict,
          _get_excel_file=lambda p: type('X', (), {'sheet_names': list(sheets)})())
class PD:  # pd.ExcelFile gives the names of the sheets
    def __getattr__(self, n): return (lambda p: type('X', (), {'sheet_names': list(sheets)})()) if n == 'ExcelFile' else getattr(pd, n)
ns['pd'] = PD(); exec(compile(code, 'code', 'exec'), ns)
nan = float('nan'); r = random.Random(3); n = int(sys.argv[2]); c = Counter(); bad = 0
def cell(v): return (None, 4) if v != v else (v, 0)
def near(text, exact, scale=10**4): return abs(float(text)-exact/scale) < 0.0051
for t in range(n):
    Y = r.randint(3, 8); W = 1; slope = r.choice([0, 0, 2, -2]); AREA = r.randint(1, 500)
    k = [max(0, 30+slope*y*3+r.randint(-3, 3)) if r.random() < .93 else 0 for y in range(Y)]; b = [r.randint(0, 40) for _ in k]; z = [r.randint(0, 9) for _ in k]; a = [x+r.randint(0, 9) for x in k]; mo = [r.randint(0, 4) for _ in k]; se = [r.randint(0, 3) for _ in k]
    yr = [f'{2017+i}-{2018+i}' for i in range(Y)]; row = {'UID': 'x'}
    for nme, v in (('total', a), ('kharif', k), ('rabi', b), ('zaid', z)): row |= {f'{nme}_area_in_ha_{q}': float(x) for q, x in zip(yr, v)}
    dr = {'UID': 'x'}; [dr.update({f'Mild_in_weeks_{2017+i}': 0, f'Moderate_in_weeks_{2017+i}': mo[i], f'Severe_in_weeks_{2017+i}': se[i]}) for i in range(Y)]
    sheets.clear(); sheets.update(surfaceWaterBodies_annual=pd.DataFrame([row]), croppingDrought_kharif=pd.DataFrame([dr]), mws_intersect_swb=pd.DataFrame([{'UID': 'x'}]))
    got = ns['get_surface_Water_bodies_data']('a', 'b', 'c', 'x'); assert got[1] != '-', got
    s = [[cell(AREA)]+[cell(x) for q in zip(k, b, z, a, mo, se) for x in q]]
    ours = lambda on: own.e306(1, Y, [1, 1, 1, 5, 0, on, 384145882], s)
    o = ours(2); ok = near(re.search(r'covering about ([\d.]+)%', got[0])[1], o[4]) and near(re.search(r'span a total area of ([\d.]+)', got[0])[1], o[2], 1)
    m = re.search(r'Rabi season is ([\d.]+)%, while during the Zaid season, it is ([\d.]+)%', got[4]); ok &= near(m[1], o[6]) and near(m[2], o[8])
    # out: 0 year cell2 share2 rabi2 zaid2 | drought share2 n area2 | other share2 n area2 | harder2 | trend2
    d, dn, da, ot, on_, oa = o[10:12], o[12], o[13:15], o[15:17], o[17], o[18:20]; trend = o[22]; rise = trend == 1
    x = re.search(r'In non-drought years.*? (?:decreases by|typically decreases by) (-?[\d.]+)%', got[3]); ok &= (x is None) == (ot[0] is None) and (x is None or near(x[1], ot[0]))
    x = re.search(r'reduction is (.*?) (-?[\d.]+)(%| hectares)', got[3]); ok &= (x is None) == (d[0] is None)
    if x:
        ok &= (x[3] == ' hectares') == rise; val = da[0]*dn if rise else d[0]; c['hectares' if rise else 'percent'] += 1
        ok &= abs(float(x[2])-own.F(sum(p-q for p, q, u, v in zip(k, b, mo, se) if u+v >= 5))) < .01 if rise else near(x[2], d[0])
        word = 1 if 'higher' in x[1] else -1 if 'lower' in x[1] else 0
        if ot[0] is None: ok &= word == 1; c['others without a fall: higher'] += 1
        else:
            h = ours(0)[20]
            if not rise: ok &= word == h or abs(own.F(d[0])-ot[0]) < 2
            elif word != ours(1)[20]: c['rise: another word than by years'] += 1
            c[f'word {word}'] += 1
    if not ok: bad += 1; print('306', got, o) if bad < 3 else None
print('306', bad, 'of', n, dict(c))
NAMES = ['Broad Sloppy and Hilly', 'Mostly Plains', 'Mostly Hills and Valleys', 'Broad Plains and Slopes']; bad = 0; c = Counter()
for t in range(n):
    cl = r.choice([0, 1, 2, 3, 3, None]); P = lambda: r.choice([0, 5, 9.99, 10, 10.01, 14.99, 15, 15.01, 3.33, r.randint(0, 900)/100, nan if r.random() < .3 else 1.0])
    tr, sh, kh, nk, d3, t3 = [P() for _ in range(6)]; onslope, onplain = r.random() < .8, r.random() < .8
    ter = {'UID': 'x', 'area_in_ha': 700.0, 'hill_slope_area_percent': 10., 'plain_area_percent': 50., 'ridge_area_percent': 10., 'slopy_area_percent': 20., 'valley_area_percent': 10., 'terrain_cluster_id': cl, 'terrain_description': NAMES[cl] if cl is not None else None}
    use = lambda on, tr, sh: [{'UID': 'x' if on else 'y', 'area_in_ha': 700.0, 'forests_area_percent': tr, 'shrub_scrubs_area_percent': sh, 'barren_area_percent': 1., 'single_kharif_area_percent': kh, 'single_non_kharif_area_percent': nk, 'double_cropping_area_percent': d3, 'triple_cropping_area_percent': t3}]
    sheets.clear(); sheets.update(terrain=pd.DataFrame([ter]), terrain_lulc_slope=pd.DataFrame(use(onslope, tr, sh)), terrain_lulc_plain=pd.DataFrame(use(onplain, 1., 1.))); last.clear()
    got = ns['get_terrain_data']('a', 'b', 'c', 'x'); assert got and not last, last
    g = lambda v, on: (None, 2) if not on else (None, 4) if v != v else (round(v*10**4), 0)
    o = own.e300(1, 0, [150000, 100000, 150000, 0], [[g(tr, onslope), g(sh, onslope), g(kh, onplain), g(nk, onplain), g(d3, onplain), g(t3, onplain), (None, 4) if cl is None else (cl, 0)]])
    text = got[0]; w = ['Forested areas' in text, 'sparsely vegetated' in text, 'checkdams' in text]
    for i in range(3):
        exp = o[1+2*i]
        if exp is None:  # by the rule's own words on the code
            known = i < 2 or o[7] is not None; exp = 0 if i < 2 or not known else int(o[7] > 150000)
        if w[i] != bool(exp):
            if i == 2 and o[7] == 150000: c['15 percent by floating point'] += 1
            else: bad += 1; print('300', i, o, text[-300:]) if bad < 3 else None
        c[f'{i} {int(w[i])}'] += 1
print('300', bad, 'of', n, dict(c)); f = ns['get_rainfall_type']; L = ['Semi-arid', 'Arid', 'Moderate', 'High', 'Very high']
print('297', [v for v in [*range(-5, 2000), 739.5, 959.99, 1199.999, 1619.9] if L.index(f(v)) != own.e297(1, 1, [1, 74000000, 96000000, 120000000, 162000000], [[(round(v*10**5), 0)]])[1]], f(nan))
