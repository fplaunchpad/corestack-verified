"""Sections 6, 8, 9, 10 and 12 on the published layers of Chintamani. real2.py PROGRAM"""
import os
import json, sys, math, subprocess, pathlib, collections, re
from fractions import Fraction as F
from statistics import median, mean
B = pathlib.Path(os.environ['REPO']+'/native/build'); O = pathlib.Path(__file__).resolve().parent; RUN = sys.argv[1]
def layer(p): return json.load(open(B/p))['features']
def props(p): return {f['properties']['uid']: f['properties'] for f in layer(p)}
def ask(lines):
    (O/'tmp/r2.in').write_text('\n'.join(lines) + '\n'); subprocess.run([RUN, O/'tmp/r2.in', O/'tmp/r2.out'], check=True, capture_output=True)
    return [l.split() for l in (O/'tmp/r2.out').read_text().splitlines()]
def mk(v):
    """Mann-Kendall with ties, two sided, 5 percent: -1, 0, 1, or None below five values."""
    n = len(v)
    if n < 5: return None
    s = sum((v[j] > v[i]) - (v[j] < v[i]) for i in range(n) for j in range(i+1, n)); t = collections.Counter(v)
    var = (n*(n-1)*(2*n+5) - sum(k*(k-1)*(2*k+5) for k in t.values()))/18
    if s == 0 or var == 0: return 0
    z = (abs(s)-1)/math.sqrt(var); return 0 if z <= 1.959964 else (1 if s > 0 else -1)
Y = range(2017, 2026); G = props('pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'); DR = props('pipelines/B/drought.chik_ballapur_chintamani_drought.json'); CI = props('pipelines/B/crop_intensity.chik_ballapur_chintamani_intensity.json')
W = sorted(G); cl = props('terrain-scout/published/cluster.json'); area = {u: cl[u]['area_in_ha'] for u in W}
# 6 water bodies
sw = [f['properties'] for f in layer('pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json')]
yrs = sorted(re.match(r'area_(\d\d-\d\d)$', k)[1] for k in sw[0] if re.match(r'area_\d\d-\d\d$', k)); by = collections.defaultdict(list)
for p in sw:
    for u in re.findall(r'\d+_\d+', str(p['mws_uid_list'])): by[u].append(p)
print('bodies', len(sw), 'years', yrs, 'in two or more watersheds', sum(len(re.findall(r'\d+_\d+', str(p['mws_uid_list']))) > 1 for p in sw), 'largest ten in how many', [len(re.findall(r'\d+_\d+', str(p['mws_uid_list']))) for p in sorted(sw, key=lambda p: -p['area_ored'])[:10]])
lines = [f"6 {10**8} 5 1 {len(by[u])} " + ' '.join(f"{round(p['area_ored']*10**8)} 0" for p in by[u]) for u in W if by[u]]
a = ask(lines); print('watersheds with bodies', len(a), 'without', 114-len(a), 'fewer than five of 1 ha', sum(int(x[3]) < 5 for x in a), 'cut', sum(x[7] == '1' for x in a))
big = [p for p in sw if p['area_ored'] > 5]; trend = {p['wb_id']: mk([p[f'area_{y}'] for y in yrs]) for p in sw}; print('above 5 ha', len(big), 'falls', sum(trend[p['wb_id']] == -1 for p in big), 'rises', sum(trend[p['wb_id']] == 1 for p in big), 'all: falls', sum(v == -1 for v in trend.values()), 'watersheds with 1 or 2 bodies above 5 ha', sum(1 <= sum(p['area_ored'] > 5 for p in by[u]) <= 2 for u in W))
# 8 change of land cover
Dg = props('change-data/published/Degradation.json'); Df = props('change-data/published/Deforestation.json'); Sh = props('change-data/published/ShrubChange.json'); Ur = props('change-data/published/Urbanization.json'); Cr = props('change-data/published/CropIntensity.json'); Af = props('change-data/published/Afforestation.json')
al = {'farm lost': {u: Dg[u]['total_deg'] for u in W}, 'trees lost': {u: Df[u]['total_def'] for u in W}, 'built': {u: Ur[u]['total_urb'] for u in W}}
for n, v in al.items(): hit = [u for u in W if v[u] >= 20]; print(n, '>= 20 ha:', len(hit), '; share of the area where hit min/med %.2f %.2f' % (min([100*v[u]/area[u] for u in hit] or [0]), median([100*v[u]/area[u] for u in hit] or [0])), '; with a larger share but no alert', sum(v[u] < 20 and hit and v[u]/area[u] > min(v[h]/area[h] for h in hit) for u in W), 'median area hit/not %.0f %.0f' % (median([area[u] for u in hit] or [0]), median([area[u] for u in W if u not in hit] or [0])))
print('shrub total has trees gained: part', sum(Sh[u]['sh_tr'] for u in W)/sum(Sh[u]['total_change'] for u in W), 'to farm', sum(Sh[u]['sh_fa'] for u in W)/sum(Sh[u]['total_change'] for u in W)); print('trees lost', sum(al['trees lost'].values()), 'gained', sum(Af[u]['total_aff'] for u in W), 'watersheds >= 20 ha lost that gained more', sum(al['trees lost'][u] >= 20 and Af[u]['total_aff'] > al['trees lost'][u] for u in W))
up = ['si_do', 'si_tr', 'do_tr']; low = [u for u in W if Dg[u]['f_ba']+Dg[u]['f_sc'] > 30 and Cr[u]['total_change'] > 30]
print('crop change > 30 ha', sum(Cr[u]['total_change'] > 30 for u in W), 'of these mostly to more crops', sum(Cr[u]['total_change'] > 30 and 2*sum(Cr[u][k] for k in up) > Cr[u]['total_change'] for u in W), 'part to more crops', sum(Cr[u][k] for u in W for k in up)/sum(Cr[u]['total_change'] for u in W), 'low yield', len(low), 'of which mostly to more', sum(2*sum(Cr[u][k] for k in up) > Cr[u]['total_change'] for u in low))
# 9 drought years: a cropping intensity in 10^-6
wk = lambda u, y: (DR[u][f'number_of_weeks_in_moderate_drought_{y}'], DR[u][f'number_of_weeks_in_severe_drought_{y}'])
miss = [(u, y) for u in W for y in Y if not json.loads(DR[u].get(f'drought_labels_{y}') or '[]')]; print('years without labels', len(miss))
def line9(a, b, years, limit, lab=lambda u, y: False): return [f'9 5 0 1 {limit} 0 0 {len(years)} ' + ' '.join((f'M 4 M 4' if lab(u, y) else '%d 0 %d 0' % wk(u, y)) + f' {round(a(u, y))} 0 {round(b(u, y))} 0' for y in years) for u in W]
ans = ask(line9(lambda u, y: CI[u][f'cropping_intensity_{y}']*10**6, lambda u, y: 0, Y, 200000)); nd = [int(x[2]) for x in ans]
print('drought years per watershed', sorted(collections.Counter(nd).items()), 'by year', {y: sum(sum(wk(u, y)) >= 5 for u in W) for y in Y}); less = [int(x[34]) for x in ans if x[35] == '0']; print('intensity less in drought years: known', len(less), 'median', median(less)/1e6 if less else None, 'below 0', sum(v < 0 for v in less), 'strong', sum(x[36] == '1' for x in ans), 'strong with one drought year', sum(x[36] == '1' and x[2] == '1' for x in ans))
H = range(2017, 2025); g = lambda u, y: json.loads(G[u][f'{y}_{y+1}']); ans = ask(line9(lambda u, y: g(u, y)['Precipitation']*1000, lambda u, y: g(u, y)['RunOff']*1000, H, 0)); w = [int(x[34]) for x in ans if x[35] == '0']
print('rain: other years minus drought years in mm, known', len(w), 'median', median(w)/1000, 'watersheds whose drought years had more rain', sum(v < 0 for v in w), 'gap to one drought year', sum(x[2] == '1' for x in ans))
# 10 state of the groundwater
st = {}
for u in W:
    d = [g(u, y)['DeltaG'] for y in H]; st[u] = (sum(d), mk(d), mk([sum(d[:i+1]) for i in range(len(d))]), [g(u, y)['G'] for y in H] == d)
print('G is DeltaG', sum(v[3] for v in st.values()), 'balance above 0', sum(v[0] > 0 for v in st.values()), 'trend of the change', collections.Counter(v[1] for v in st.values()), 'trend of the added level', collections.Counter(v[2] for v in st.values()))
for name, z, fl in (('code', 0, 0), ('own', 1, 1)): a = ask([f'10 {z} {fl} {round(st[u][0]*1000)} 0 {st[u][1]} 0 1 0 0 0' for u in W]); print('states', name, collections.Counter(x[1] for x in a))
opp = [u for u in W if st[u][0] < 0 and st[u][2] == 1 or st[u][0] > 0 and st[u][2] == -1]; print('sum against the trend of the level', len(opp), '; sum above 0 and last three years below 0', sum(st[u][0] > 0 and sum(g(u, y)['DeltaG'] for y in list(H)[-3:]) < 0 for u in W))
# 12 published table
lines = []
for u in W:
    r = lambda x: x.numerator
    dry = [DR[u][f'dryspell_length_{y}'] for y in Y]; md = F(sum(F(v) for v in dry), len(dry)); hy = sum(sum(wk(u, y)) >= 5 for y in Y)
    tot = [sum(F(p[f'area_{y}']) for p in by[u]) for y in yrs]; rab = [sum(F(p[f'area_{y}'])*F(p[f'kr_{y}'])/F(p[f'k_{y}']) if p[f'k_{y}'] else F(0) for p in by[u]) for y in yrs]
    s = [b/a for a, b in zip(tot, rab) if a > 0]; m = sum(s)/len(s) if s else None; m = m.limit_denominator(10**12) if m is not None else None; one = lambda x: f'{x.numerator} {x.denominator} 0'
    t = mk(tot) if by[u] else None; h = lambda v: one(F(round(v*10**8)))
    lines.append(['3 1 0', one(F(st[u][1])), one(F(hy)), one(md), one(m) if m is not None else 'M M 2', one(F(t)) if t is not None else 'M M 2', h(Dg[u]['f_ba']+Dg[u]['f_sc']), h(Cr[u]['total_change']), h(Df[u]['total_def']), '0 1 0', '1 0', '1 0', '0 1 0'])
for k in (0, 1):
    a = ask([f'120 {k} 1 ' + ' '.join(l) for l in lines]); n = ['groundwater', 'drought', 'irrigation', 'low yield', 'forest', 'mining']
    print('unknown =', k, {n[i]: collections.Counter(x[1+3*i] for x in a)for i in range(5)}, 'intensity', sorted(collections.Counter(x[25] for x in a).items()), 'open', sorted(collections.Counter(x[26] for x in a).items()))
    print('of drought: conditions that hold', collections.Counter(x[6] for x in a))
