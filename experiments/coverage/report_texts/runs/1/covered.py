"""Which calculations a proved program gives already: its answers beside CoRE Stack's own functions, on made-up sheets.
usage: .tools/venv/bin/python covered.py SCRATCH"""
import contextlib, importlib, io, json, logging, math, os, random, subprocess, sys, warnings
from fractions import Fraction as Q
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
R = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../../../..'))
sys.path.insert(0, R + '/native/build/pipelines/B-scout')
import harness, pandas as pd
OUT = sys.argv[1].rstrip('/') + '/'
os.makedirs(OUT + 'S/D', exist_ok=True)
U, I, G = harness.load(OUT)
harness.stub('environ')
T = importlib.import_module('dpr.gen_tehsil_report')
T.DATA_DIR_TEMP = OUT
logging.disable(logging.CRITICAL)
B = R + '/native/build/'
M = -10**12
rng = random.Random(1)
near = lambda q: math.floor(q + Q(1, 2))
YEARS = range(2017, 2025)
count = 0


def book(**sheets):
    global count
    count += 1
    with pd.ExcelWriter(OUT + f'S/D/d_c{count}.xlsx', engine='openpyxl') as w:
        for k, v in sheets.items():
            pd.DataFrame(v).to_excel(w, sheet_name=k, index=False)
    return 'S', 'D', f'c{count}'


def quiet(f, *a):
    with contextlib.redirect_stdout(io.StringIO()):
        return f(*a)


def ask(program, lines, *form):
    open(OUT + 'in', 'w').write('\n'.join(lines) + '\n')
    subprocess.run([B + program, *form, OUT + 'in', OUT + 'out'], check=True, capture_output=True, timeout=50)
    return [[int(x) for x in l.split()] for l in open(OUT + 'out')]


def groups(rows, weigh=1, gaps=1):
    """Section 6 of native/village_records: rows of (group, a, x, p). For each group: sum of a, how many, mean, how many."""
    line = f'6 0 {gaps} {weigh} 0 1 {len(rows)} ' + ' '.join(f'{i + 1} {r[0]}' for i, r in enumerate(rows)) + f' 1 {len(rows)} ' + ' '.join(f'{i + 1} {r[1]} {r[2]} {r[3]} {M}' for i, r in enumerate(rows))
    a = ask('village_records/village_records', [line])[0]
    assert a[0] == 0, a
    a = a[1:]
    return {a[k]: dict(sum=a[k + 4], n=a[k + 2], mean=a[k + 7], why=a[k + 8], k=a[k + 9]) for k in range(0, len(a), 14)}


print('299 and 298: mean of the tehsil, weighted by area; percents in 10^-4 percent, areas in 0.01 ha')
ids = [f'1_{i + 1}' for i in range(60)]
kinds = ['plain', 'ridge', 'slopy', 'valley', 'hill_slope']
rows = []
for u in ids:
    c = sorted(rng.randrange(1_000_001) for _ in range(4)); parts = [b - a for a, b in zip([0] + c, c + [1_000_000])]
    rows.append(dict({'UID': u, 'area_in_ha': rng.randrange(40_000, 400_000) / 100, 'terrain_description': 'Mostly Plains'}, **{f'{k}_area_percent': p / 10_000 for k, p in zip(kinds, parts)}))
code = [float(x) for x in quiet(G.get_terrain_data, *book(terrain=rows), ids[0])[2]]
mine = [groups([(1, 0, near(Q(str(r[f'{k}_area_percent'])) * 10_000), near(Q(str(r['area_in_ha'])) * 100)) for r in rows])[1]['mean'] / 10_000 for k in kinds]
print('   largest difference, percent', max(abs(a - b) for a, b in zip(code, mine)))

print('301: barren share of a watershed, three rows: slopes, plains and the rest with a share of 0')
worst = 0
for _ in range(40):
    s, p, bs, bp = rng.randrange(500_000), rng.randrange(500_000), rng.randrange(1_000_001), rng.randrange(1_000_001)
    b = book(terrain=[dict(UID='1_1', slopy_area_percent=s / 10_000, plain_area_percent=p / 10_000)], terrain_lulc_slope=[dict(UID='1_1', barren_area_percent=bs / 10_000)], terrain_lulc_plain=[dict(UID='1_1', barren_area_percent=bp / 10_000)])
    worst = max(worst, abs(quiet(G.get_mws_barren_percent, *b, '1_1') - groups([(1, 0, bs, s), (1, 0, bp, p), (1, 0, 0, 1_000_000 - s - p)])[1]['mean'] / 10_000))
print('   largest difference, percent', worst, '(the code gives two decimals)')

print('312: weighted weeks, three rows with the weights 1, 2 and 3; in 10^-4 weeks')
weeks = [[rng.randrange(18) for _ in range(3)] for _ in YEARS]
sheet = [dict({'UID': '1_1'}, **{f'{n}_in_weeks_{y}': w[i] for i, n in enumerate(('Mild', 'Moderate', 'Severe')) for y, w in zip(YEARS, weeks)}, **{f'drysp_unit_4_weeks_{y}': 0 for y in YEARS})]
code = [float(x) for r in quiet(G.get_drought_data, *book(croppingDrought_kharif=sheet), '1_1') if isinstance(r, list) and len(r) == 8 and any(float(v) % 1 for v in r) for x in r][:8]
mine = [groups([(1, 0, 10_000 * w[i], i + 1) for i in range(3)])[1]['mean'] / 10_000 for w in weeks]
print('   largest difference, weeks', max(abs(a - b) for a, b in zip(code, mine)), 'in', len(code), 'years')

print('317 and 316: matched area and incidence of drought')
n = 40
area = [rng.randrange(1, 200_000) for _ in range(n)]
mod = [[rng.randrange(9) for _ in YEARS] for _ in range(n)]
spell = [[rng.randrange(5) for _ in YEARS] for _ in range(n)]
b = book(croppingIntensity_annual=[dict(UID=ids[i], sum_area_in_ha=area[i] / 100) for i in range(n)],
         croppingDrought_kharif=[dict({'UID': ids[i]}, **{f'Moderate_in_weeks_{y}': m for y, m in zip(YEARS, mod[i])}, **{f'Severe_in_weeks_{y}': 0 for y in YEARS}, **{f'drysp_unit_4_weeks_{y}': s for y, s in zip(YEARS, spell[i])}) for i in range(n)])
res, line = quiet(T.get_agri_water_drought_data, *b)
often = [sum(m >= 5 for m in mod[i]) >= 2 for i in range(n)]; dry = [Q(sum(spell[i]), 8) >= 2 for i in range(n)]
g = groups([(1 if often[i] and dry[i] else 2, area[i], M, M) for i in range(n)])
print('   matched area: code', res['total_area'], 'program', g[1]['sum'] / 100, ' all: code', round(res['total_all_area'], 2), 'program', (g[1]['sum'] + g.get(2, dict(sum=0))['sum']) / 100)
own = [groups([(1, 0, 1_000_000 * (mod[i][k] > 5), area[i]) for i in range(n) if often[i] or dry[i]])[1]['mean'] / 1e6 for k in range(8)]
print('   incidence, largest difference', max(abs(a - b) for a, b in zip(line.values(), own)), '(the code gives four decimals)')

print('306: water of a season as a share of the area, section 6 of native/report_indicators')
worst = 0
for _ in range(20):
    a = rng.randrange(10**10, 10**12); rabi = [rng.randrange(10**9) for _ in YEARS]
    r = ask('report_indicators/report_indicators', [f'6 1 0 1 1 8 1 1 1 1 {a} ' + ' '.join(map(str, rabi)) + ' 0'])[0]
    assert r[0] == 0, r
    worst = max(worst, abs(r[1] - near(Q(10_000 * sum(rabi), 8 * a))), abs(r[1] / 100 - round(sum(x / 10**8 for x in rabi) / 8 / (a / 10**8) * 100, 2)))
print('   largest difference from the formula of the code', worst, 'percent')

print('304: shares of the farmland in one year, native/indicators')
def shares(one, two, three, farm):
    words = [1, 0, 1, 0, 384145882, 0, 5, 0, 0, 0, 20, farm] + [1, M] * 5 + [1, one, 1, two, 1, three] + [1, 0] + [1, M, 1, M, 0, 0]
    o = subprocess.run([B + 'indicators/run'], input=' '.join(map(str, words)), capture_output=True, text=True, timeout=50).stdout
    d = dict(l.split() for l in o.splitlines()[1:] if len(l.split()) == 2)
    return [int(d[k]) / 10_000 for k in ('one_share', 'two_share', 'three_share')] if 'one_share' in d else o
print('   10, 20 and 5 ha of 60 ha:', shares(10 * 10**8, 20 * 10**8, 5 * 10**8, 60 * 10**8))
d0 = [dict(UID='1_1', cropping_intensity_a=1, single_cropped_area_in_ha_2017=10, doubly_cropped_area_in_ha_2017=20, triply_cropped_area_in_ha_2017=5, sum_area_in_ha=60, **{f'cropping_intensity_unit_less_{y}': 1 for y in YEARS})]
print('   the code:', [x for x in quiet(G.get_cropping_intensity, *book(croppingIntensity_annual=d0, croppingDrought_kharif=[dict(UID='1_1', Moderate_in_weeks_2017=0, Severe_in_weeks_2017=0)]), '1_1')[2:6]])

print('313: the most frequent landform, section `mode` of native/library, codes 0 to 3')
lib = lambda t: subprocess.run([B + 'library/run'], input=t, capture_output=True, text=True, timeout=50).stdout.split()
for v in ([1, 3, 3, 0], [3, 1], [2, 0, 3], [-1, 3]):
    print('  ', v, 'gives', lib(f'mode {len(v)} ' + ' '.join(map(str, v)) + ' 4 0 1 2 3 -1\n')[0])
print('297: levels of native/library, with the four limits of rain in hundredths of a mm')
rain = [73999, 74000, 95999, 96000, 119999, 120000, 161999, 162000]
print('  ', [lib(f'level 4 74000 96000 120000 162000 4 1 1 1 1 0 100000000 -1 {r}\n')[0] for r in rain], [G.get_rainfall_type(r / 100) for r in rain])

print('294 and 309: lengths, section 2 of native/recharge. kx and ky are those at 13.5 degrees')
E15 = 10**15
kx, ky = 108263475, 110634813
box = lambda w, s, e, n: [[(w, s), (e, s), (e, n), (w, n)]]
flat = lambda o: f'1 {len(o)} ' + ' '.join(f'{len(r)} ' + ' '.join(f'{x} {y}' for x, y in r) for r in o)
def lengths(outline, lines):
    total = 1 + sum(1 + len(r) for r in outline) + sum(2 + len(l) for _, l in lines)
    t = f'2 {kx} {ky} 1 1 {total} ' + flat(outline) + f' {len(lines)} ' + ' '.join(f'{o} 1 {len(l)} ' + ' '.join(f'{x} {y}' for x, y in l) for o, l in lines)
    a = ask('recharge/recharge', [t])[0]
    assert a[0] == 0, a
    return a[1:13]
at = lambda x, y: (int(Q(str(x)) * E15), int(Q(str(y)) * E15))
shed = box(*at(78, 13.49), *at(78.04, 13.52))
river = lambda o, *p: (o, [at(*q) for q in p])
print('   two pieces of river 1, one of river 2 and one without a name, in mm', lengths(shed, [river(1, (77.99, 13.5), (78.02, 13.5)), river(1, (78.03, 13.5), (78.03, 13.51)), river(2, (78.01, 13.4), (78.01, 13.6)), river(0, (78, 13.5), (78.01, 13.5))]))
print('   by hand: 0.02 kx + 0.01 ky =', near(Q(2, 100) * kx + Q(1, 100) * ky), ', 0.03 ky =', near(Q(3, 100) * ky), ', 0.01 kx =', near(Q(1, 100) * kx))
ring = shed[0] + shed[0][:1]
print('   perimeter as a closed line in a larger square', lengths(box(*at(77, 13), *at(79, 14)), [(1, ring)])[0], ' by hand 0.08 kx + 0.06 ky =', near(Q(8, 100) * kx + Q(6, 100) * ky))
