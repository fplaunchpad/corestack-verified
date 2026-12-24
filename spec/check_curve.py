"""Compare curve numbers, retentions and the runoff of 1 to 5 July with CoRE Stack's code.

Usage: python check_curve.py BACKEND_GIT RAIN.json WORKDIR
Local code before and after the fix d339b68f, and the Earth Engine formulas evaluated locally.
RAIN.json holds [uid, day, rain, hourly images] rows from 26 June on. Needs `lake build`, NumPy and pandas."""
import ast, collections, datetime as dt, json, logging, math, pathlib, subprocess, sys, types, warnings
from collections import defaultdict
from fractions import Fraction
from unittest import mock
import numpy as np, pandas as pd
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'reference'/'runoff'))
import rolling, source
repo, rain_path, work = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
OLD, NEW, G = 'd339b68f^', 'd339b68f', 'computing/hydrology_gpu/'

def text(rev, path): return subprocess.run(['git', '-C', repo, 'show', f'{rev}:{path}'], capture_output=True, text=True, check=True).stdout
def nodes(rev, path, kind): return [n for n in ast.walk(ast.parse(text(rev, path))) if isinstance(n, kind)]
def functions(rev, path, env):
    for n in nodes(rev, path, ast.FunctionDef):
        if n.name in env.get('want', [n.name]): n.decorator_list = []; exec(compile(ast.Module([n], []), path, 'exec'), env)
    return env
def lean(*args): return [l.split() for l in subprocess.run([here/'.lake/build/bin/curve', *map(str, args)], capture_output=True, text=True, check=True).stdout.splitlines()]
frac = lambda v: '-' if np.isnan(v) else '%d/%d' % Fraction(float(v)).as_integer_ratio()

# ---- the local code
STEPS = ['compute_cn2', 'compute_cn1', 'compute_cn3', 'compute_part1', 'compute_part2', 'compute_CN2a', 'compute_CN1a', 'compute_CN3a', 'compute_sr']
def local(rev):
    f = functions(rev, G+'algorithms/runoff.py', dict(cp=np, want=STEPS+['compute_sr_and_CNs']))
    f['LegacyCodes'] = types.SimpleNamespace(**{k: f[k] for k in STEPS})
    me = types.SimpleNamespace(logger=logging.getLogger('local'))
    def run(soil, cover, slope):
        with np.errstate(divide='ignore'): return np.array(f['compute_sr_and_CNs'](me, np.array(soil), np.array(cover), np.array(slope, np.float32)), float).T
    return run
before, after = local(OLD), local(NEW)

print('1. Land cover classes and soil codes')
C = collections.namedtuple('C', 'BACKGROUND BUILT_UP KHARIF_WATER KHARIF_RABI_WATER KHARIF_RABI_ZAID_WATER CROPS TREES BARREN_LAND SINGLE_KHARIF SINGLE_NON_KHARIF DOUBLE_CROPPING TRIPLE_ANNUAL_PERENNIAL SHRUBS_SCRUBS PLANTATION')(*range(14))
enum = {t.id: a.value.value for c in nodes(NEW, 'utilities/constants.py', ast.ClassDef) if c.name == 'LulcClass' for a in c.body if isinstance(a, ast.Assign) for t in a.targets}
assert enum == C._asdict()
DW = dict(water=0, trees=1, grass=2, flooded=3, crops=4, shrub=5, built=6, bare=7); NAME = {v: k for k, v in DW.items()}
out = lean('classes'); want = {(int(r[1]), int(r[2])): r[3] for r in out if r[0] == 'indiasat'}
for rev, when in ((OLD, 'before'), (NEW, 'after')):
    env = dict(cp=np, _C=C, LulcClass=C, want=['season_from_month', 'map_indiasatv3_to_dynamic_world'])
    for a in nodes(rev, G+'lulc_mapping.py', ast.Assign):
        if a.targets[0].id.startswith(('DW_', 'SEASON_')): exec(compile(ast.Module([a], []), 'm', 'exec'), env)
    functions(rev, G+'lulc_mapping.py', env)
    got = {(m, c): NAME[int(v)] for m in range(1, 13) for c, v in enumerate(env['map_indiasatv3_to_dynamic_world'](np.arange(14, dtype=np.uint8), env['season_from_month'](m)))}
    bad = {(c, got[m, c], want[m, c]) for m, c in want if got[m, c] != want[m, c]}
    print(f'  IndiaSAT, {when} the fix: {sum(got[k] != want[k] for k in want)} of {len(want)} months and classes differ', sorted(bad) or '')
soils = {int(c): (a, b) for c, a, b in lean('soils') if a != '-'}
ex = source.gee_expressions(repo); gee = source.chain_local(ex); gee_soil = source.compile_ee(ex['soil'])
table = lambda f, code: [int(v) for v in f['compute_cn2'](np.full(8, code), np.arange(8))]
f_old, f_new = (functions(r, G+'algorithms/runoff.py', dict(cp=np, want=['compute_cn2'])) for r in (OLD, NEW))
print('  soil code: group in the spec if drained, if not; crops number before, after, Earth Engine')
ee_cn2 = source.compile_ee(ex['CN2'])
for c, (a, b) in soils.items(): print(f'    {c:2}: {a} {b}; {table(f_old, c)[4]} {table(f_new, c)[4]} {ee_cn2(soil=gee_soil(b1=c), lulc=4):.0f}')

print('2. Retentions: 8 covers, 4 soils, 14 slopes')
SLOPES = [0, .002, .005, .01, .02, .03, .05, .08, .1, .2, .3, .5, .7, 1]
grid = [(k, g, s) for k in DW for g in 'ABCD' for s in SLOPES]
(work/'numbers.txt').write_text(''.join(f'{k} {g} {frac(s)}\n' for k, g, s in grid))
W = np.array([[int(v)/1e12 for v in r] for r in lean('numbers', work/'numbers.txt')]); assert len(W) == len(grid)
number, exact, least30 = W[:, 0], W[:, 1:4], W[:, 4:7]
code = [dict(A=1, B=2, C=3, D=4)[g] for _, g, _ in grid]; cover = [DW[k] for k, _, _ in grid]; slope = np.array([s for *_, s in grid])
real = lambda s, c: c+c*(math.exp(.00673*(100-c))-1)/3*(1-2*math.exp(-13.86*s))
base = {(k, g): number[i] for i, (k, g, s) in enumerate(grid)}
print(f"  rational exponential against math.exp: largest difference in the number {max(abs(number[i]-real(s, ee_cn2(soil=code[i], lulc=cover[i]) or 100)) for i, (_, _, s) in enumerate(grid)):.1g}")
def report(name, got, ref, tol=.01):
    d = np.abs(got-ref); bad = ~(d <= tol)
    print(f'  {name}: {bad.any(1).sum()} of {len(got)} differ by more than {tol} mm (dry {bad[:, 0].sum()}, average {bad[:, 1].sum()}, wet {bad[:, 2].sum()})')
    return bad.any(1)
new = after(code, cover, slope)
report('after, against the spec', new, exact); bad = np.abs(new-exact)[:, 0] > .01
low = sorted({(grid[i][0], grid[i][1]) for i in np.where(bad)[0]}); print('    dry differs on', low)
report('after, against the spec with a least number of 30', new, least30)
for label in (1, 5, 11): report(f'before, landform label {label} read as slope', before(code, cover, np.full(len(grid), label)), least30)
i = grid.index(('crops', 'C', .01))
print(f'  crops, soil C, slope 0.01: spec {exact[i].round(1)}, after {new[i].round(1)}, before {before([3], [4], [5])[0].round(1)}')
for soil in (0, 13): print(f'  crops, soil code {soil}, slope 0.01: before {before([soil], [4], [.01])[0].round(1)}, after {after([soil], [4], [.01])[0].round(1)}')
print(f'  Dynamic World class 8 (snow and ice), soil D, slope 0.01: after {after([4], [8], [.01])[0].round(1)}, the same as bare {after([4], [7], [.01])[0].round(1)}; Earth Engine number {ee_cn2(soil=4, lulc=8):.0f}')

print('3. Earth Engine formulas against the spec')
degrees = lambda s: math.degrees(math.atan(s))
land = np.array([k not in ('water', 'flooded') for k, _, _ in grid])
run = lambda unit: np.array([gee(c, k, unit(s)) for c, k, s in zip(code, cover, slope)])
report('slope in degrees, as the pipeline gives it, land only', run(degrees)[land], exact[land])
report('slope as a gradient, land only', run(float)[land], exact[land], .1)
print(f'    largest difference there {np.abs(run(float)-exact)[land].max():.2g} mm, from 2.718 for e')
print(f'    slope as a gradient, water and flooded: Earth Engine {np.unique(run(float)[~land])}, spec {np.unique(exact[~land])}')
def scs(P, S): return 0. if P < .2*S else (P-.2*S)**2/(P+.8*S)
print('  runoff in mm of 100 mm of rain on crops, soil C, on dry, average and wet ground, with the same runoff formula')
for s in (0, .01, .03, .05, .1):
    i = grid.index(('crops', 'C', s)); e = gee(3, 4, degrees(s))
    print(f'    slope {s:4}: spec '+' '.join(f'{scs(100, x):5.1f}' for x in exact[i])+'   Earth Engine retentions '+' '.join(f'{scs(100, x):5.1f}' for x in e))
for name, s in (('soil code 13', 13), ('soil code 11', 11), ('soil code 0', 0)):
    a, b = after([s], [4], [.05])[0], gee(gee_soil(b1=s), 4, .05)
    print(f'  crops, {name}, slope 0.05 as a gradient: retentions after {a.round(1)}, Earth Engine {np.round(b, 1)}')

print('4. The runoff of 1 to 5 July')
def tile(rev, lead_in, rain, retentions):
    """Their process_tile on lists of rain, days by series. NaN where it writes no runoff."""
    source.REV = rev; used = defaultdict(dict); shape = (1, len(rain[0]))
    f = functions(rev, G+'algorithms/runoff.py', dict(cp=np, warnings=warnings, want=['calculate_runoff_cupy', 'compute_M']))
    legacy = types.SimpleNamespace(**{k: f[k] for k in ('calculate_runoff_cupy', 'compute_M') if k in f})
    day = lambda i, r: dict(data=np.array(r, np.float32)[None, :], timestamp=i)
    S = [np.full(shape, s) for s in retentions]
    env = dict(np=np, cp=rolling.Cupy(), defaultdict=defaultdict, ANTECEDENT_DAYS=5, gc=mock.Mock(), LegacyCodes=legacy,
        rainfall=types.SimpleNamespace(LoadTile_from_database=lambda *a, **k: types.SimpleNamespace(main=lambda: (day(i, r) for i, r in enumerate(rain)))),
        Runoff=lambda: types.SimpleNamespace(load_sr_inputs=lambda: (None,)*3, sr_for=lambda *a: S, sr_cache_key=lambda t: 0, compute_sr_for_timestamp=lambda *a: S))
    me = types.SimpleNamespace(tile_shapes=lambda b: [1], logger=logging.getLogger('tile'), _empty_series_entry=list,
        load_lead_in_images=lambda *a: None if lead_in is None else [day(0, r)['data'] for r in lead_in],
        add_to_series=lambda series, ws, raster, name: used[id(series)].__setitem__(name, np.array(raster)[0]),
        write_tile_series=lambda i, a, b: used.__setitem__('runoff', used[id(b)]))
    path = G+'algorithms/tiled_timeseries.py'
    if rev == NEW: total = rolling.method(repo, path, 'antecedent_sum', env); me.antecedent_sum = total
    handler = types.SimpleNamespace(bounds=None, width=1, height=1, rasterize_by_id=lambda s: np.ones(shape, int))
    rolling.method(repo, path, 'process_tile', env)(me, handler, 0, 1)
    return np.array([used['runoff'].get(i, np.full(shape[1], np.nan)) for i in range(len(rain))])
def reference(old, rain, S):
    f = work/'july.txt'; old = np.full((1, rain.shape[1]), np.nan) if old is None else old
    f.write_text('\n'.join([' '.join(map(frac, S))]+[' '.join(map(frac, a))+' | '+' '.join(map(frac, b)) for a, b in zip(old.T, rain.T)])+'\n')
    return np.array([[np.nan if v == '-' else int(v)/1e12 for v in r] for r in lean('july', f)]).T
def compare(name, got, want):
    same = (np.isnan(got) & np.isnan(want)) | (np.abs(got-want) <= 1e-3)
    print(f'  {name}: {(~same)[:5].sum()} of {same[:5].size} differ on 1 to 5 July, {(~same)[5:].sum()} of {same[5:].size} later')
rows = json.load(open(rain_path)); uid = {u: i for i, u in enumerate(sorted({r[0] for r in rows}))}; R = np.full((len(rows)//len(uid), len(uid)), np.nan)
for u, k, r, _ in rows: R[int(k), uid[u]] = r
R = np.unique(R, axis=1).astype(np.float32); S = exact[grid.index(('crops', 'D', .01))]
want = reference(R[:5], R[5:], S); none = reference(None, R[5:], S)
print(f'  Real rain, 26 June 2020 on, {R.shape[1]} series: {np.isnan(none).sum()} days without runoff if the older record is missing, all in the first five days: {bool(np.isnan(none)[:5].all())}')
compare('before, against the spec with the older record', tile(OLD, None, R[5:], S), want)
got = tile(OLD, None, R[5:], S); print(f'    before, days without a value: {np.isnan(got)[:5].sum()} on 1 to 5 July, {np.isnan(got)[5:].sum()} later')
compare('after', tile(NEW, R[:5], R[5:], S), want)
compare('after, without an older record, against the spec without one', tile(NEW, None, R[5:], S), none)
print(f'    rain on 1 to 5 July {R[5:10].sum(0).mean():.1f} mm on average, runoff in the spec {want[:5].sum(0).mean():.2f} mm')
rng = np.random.default_rng(1); H = (rng.gamma(.5, 30, (15, 1000))).astype(np.float32); want = reference(H[:5], H[5:], S)
print(f'  Random heavy rain, 1000 series, 5 days before and 10 after: runoff on 1 to 5 July {want[:5].sum(0).mean():.1f} mm of {H[5:10].sum(0).mean():.0f} mm rain')
compare('after', tile(NEW, H[:5], H[5:], S), want)
for name, wrong in (('lead-in in reverse order', H[4::-1]), ('lead-in one day early', np.vstack([H[:1], H[:4]])), ('lead-in of zeros', 0*H[:5])): compare('control, '+name, tile(NEW, wrong, H[5:], S), want)
dates = functions(NEW, G+'rainfall_archive.py', dict(pd=pd, ANTECEDENT_DAYS=5, want=['lead_in_dates']))['lead_in_dates']
print('  lead-in dates that are not 26 to 30 June, 2000 to 2030:', sum([(d.month, d.day) for d in dates(f'{y}-07-01')] != [(6, d) for d in range(26, 31)] for y in range(2000, 2031)))

print('5. The days that Earth Engine adds up for a period')
class Number(float):
    multiply = lambda a, b: Number(a*b); subtract = lambda a, b: Number(a-b)
class Date:
    def __init__(self, d): self.d = d
    def advance(self, n, unit): assert unit == 'day'; return Date(self.d+dt.timedelta(days=int(n)))
    def format(self, _): return self.d
def period(path, start, annual):
    """The start and end their loop gives the first period."""
    loop, = [w for w in nodes('origin/dev', path, ast.While)]
    head = next(n for n in loop.body if isinstance(n, ast.If)); env = dict(datetime=dt, f_start_date=start, is_annual=annual)
    exec(compile(ast.Module([head], []), path, 'exec'), env); return env['f_end_date']
def runoff_days(start, annual):
    end = period('computing/mws/run_off.py', start, annual); spans = []
    ee = mock.MagicMock(); ee.Number = Number; ee.Filter.date = lambda a, b: spans.append((a, b)); ee.List.sequence = lambda a, b: range(a, b+1)
    env = collections.defaultdict(mock.MagicMock, ee=ee, base=Date(end), is_annual=annual)
    step, = [n for n in nodes('origin/dev', 'computing/mws/run_off.py', ast.FunctionDef) if n.name == 'ant']
    ll, = [n for n in nodes('origin/dev', 'computing/mws/run_off.py', ast.Assign) if getattr(n.targets[0], 'id', '') == 'll']
    names = {n.id for n in ast.walk(step) if isinstance(n, ast.Name)}; env = {**{k: mock.MagicMock() for k in names-{'range'}}, **env}
    exec(compile(ast.Module([step, ll], []), 'run_off', 'exec'), env); days = []
    for i in env['ll']:
        spans.clear(); env['ant'](i); (a, b), (c, d) = spans; days.append((c, (d-c).days, (a-c).days, (b-c).days))
    return days, end
for annual in (False, True):
    start = dt.date(2020, 7, 1); days, end = runoff_days(start, annual); rain_end = period('computing/mws/precipitation.py', start, annual)
    first, last = min(d[0] for d in days), max(d[0] for d in days)
    print(f"  {'year' if annual else 'fortnight'} from {start}: runoff of {len(days)} days, {first} to {last}; rain filter {start} to {rain_end-dt.timedelta(days=1)}, {(rain_end-start).days} days; next period starts {end}")
print(f'    antecedent days for a day d: d{days[0][2]:+} to d{days[0][3]-1:+}')
Q = tile(NEW, R[:5], R[5:], S); june30 = reference(np.zeros_like(R[:5]), R, S)[4]  # takes 25 June, which the rain file does not have, as dry
Q = np.vstack([june30, Q]); starts = range(1, len(Q)-13, 14)
a, b = (sum(Q[s-k:s+14].sum(0) for s in starts).mean() for k in (0, 1))
print(f'    local runoff on crops, soil D, summed over {len(starts)} fortnights from 1 July 2020: {a:.1f} mm with 14 days each, {b:.1f} mm with the day before as well')
