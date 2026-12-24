"""Compare the Lean drought reference with CoRE Stack's local rules.

Usage: python check_drought.py BACKEND_GIT WORKDIR [--gee KEY.json]
Inputs are random and hit every threshold exactly. With --gee, their two Earth
Engine functions run on the server on a table of made-up features."""
import ast, json, pathlib, subprocess, sys, types
from fractions import Fraction
import numpy as np
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'reference'/'runoff'))
import source
repo, work = sys.argv[1:3]; D = 'computing/drought/local/'

def functions(path, names, env):
    for n in ast.walk(ast.parse(source.text(repo, path))):
        if isinstance(n, ast.FunctionDef) and n.name in names: exec(compile(ast.Module([n], []), path, 'exec'), env)
    return env
rules = types.ModuleType('rules')
exec(source.text(repo, D+'rules.py').replace('from computing.drought.local.config import WINDOW_WEEKS', 'WINDOW_WEEKS = 4'), rules.__dict__)
W = 4; starts = list(range(19, 41))
env = functions(D+'rainfall.py', {'window_totals', 'deviation_pct', 'season_dry_spells'},
                dict(np=np, rules=rules, WINDOW_STARTS=starts, WINDOW_WEEKS=W, WEEKS_PER_YEAR=52, SEASON_SPAN=slice(18, 43)))
functions(D+'classify.py', {'window_classes'}, env)

def theirs(onset, rain, normal, spi, vci, mai, sown):
    full = lambda x: np.concatenate([np.full((18, x.shape[1]), np.nan), x, np.full((9, x.shape[1]), np.nan)])
    rain, normal = full(rain), full(normal); dry = rules.dry_weeks(rain, normal)
    total, usual = env['window_totals'](rain), env['window_totals'](normal)
    trig = np.stack([rules.rain_trigger(rules.dry_spell_in_window(dry[w-1:w+3]), env['deviation_pct'](total[i], usual[i]), spi[i]) for i, w in enumerate(starts)])
    labels = rules.weekly_labels(env['window_classes'](onset, trig.astype(float), vci, mai, sown))
    return labels, env['season_dry_spells'](dry, np.where(np.isnan(onset), np.inf, onset))[1], trig

def lean(*parts):
    frac = lambda v: '-' if np.isnan(v) else '%d/%d' % Fraction(float(v)).as_integer_ratio()
    table = np.vstack([np.atleast_2d(p) for p in parts]).T
    f = pathlib.Path(work)/'drought.txt'; f.write_text('\n'.join(' '.join(map(frac, r)) for r in table)+'\n')
    out = subprocess.run([here/'.lake/build/bin/drought', str(f)], capture_output=True, text=True, check=True).stdout.splitlines()
    a = np.array([[int(v) for v in l.split()] for l in out]).T
    return a[:25], a[25]

rng = np.random.default_rng(1); n = 20000
def pick(size, edges, lo, hi, gaps=.03):
    x = np.where(rng.random(size) < .4, rng.choice(edges, size), rng.uniform(lo, hi, size).round(2)); x[rng.random(size) < gaps] = np.nan; return x
normal = rng.integers(0, 40, (25, n))*.5
rain = np.where(rng.random((25, n)) < .4, normal*rng.choice([0, .25, .4, .5, 1], (25, n)), rng.uniform(0, 40, (25, n)).round(1))*rng.choice([.3, 1], n)
rain[rng.random(rain.shape) < .02] = np.nan
onset = rng.integers(19, 44, n).astype(float); onset[rng.random(n) < .03] = np.nan
spi, vci, mai = pick((22, n), [-1.5, 0], -3, 3), pick((22, n), [40, 60], 0, 100), pick((22, n), [50, 75], 0, 100)
sown = pick(n, [75, 85], 0, 150)
(a, s), (b, t, trig) = lean(onset, rain, normal, spi, vci, mai, sown), theirs(onset, rain, normal, spi, vci, mai, sown)
bad = (a != b).any(0)
print(f'{n} random seasons: labels differ in {bad.sum()}, longest dry spell in {(s != t).sum()}; weeks per class {np.bincount(b.ravel()).tolist()}')
if bad.any():
    near = 0
    for j in np.flatnonzero(bad):
        r = [[None if np.isnan(v) else Fraction(float(v)) for v in x[:, j]] for x in (rain, normal)]
        for i in range(22):
            q = [x[i:i+4] for x in r]
            if None in q[0] or not sum(q[1]): continue
            e = (sum(q[0])-sum(q[1]))/sum(q[1])*100; near += abs(e+60) < Fraction(1, 10**9);
            if abs(e+60) < Fraction(1, 10**9): break
    print(f'  of these, {near} have a window within 1e-9 of the -60% limit')

if '--gee' in sys.argv:
    import datetime, ee
    key = sys.argv[sys.argv.index('--gee')+1]; info = json.load(open(key))
    ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
    P = 'computing/drought/generate_layers.py'; d = '2020-07-01'
    env = dict(ee=ee, current_year=2020, date2str=lambda x: ee.Date(x).format('YYYY-MM-dd'), concat=lambda a, b: ee.String(a).cat(ee.String(b)))
    functions(P, {'rf_dev_table', 'vci_table', 'mai_table', 'pas_table', 'get_meteorological_drought', 'get_drought'}, env)
    V, M, A = (90, 50, 20), (90, 40, 10), (90, 45, 20)
    pt = ee.Geometry.Point([78, 13]); F = lambda **p: ee.Feature(pt, p)
    props = lambda v, m, a, dry, dev: {f'vci_{d}': v, f'mai_{d}': m, 'percent_of_area_cropped_kharif_2020': a, f'dryspell_{d}': dry, f'spi_{d}': 0.5, f'monthly_rainfall_deviation_{d}': dev}
    cases = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    feats = [ee.Feature(pt, props(V[x], M[y], A[z], 0, -80)) for x, y, z in cases] + [ee.Feature(pt, props(20, 10, 20, 1, 0))]
    out = env['get_drought'](d, env['get_meteorological_drought'](d, ee.FeatureCollection(feats)))
    got = [f['properties'][f'drought_{d}'] for f in out.getInfo()['features']]
    local = [int(rules.window_class(True, *c)) for c in cases]
    print('\nEarth Engine server, trigger on. Levels are 0 normal, 1 moderate, 2 severe.')
    for c in sorted({tuple(sorted(c, reverse=True)) for c in cases}):
        i = cases.index(c); print(f'  {c}: Earth Engine {got[i]}, local {local[i]}'+('' if got[i] == local[i] else '   differs'))
    print('Dry spell flagged, normal rain, all indicators severe: Earth Engine class', got[-1], ', local', int(rules.window_class(True, 2, 2, 2)))
