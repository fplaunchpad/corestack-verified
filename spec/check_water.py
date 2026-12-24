"""Compare the Lean reference with CoRE Stack's surface water code.

Usage: python check_water.py BACKEND_GIT WORKDIR KEY.json [LAYER.json]
1. The Earth Engine function that finds water bodies, before and after the fix a0789d89 and at the
   current revision, on made-up maps with three water bodies. Nothing is exported.
2. The workbook's seasonal areas, before and after the fix a7fd8d0c, on random water bodies.
3. The share of a year's water in each season, on a published layer if one is given.
Needs `lake build`."""
import ast, contextlib, datetime, io, json, pathlib, random, re, subprocess, sys
from fractions import Fraction
from unittest import mock
import ee
import pandas as pd
from dateutil.relativedelta import relativedelta
here = pathlib.Path(__file__).resolve().parent
repo, work, key = sys.argv[1:4]
NOW, SWB1 = 'd5cdc25d74709680d4616a6344f4fd75a90a5520', 'computing/surface_water_bodies/swb1.py'
SEASONS = ('k', 'kr', 'krz')

def functions(rev, path, names, env):
    code = subprocess.run(['git', '-C', repo, 'show', f'{rev}:{path}'], capture_output=True, text=True, check=True).stdout
    for n in ast.parse(code).body:
        if isinstance(n, ast.FunctionDef) and n.name in names: exec(compile(ast.Module([n], []), rev, 'exec'), env)
    return env

def reference(bodies):
    """[(extent, [(kharif, rabi, zaid) of each year])] in the unit of the pixel areas."""
    f = pathlib.Path(work)/'bodies.txt'
    f.write_text('\n'.join(';'.join(f'{a} '+' '.join(map(str, c)) for a, c in b) for b in bodies)+'\n')
    out = subprocess.run([here/'.lake/build/bin/water', str(f)], capture_output=True, text=True, check=True).stdout.splitlines()
    rows = [[float(Fraction(v)) for v in l.split(' ')] for l in out]
    return [(r[0], [tuple(r[1+3*i:4+3*i]) for i in range((len(r)-1)//3)]) for r in rows]

print('1. Water bodies on Earth Engine')
info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
YEARS, SIDE = range(2017, 2022), 8
GRID = ee.Projection('EPSG:32643', [10, 0, 500000, 0, -10, 1500000])
def box(i): return ee.Geometry.Rectangle([500000+200*i, 1500000-10*SIDE, 500000+200*i+10*SIDE, 1500000], 'EPSG:32643', False)
rng = random.Random(1)
def pixels(kind, y):
    """Classes of the pixels of a square body. Each body is full in one year, so that it stays in one piece."""
    if kind == 'every year': return [2 if y == 2018 else rng.choice([2, 3, 4, 6, 7, 1]) for _ in range(SIDE**2)]
    if kind == 'middle years': return [3 if y == 2019 else rng.choice([2, 4, 6]) if y == 2020 else 6 for _ in range(SIDE**2)]
    return [2 if y == 2021 else 6 for _ in range(SIDE**2)]
KINDS = ['every year', 'middle years', 'last year only']
maps = {(i, y): pixels(k, y) for i, k in enumerate(KINDS) for y in YEARS}
bodies = [[('100/1', [maps[i, y][p] for y in YEARS]) for p in range(SIDE**2)] for i in range(3)]
def lulc(y):
    img = ee.Image.constant(6)
    lon = ee.Image.pixelCoordinates(GRID)
    col, row = lon.select('x').floor().toInt(), lon.select('y').floor().toInt()
    for i in range(3):
        inside = col.gte(20*i).And(col.lt(20*i+SIDE)).And(row.gte(0)).And(row.lt(SIDE))
        index = row.multiply(SIDE).add(col.subtract(20*i)).clamp(0, SIDE**2-1)
        img = img.where(inside, ee.Image.constant(ee.Array(maps[i, y])).arrayGet(index))
    return img.toInt().rename('predicted_label').reproject(GRID)
got = {}
class Task:
    def start(self): pass
    def status(self): return {'id': 'none'}
class EE:
    """ee, with the yearly land cover assets replaced by the made-up maps and exports kept in memory."""
    def __getattr__(self, name): return getattr(ee, name)
    class Image:
        def __new__(cls, x=None): return lulc(int(re.search(r'(\d{4})-07-01', x)[1])) if isinstance(x, str) else ee.Image(x)
    class batch:
        class Export:
            class table:
                @staticmethod
                def toAsset(collection, **k): got['fc'] = collection; return Task()
def water_bodies(rev):
    env = functions(rev, SWB1, ('calculate_swb1', 'vectorize_water_pixels'), dict(ee=EE(), datetime=datetime, relativedelta=relativedelta,
        GEE_PATHS={'MWS': {'GEE_ASSET_PATH': ''}}, get_gee_dir_path=lambda *a, **k: '', get_gee_asset_path=lambda *a: '', valid_gee_text=str,
        is_gee_asset_exists=lambda a: False, export_vector_asset_to_gee=lambda fc, *a: got.update(fc=fc)))
    roi = ee.FeatureCollection([ee.Feature(ee.Geometry.Rectangle([499900, 1499800, 500700, 1500100], 'EPSG:32643', False))])
    with contextlib.redirect_stdout(io.StringIO()):
        if 'calculate_swb1' in env: env['calculate_swb1'](roi, 's', 'd', 'b', '2017-07-01', '2021-06-30')
        else: env['vectorize_water_pixels'](roi, 'x', [], 'MWS', '2017-07-01', '2021-06-30')
    fc = got['fc'].map(lambda f: f.set('left', f.geometry().transform('EPSG:32643', .1).bounds(.1, 'EPSG:32643').coordinates().get(0)))
    return {round((f['properties']['left'][0][0]-500000)/200): f['properties'] for f in fc.getInfo()['features']}
want = reference(bodies)
for rev, name in (('a0789d89^', 'before the fix'), ('a0789d89', 'after the fix'), (NOW, 'current')):
    have = water_bodies(rev); bad = n = 0
    for i, p in have.items():
        for y, areas in zip(YEARS, want[i][1]):
            for s, a in zip(SEASONS, areas):
                n += 1; bad += abs(p[f'{s}_{y%100}-{y%100+1}']-100*a/want[i][0]) > 1e-3
    print(f'  {name}: found {[KINDS[i] for i in sorted(have)]}, {bad} of {n} season percentages differ')

print('2. Seasonal areas in the workbook')
def sheet(rev, features, first, last):
    kept = []
    env = functions(rev, 'stats_generator/utils.py', ('create_excel_for_swb', '_swb_ored_area'),
                    dict(pd=pd, EXCEL_SHEET_BY_KEY={'surfacewaterbodies_annual': 's'}, logger=type('L', (), {'info': lambda *a: None})))
    with mock.patch.object(pd.DataFrame, 'to_excel', lambda d, *a, **k: kept.append(d.copy())), contextlib.redirect_stdout(io.StringIO()):
        env['create_excel_for_swb']({'features': [{'properties': p} for p in features]}, None, None, first, last)
    return kept[0]
many = [[('1/1', [rng.choice([2, 3, 4, 6, 7]) for _ in YEARS]) for _ in range(60)] for _ in range(50)]
want, features = reference(many), []
for i, (extent, years) in enumerate(want):
    p = {'MWS_UID': f'{i}_1', 'area_ored': extent}
    for y, areas in zip(YEARS, years):
        t = f'{y%100}-{y%100+1}'; p[f'area_{t}'] = areas[0]; p.update({f'{s}_{t}': 100*a/extent for s, a in zip(SEASONS, areas)})
    features.append(p)
for rev, name in (('a7fd8d0c^', 'before the fix'), ('a7fd8d0c', 'after the fix')):
    d = sheet(rev, features, YEARS[0], YEARS[-1]).set_index('UID'); bad = n = 0; low = []
    for i, (_, years) in enumerate(want):
        for y, areas in zip(YEARS, years):
            for s, a in zip(('kharif', 'rabi', 'zaid'), areas):
                g = d.loc[f'{i}_1', f'{s}_area_in_ha_{y}-{y+1}']; n += 1; bad += abs(g-a) > .0051; low.append(g/a if a else 1)
    print(f'  {name}: {bad} of {n} areas differ, on average {sum(low)/len(low):.2f} of the right area')

if len(sys.argv) > 4:
    print('3. Season shares of a year\'s water, published layer')
    layer = [f['properties'] for f in json.load(open(sys.argv[4]))['features']]
    num = lambda v: 0. if v in (None, 'None', 'NA', '') else float(v)
    layer = [{k: num(v) if re.match(r'(area|k|kr|krz)_(\d\d-\d\d|ored)$', k) else v for k, v in p.items()} for p in layer if p.get('mws_uid_list') or p.get('MWS_UID')]
    d = sheet(NOW, layer, 2017, 2025)
    env = functions('origin/dev', 'stats_generator/mws_indicators.py', ('compute_avg_season_surface_water_percent',), dict(pd=pd, re=re))
    for s in ('kharif', 'rabi', 'zaid'):
        v = [env['compute_avg_season_surface_water_percent'](d.iloc[[i]], s) for i in range(len(d))]; v = [x for x in v if x is not None]
        print(f'  {s}: {len(v)} watersheds, from {min(v):.1f} to {max(v):.1f} per cent, {sum(99.5 < x < 100.5 for x in v)} within half a per cent of 100')
