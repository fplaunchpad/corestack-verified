"""Land without a land cover class, and the fixed pixel area, in CoRE Stack's Earth Engine runoff.

Usage: python land_cover_gaps.py BACKEND_GIT KEY.json [REVISION]
With a revision, it also runs the code of that revision.
24 random 2 km squares, the eight fortnights from 1 July 2020. Nothing is exported."""
import ast, concurrent.futures as cf, datetime, json, math, random, subprocess, sys
import ee
repo, key, *revision = sys.argv[1:]
info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
show = lambda p, rev='d5cdc25d': subprocess.run(['git', '-C', repo, 'show', rev+':'+p], capture_output=True, text=True, check=True).stdout
code = show('computing/mws/run_off.py')
const = {n.targets[0].id: n.value.value for n in ast.parse(show('utilities/constants.py')).body if isinstance(n, ast.Assign) and isinstance(n.value, ast.Constant) and isinstance(n.targets[0], ast.Name)}
def swap(t, a, b): assert t.count(a) == 1, a; return t.replace(a, b)
mode = 'dwComposite = classification.reduce(ee.Reducer.mode())'
filled = swap(code, mode, mode + ".unmask(lulc_img.filterDate('2020-01-01', '2020-12-31').select('label').reduce(ee.Reducer.mode()))")
area = swap(code, '"p*30*30", {"p": total.select("runoff_sum")}', '"p*a", {"p": total.select("runoff_sum"), "a": ee.Image.pixelArea()}')
versions = {'as it is': code, 'gaps filled': filled, 'pixel area': area} | {r: show('computing/mws/run_off.py', r) for r in revision}
rng = random.Random(8); places = [(rng.uniform(75, 82), rng.uniform(15, 25)) for _ in range(24)]
roi = ee.FeatureCollection([ee.Feature(ee.Geometry.Polygon([[[x, y], [x+.02, y], [x+.02, y+.02], [x, y+.02]]]), {'uid': str(i)}) for i, (x, y) in enumerate(places)])
def run(text, start):
    got = {}
    env = dict(const, ee=ee, math=math, datetime=datetime, export_vector_asset_to_gee=lambda fc, *a: got.update(fc=fc))
    for n in ast.parse(text).body:
        if isinstance(n, ast.FunctionDef) and n.name == 'generate_run_off': exec(compile(ast.Module([n], []), 'run_off', 'exec'), env)
    end = datetime.date.fromisoformat(start)+datetime.timedelta(14)
    env['generate_run_off'](roi, '', '', start, str(end), False)
    return {f['properties']['uid']: f['properties'][start] for f in got['fc'].getInfo()['features']}
STARTS = [str(datetime.date(2020, 7, 1)+datetime.timedelta(14*i)) for i in range(8)]
jobs = {(s, k): (t, s) for s in STARTS for k, t in versions.items()}
with cf.ThreadPoolExecutor(3) as pool: out = dict(zip(jobs, pool.map(lambda j: run(*j), jobs.values())))
dw = ee.ImageCollection(const['LAND_COVER_CLASSIFICATION_10_METER'])
wide = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([rng.uniform(75, 82), rng.uniform(15, 25)]), {'uid': str(i)}) for i in range(300)])
for s in STARTS:
    img = dw.filterDate(s, str(datetime.date.fromisoformat(s)+datetime.timedelta(14))).select('label').reduce(ee.Reducer.mode()).mask().unmask(0).rename('seen')
    v = [f['properties']['first'] for f in img.reduceRegions(wide, ee.Reducer.first(), 30).getInfo()['features'] if 'first' in f['properties']]
    print(s, len(v), 'points, without a class:', sum(x == 0 for x in v), 'without runoff in the squares:', [sum(out[s, k][str(i)] == 0 for i in range(len(places))) for k in versions])
total = {k: [sum(out[s, k][str(i)] for s in STARTS) for i in range(len(places))] for k in versions}
for k, v in total.items(): print(f'{k:9} mean {sum(v)/len(v):.1f} mm, {sum(x > 0 for x in v)} places with runoff', [round(x) for x in v])
