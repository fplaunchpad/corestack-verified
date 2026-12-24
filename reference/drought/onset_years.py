"""Monsoon onset from CoRE Stack's `get_monsoon_on_set_date` for several years at the same places.
Usage: onset_years.py REPO KEY. Nothing is exported."""
import ast, collections, concurrent.futures as cf, datetime as D, json, subprocess, sys, ee
repo, key = sys.argv[1:3]
info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
src = subprocess.run(['git', '-C', repo, 'show', 'd5cdc25d:computing/drought/generate_layers.py'], capture_output=True, text=True, check=True).stdout
PLACES = {'Chintamani': (78.05, 13.4), 'Jalgaon': (75.6, 21.0), 'Tharad': (71.6, 24.4), 'Raipur': (81.6, 21.2), 'Patna': (85.1, 25.6), 'Lucknow': (80.9, 26.9)}
YEARS = (2009, 2014, 2017, 2018, 2019, 2020, 2021, 2022)
def onset(job):
    name, year = job
    env = dict(ee=ee, current_year=year, chirps_available_from_year=1981, chirps=ee.ImageCollection('UCSB-CHG/CHIRPS/DAILY').select('precipitation'))
    f = next(n for n in ast.walk(ast.parse(src)) if isinstance(n, ast.FunctionDef) and n.name == 'get_monsoon_on_set_date')
    exec(compile(ast.Module([f], []), 'x', 'exec'), env)
    x, y = PLACES[name]; roi = ee.FeatureCollection([ee.Feature(ee.Geometry.Rectangle([x-.1, y-.1, x+.1, y+.1]))])
    d = ee.Date(env['get_monsoon_on_set_date'](year, roi)).format('YYYY-MM-dd').getInfo()
    p = ee.Geometry.Point([x, y]); r = ee.ImageCollection('UCSB-CHG/CHIRPS/DAILY').filterDate(d, ee.Date(d).advance(28, 'day')).sum().reduceRegion(ee.Reducer.first(), p, 5566).getInfo()
    return d, round(r['precipitation'])
jobs = [(n, y) for n in PLACES for y in YEARS]
with cf.ThreadPoolExecutor(3) as pool: got = dict(zip(jobs, pool.map(onset, jobs)))
for n in PLACES: print(f'{n:11}', ' '.join(got[n, y][0] for y in YEARS), '| rain in the next 28 days', [got[n, y][1] for y in YEARS])
