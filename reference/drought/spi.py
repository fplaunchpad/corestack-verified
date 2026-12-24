"""Runs CoRE Stack's get_spi on 40 random places, for one 2022 window and one 2023 window.

Usage: python spi.py BACKEND_GIT KEY.json REVISION ..."""
import ast, subprocess, json, sys, random, ee
repo, key = sys.argv[1:3]
info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
def source(rev): return subprocess.run(['git','-C',repo,'show',rev+':computing/drought/generate_layers.py'],capture_output=True,text=True,check=True).stdout
base = dict(ee=ee, chirps=ee.ImageCollection('UCSB-CHG/CHIRPS/DAILY').select('precipitation'), chirps_available_from_year=1981)
need = ('get_spi','get_day_of_year','date2str','concat','rename_column')
revs = sys.argv[3:]
rng = random.Random(5); pts = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([rng.uniform(74.5,83), rng.uniform(13,26)]).buffer(3000)) for _ in range(40)])
for date in ('2022-07-10','2023-08-20'):
    out = []
    for text in map(source, revs):
        env = dict(base, current_year=int(date[:4]))
        for n in ast.walk(ast.parse(text)):
            if isinstance(n, ast.FunctionDef) and n.name in need: exec(compile(ast.Module([n],[]),'x','exec'),env)
        r = env['get_spi'](ee.Date(date), pts).getInfo()['features']
        out.append([next((v for k, v in f['properties'].items() if k.startswith('spi_')), None) for f in r])
    for name, v in zip(revs, out):
        v = sorted(x for x in v if x is not None); print(date, name, 'n', len(v), 'min %.2f median %.2f max %.2f' % (v[0], v[len(v)//2], v[-1]), 'below -1.5:', sum(x < -1.5 for x in v), 'above 0:', sum(x > 0 for x in v))
