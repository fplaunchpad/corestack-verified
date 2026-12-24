"""One monsoon season of real rain at Chintamani points, under both rules.

Usage: python season.py BACKEND_GIT KEY.json WORKDIR LAYER.json [YEAR]
Rain is real. Land is assumed: cropland, slope 0.03, each soil group in turn."""
import datetime, json, pathlib, sys
from concurrent.futures import ThreadPoolExecutor
import ee, source
from compare import definition, on_earth_engine
repo, key, work, layer = sys.argv[1:5]; year = int(sys.argv[5]) if len(sys.argv) > 5 else 2020
ex = source.gee_expressions(repo); gee = source.gee_local(ex); chain = source.chain_local(ex)
info = json.load(open(key))
ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])

def middle(g):
    xs, ys = [], []
    def walk(c):
        if isinstance(c[0], (int, float)): xs.append(c[0]); ys.append(c[1])
        else: [walk(d) for d in c]
    walk(g['coordinates']); return [(min(xs)+max(xs))/2, (min(ys)+max(ys))/2]
fs = sorted(json.load(open(layer))['features'], key=lambda f: f['properties']['uid'])
pick = [fs[round(i*(len(fs)-1)/11)] for i in range(12)]
points = {f['properties']['uid']: middle(f['geometry']) for f in pick}

first, last = datetime.date(year, 7, 1), datetime.date(year, 10, 31)
start = first-datetime.timedelta(days=5); n = (last-start).days+1
hourly = ee.ImageCollection('JAXA/GPM_L3/GSMaP/v6/operational').select('hourlyPrecipRate')
def day(k):
    a = ee.Date(start.isoformat()).advance(k, 'day'); c = hourly.filterDate(a, a.advance(1, 'day'))
    return c.sum().rename('rain').addBands(ee.Image.constant(c.size()).rename('hours')).set('k', k)
fc = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(p), {'uid': u}) for u, p in points.items()])
def sample(k):
    im = ee.Image(day(ee.Number(k)))
    return im.reduceRegions(fc, ee.Reducer.first(), 11132).map(lambda f: f.set('k', k))
def fetch(lo):
    ks = ee.List.sequence(lo, min(lo+7, n-1))
    return ee.FeatureCollection(ks.map(sample)).flatten().reduceColumns(ee.Reducer.toList(4), ['uid', 'k', 'rain', 'hours']).get('list').getInfo()
cache = pathlib.Path(work)/f'rain-{year}.json'
if not cache.exists():
    with ThreadPoolExecutor(2) as pool: cache.write_text(json.dumps([r for part in pool.map(fetch, range(0, n, 8)) for r in part]))
got = json.loads(cache.read_text()); assert len(got) == n*len(points)
rain = {u: [None]*n for u in points}; hours = set()
for u, k, r, h in got: rain[u][int(k)] = r; hours.add(h)
assert all(v is not None for r in rain.values() for v in r)
print(f'{first} to {last}, {len(points)} points, hourly images per day {sorted(hours)}')
print('Season rain, mm:', ', '.join(f'{sum(r[5:]):.0f}' for r in rain.values()))
print('Distinct rain series:', len({tuple(r) for r in rain.values()}))

VARIANTS = ('definition', 'Earth Engine window only', 'Earth Engine formula only', 'Earth Engine')
total = {}; heavy = []
for soil, name in zip((1, 2, 3, 4), 'ABCD'):
    s = chain(soil, 4, 0.03)
    for u, r in rain.items():
        five = [(r[d], sum(r[d-5:d]), *s) for d in range(5, n)]
        four = [(r[d], sum(r[d-3:d+1]), *s) for d in range(5, n)]
        a, b = (sum(v) for v in (definition(five, work), definition(four, work)))
        total[name, u] = (a, b, sum(gee(*c) for c in five), sum(gee(*c) for c in four))
        if name == 'C': heavy += four
print('\nSeason runoff in mm, mean over points (range)')
for name in 'ABCD':
    print('Soil', name)
    for i, v in enumerate(VARIANTS):
        x = [total[name, u][i] for u in points]; m = sum(x)/len(x); base = sum(total[name, u][0] for u in points)/len(x)
        print(f'  {v:27} {m:7.1f}  ({min(x):.1f} to {max(x):.1f})  {m/base-1:+.0%}' if base else f'  {v:27} {m:7.1f}')
worst = sorted(heavy, key=lambda c: -c[0])[:40]
server, _ = on_earth_engine(key, ex, worst, [(3, 4, .03)])
print(f'\nServer check on the 40 wettest point-days, soil C: largest difference {max(abs(x-gee(*c)) for x, c in zip(server, worst)):.2g} mm')
c = [(d, r) for r in rain.values() for d in range(5, n) if r[d] > 1]
print('Rain days above 1 mm:', len(c), '; condition changes with the window on', sum((lambda x, y: (x > 35)+(x > 52.5) != (y > 35)+(y > 52.5))(sum(r[d-5:d]), sum(r[d-3:d+1])) for d, r in c))
