import ast, subprocess, json, sys, random, ee
repo, key = sys.argv[1:3]
info = json.load(open(key)); ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
src = subprocess.run(['git','-C',repo,'show','d5cdc25d:computing/drought/generate_layers.py'],capture_output=True,text=True,check=True).stdout
env = dict(ee=ee, current_year=2023)
for n in ast.walk(ast.parse(src)):
    if isinstance(n, ast.FunctionDef) and n.name in ('calculate_weight','get_day_of_year'): exec(compile(ast.Module([n],[]),'x','exec'),env)
for c in ('MODIS/061/MOD16A2GF','MODIS/061/MOD16A2','MODIS/006/MOD16A2'):
    try:
        i = ee.ImageCollection(c).filterDate('2023-06-20','2023-07-20'); print(c, ee.List(i.toList(3).map(lambda x: ee.List([ee.Image(x).get('system:index'), ee.Date(ee.Image(x).get('system:time_start')).format('Y-MM-dd'), ee.Date(ee.Image(x).get('system:time_end')).format('Y-MM-dd HH:mm')]))).getInfo())
    except Exception as e: print(c, str(e)[:120])
s = env['get_day_of_year'](ee.Date('2023-07-02'))
print('weights', ee.Dictionary({d: env['calculate_weight'](ee.Date(d), s, s.add(28)) for d in ('2023-06-26','2023-07-04','2023-07-12','2023-07-20','2023-07-28','2023-08-05')}).getInfo())
# Sum of ET and of PET over a window, with their weights and with days that each image really covers.
rng = random.Random(5); pts = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([rng.uniform(74.5,83), rng.uniform(13,26)]).buffer(2500), {'i': i}) for i in range(60)])
col = ee.ImageCollection('MODIS/061/MOD16A2GF').select(['ET','PET'])
import datetime as D
rows = []
for a in ('2023-06-18','2023-07-16','2023-08-13','2023-09-10'):
    a0 = D.date.fromisoformat(a); doy = (a0-D.date(2023,1,1)).days
    images = [D.date(2023,1,1)+D.timedelta(8*k) for k in range(46)]
    true = {d: sum(0 <= (d+D.timedelta(j)-a0).days < 28 for j in range(8))/8 for d in images}
    s = env['get_day_of_year'](ee.Date(a))
    cand = [d for d in images if 0 <= (d-a0).days <= 35]
    w = ee.List([env['calculate_weight'](ee.Date(str(d)), s, s.add(28)) for d in cand]).getInfo()
    theirs = dict(zip(cand, w))
    def mai(ws):
        t = ee.ImageCollection([ee.Image(col.filterDate(str(d), str(d+D.timedelta(1))).first()).toDouble().multiply(x).toDouble() for d, x in ws.items() if x]).sum()
        return t
    r = mai(theirs).rename(['e1','p1']).addBands(mai(true).rename(['e2','p2'])).reduceRegions(pts, ee.Reducer.sum(), 500).getInfo()['features']
    q = lambda f, k: 100*f['properties'][f'e{k}']/f['properties'][f'p{k}'] if f['properties'].get(f'p{k}') else None
    rows += [(a, q(f, 1), q(f, 2)) for f in r]
    print(a, 'theirs', {str(k)[5:]: v for k, v in theirs.items()}, 'true', {str(k)[5:]: v for k, v in true.items() if v})
rows = [r for r in rows if None not in r]; cls = lambda v: sum(v > t for t in (25, 50))
d = sorted(abs(x-y) for _, x, y in rows)
print(len(rows), 'median difference', round(d[len(d)//2],2), 'largest', round(d[-1],1), 'points; class differs', sum(cls(x) != cls(y) for _, x, y in rows))
for a in sorted({r[0] for r in rows}): q=[x-y for b,x,y in rows if b==a]; print(a, len(q), 'mean of theirs minus true', round(sum(q)/len(q),2))

ch = ee.ImageCollection('UCSB-CHG/CHIRPS/DAILY')
s = env['get_day_of_year'](ee.Date('2023-06-12'))
days = ee.List.sequence(s, s.add(28)); one = lambda n: ch.filter(ee.Filter.calendarRange(2023, 2023, 'year')).filter(ee.Filter.calendarRange(n, n, 'day_of_year')).first().date().format('Y-MM-dd')
print('28-day rainfall window', ee.List([days.size(), one(days.get(0)), one(days.get(-1))]).getInfo())
a = ee.Date('2023-06-04'); print('onset search reads', ch.filterDate(a, a.advance(6, 'day')).size().getInfo(), 'days')
