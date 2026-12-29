"""Runs the monthly and the yearly functions of the project on Earth Engine, on made-up images, against the rule; and a few more facts."""
import random, sys, ee
from earth import ask, begin, image, images, look, total, DAY
import project, rule as r
from facts_rank import rank
begin(); R = ee.Reducer; N = None; rng = random.Random(5); P = ee.Geometry.Point([77.5, 13.5]); BOX = P.buffer(5000).bounds()
wanted = sys.argv[1:]
def part(k): return not wanted or k in wanted
def near(a, b, e=1.001): return (a is None and b is None) or (a is not None and b is not None and abs(a - b) <= e)


class Has:
    """ee.ImageCollection or ee.FeatureCollection, in which some names stand for collections that are made up"""
    def __init__(self, real, **table): self.real, self.table = real, table
    def __call__(self, x, *a): return self.table[x] if isinstance(x, str) and x in self.table else self.real(x, *a)
    def __getattr__(self, k): return getattr(self.real, k)


class Library:
    """the library ee with a few made-up collections"""
    def __init__(self, table, fields): self.ImageCollection, self.FeatureCollection = Has(ee.ImageCollection, **table), Has(ee.FeatureCollection, **fields)
    def __getattr__(self, k): return getattr(ee, k)


ZONES = {'AEZ': ee.FeatureCollection([ee.Feature(BOX, {'ae_regcode': 1})])}
def hazard(path, name, table, *a):
    m = project.module('computing/hazards/' + path); kept = []; m.ee = Library(table, ZONES); m.ee_initialize = lambda *x: None; m.is_gee_asset_exists = lambda x: False
    m.export_raster_asset_to_gee = lambda i, *x, **y: kept.append(i); getattr(m, name)(*a); return kept[0]
def at(i): return i.reduceRegion(R.first(), P, 1000)

if part('few'):
    ask('small facts', lambda: ee.Dictionary({'combine without overwrite keeps the first': ee.Dictionary({'a': 1}).combine(ee.Dictionary({'a': 2, 'b': 3}), False), 'numbers': at(ee.Image.cat([ee.Image(0).divide(0).rename('0 by 0'), ee.Image(1).divide(0).rename('1 by 0'), ee.Image(0).expression('(b(0)-0)/(b(0)-0)').rename('0 by 0 in an expression'),
        ee.Image([.4, -.01]).rename(['n', 'r']).normalizedDifference(['n', 'r']).rename('negative red'), ee.Image([0, 0]).rename(['n', 'r']).normalizedDifference(['n', 'r']).rename('nd of 0 and 0'), ee.Image([.4, 0]).rename(['n', 'r']).normalizedDifference(['n', 'r']).rename('nd of red 0'), image(6, kind='float').pow(2).add(image(8, kind='float').pow(2)).sqrt().gt(10).rename('6 and 8 above 10')])),
        'mode of 1000, 500 times 7 and 500 times 0': ee.List([7, 0]).cat(ee.List([7, 0])).cat(ee.List.sequence(1, 996).map(lambda k: ee.Number(k).mod(2).multiply(7))).reduce(R.mode()), 'mode of 1001, 501 times 7': ee.List.sequence(1, 1001).map(lambda k: ee.Number(k).mod(2).multiply(7)).reduce(R.mode()),
        'mode of 3000, classes 0 to 8, class 5 once more': ee.List.sequence(0, 2996).map(lambda k: ee.Number(k).mod(9)).add(5).reduce(R.mode())}))

if part('exact'):
    ns = list(range(60, 100))
    got = ask('exact up to, wide', lambda: ee.List([ee.List.sequence(1, n).map(lambda k: ee.Number(2).pow(ee.Number(k).multiply(37).mod(101))).reduce(R.median().combine(R.percentile([95]), None, True)) for n in ns]))
    if isinstance(got, list): print('wrong for', [(n, k) for n, g in zip(ns, got) for k, p in (('median', 50), ('p95', 95)) if abs(g[k] / rank([2. ** (i * 37 % 101) for i in range(1, n + 1)], p) - 1) > 1e-9])

if part('pet'):
    # composites of 8 days over 14 months and more, in 0.1 mm for 8 days; those of October and November have no value, one is above the largest valid number
    days = [r.first_of(y, 1) + 8 * k for y in (2021, 2022, 2023) for k in range(46)]
    vals = [N if r.first_of(2022, 10) <= d < r.first_of(2022, 12) else 32761 if d == r.first_of(2022, 7) + 5 else rng.randint(150, 600) for d in days]
    c = images(vals, [d * DAY for d in days], 'int').map(lambda i: i.rename('PET').copyProperties(i, ['system:time_start']))
    m = project.module('computing/et_downscale/helper.py'); q = project.module('computing/et_downscale/pet.py'); q.ee = Library({'made': c}, {})
    got = ask('monthly PET with its gaps filled', lambda: at(q.build_pet_stack(BOX, 2022, 'made', ee.Projection('EPSG:4326').atScale(30))))
    w = r.months(2022, 6, 14); own = [r.spans([(d, r.valid(v, 0, 32700), 8) for d, v in zip(days, vals)], x, 'start', 'mean', a=1000)[0] for x in w]; mid = [x[0] + 15 for x in w]; want = r.by_mean(mid, own, 45, 45)
    if isinstance(got, dict): g = [got[f'PET_{k:02}'] for k in range(1, 13)]; print('PET, thousandths', [None if v is None else round(v * 1000, 1) for v in g]); print('rule            ', [x[0] for x in want[1:13]]); print('different', [k for k in range(12) if not near(None if g[k] is None else g[k] * 1000, want[k + 1][0])], 'gaps', [k for k in range(14) if own[k] is N])
    D = project.module('computing/hazards/generate_spei/download_base_datasets.py'); F = ee.FeatureCollection([ee.Feature(BOX)])
    rain = images([10, N, 7, 5, 9], [r.first_of(2022, 7) * DAY - 1, r.first_of(2022, 7) * DAY, r.first_of(2022, 7) * DAY + 1, r.first_of(2022, 8) * DAY - 1, r.first_of(2022, 8) * DAY], 'float').map(lambda i: i.rename('precipitation').copyProperties(i, ['system:time_start']))
    label = lambda i: i[0]
    print('two requests more for the labels'); ask('monthly sums for SPEI', lambda: ee.Dictionary({'rain': at(label(D.make_chirps_image(rain, F, ee.Date('2022-07-01'), 'monthly'))), 'PET of April 2024': at(label(D.make_modis_pet_image(images([40] * 46, [(r.first_of(2024, 1) + 8 * k) * DAY for k in range(46)]).map(lambda i: i.rename('PET').copyProperties(i, ['system:time_start'])), F, ee.Date('2024-04-01'), 'monthly')))}))

if part('month'):
    # made-up Landsat scenes: near infrared, red, quality; two on one day, one with a cloud (bit 3), one on the first moment of August
    a, b = r.first_of(2022, 7), r.first_of(2022, 8); s = [(a * DAY - 1, 20000, 9000, 0), (a * DAY, 20000, 10000, 0), ((a + 9) * DAY, 16000, 10000, 0), ((a + 9) * DAY, 24000, 9000, 0), ((a + 20) * DAY, 14000, 13000, 8), (b * DAY - 1, 18000, 8000, 0), (b * DAY, 9000, 8800, 0)]
    c = ee.ImageCollection.fromImages([ee.Image([n, d, q, 0]).toInt().rename(['SR_B5', 'SR_B4', 'QA_PIXEL', 'QA_RADSAT']).set('system:time_start', t) for t, n, d, q in s]); project.module('computing/et_downscale/helper.py'); G = project.module('computing/et_downscale/gpp.py')
    got = ask('monthly NDVI', lambda: at(G.make_raw_monthly_ndvi(ee.Date('2022-07-01'), 1, c, ee.Projection('EPSG:4326').atScale(30)))); six = lambda x: round((x * .0000275 - .2) * 10**6)
    print('monthly NDVI', got, 'rule', r.figure(r.inside([(t, N if q else r.difference(six(n), six(d))) for t, n, d, q in s], (a, b)), 'mean'))

ys = range(2004, 2025)
def dates(y, n): a, b = r.year(y); return sorted(rng.sample(range(a, b), n - 2) + [a, b - 1])
def compare(name, got, want):
    if isinstance(got, dict): bad = [(k, got.get(k), w) for k, w in want.items() if not near(got.get(k), None if w is None else w / 1e6, 2e-6)]; print(name, len(want), 'figures, different', len(bad), bad[:4])

if part('rain'):
    s = []
    for y in range(2000, 2025): s += [(d, rng.choice([0, 0, 1000, 1001, rng.randint(1100, 90000), rng.randint(1100, 90000)])) for d in dates(y, 5)]
    s = [(d, N if rng.random() < .1 else v) for d, v in s]; late = r.year(2010); s = [(d, N if late[0] <= d < late[1] else v) for d, v in s]
    c = images([None if v is N else v / 1000 for _, v in s], [d * DAY for d, _ in s], 'double').map(lambda i: i.rename('precipitation').copyProperties(i, ['system:time_start']))
    got = ask('heavy rain, the whole function', lambda: at(hazard('rainfall_sensitivity/export_rainfall_index.py', 'rainfall_index', {'UCSB-CHG/CHIRPS/DAILY': c}, 1, 2004, 2024)))
    t = [(d * DAY, v) for d, v in s]; p95 = r.figure(r.inside(t, (r.first_of(2000, 7), r.first_of(2025, 7))), 'percentile', limit2=2000, p=95, a=2); print('p95, twice', p95); want = {}
    for y in ys:
        v = r.inside(t, r.year(y)); z = dict(no_value='zero', none_kept='zero')
        want |= {f'Hm_{y}': r.figure(v, 'sum', p95[0], a=1000, **z)[0], f'heavyDays_{y}': r.figure(v, 'count', p95[0], a=10**6, **z)[0], f'heavyAvg_{y}': r.figure(v, 'mean', p95[0], a=1000, **z)[0], f'maxDay_{y}': r.figure(v, 'largest', a=1000, no_value='zero')[0]}
    compare('rain', got, want); print('a year without any value, 2010-11', {k: got[k] for k in got if k.endswith('2010')} if isinstance(got, dict) else '')

if part('fire'):
    s = []
    for y in ys: s += [(d, rng.choice([N, N, 0, 299, 300, 301, rng.randint(1, 5000)])) for d in dates(y, 6)]
    c = images([v for _, v in s], [d * DAY for d, _ in s], 'int').map(lambda i: i.rename('MaxFRP').copyProperties(i, ['system:time_start']))
    got = ask('fire, the whole function', lambda: at(hazard('forestfire_sensitivity/export_fire_index.py', 'fire_index', {'MODIS/061/MOD14A1': c}, 1, 2004, 2024))); t = [(d * DAY, v) for d, v in s]; want = {}
    for y in ys:
        v = r.inside(t, r.year(y)); z = dict(no_value='zero', none_kept='zero')
        want |= {f'FRP_{y}': r.figure(v, 'sum', 600, a=10**5, **z)[0], f'fireDays_{y}': r.figure(v, 'count', 600, a=10**6, **z)[0], f'fireAvg_{y}': r.figure(v, 'mean', 600, a=10**5, **z)[0], f'maxFRP_{y}': r.figure(v, 'largest', a=10**5, no_value='zero')[0]}
    compare('fire', got, want)

if part('wind'):
    s = []
    for y in ys: s += [(d, rng.choice([(6, 8), (0, 10), (-6, 8.001), (N, N), (3, 4), (rng.uniform(-20, 20), rng.uniform(-20, 20))])) for d in dates(y, 5)]
    late = r.year(2010); s = [(d, (N, N) if late[0] <= d < late[1] else v) for d, v in s]; s = [(d, tuple(None if x is N else round(x, 6) for x in v)) for d, v in s]
    c = ee.ImageCollection.fromImages([image(u, d * DAY, 'double', 'u_component_of_wind_10m').addBands(image(v, None, 'double', 'v_component_of_wind_10m')).set('system:time_start', d * DAY) for d, (u, v) in s])
    got = ask('wind, the whole function', lambda: at(hazard('high_wind_sensitivity/export_max_wind_index.py', 'max_wind_index', {'ECMWF/ERA5_LAND/HOURLY': c}, 1, 2004, 2024))); six = lambda x: None if x is None else round(x * 10**6)
    t = [(d * DAY, r.speed(six(u), six(v))) for d, (u, v) in s]; want = {}
    for y in ys: v = r.inside(t, r.year(y)); want |= {f'WSmax_{y}': r.figure(v, 'largest')[0], f'WShoursGT_{y}': r.figure(v, 'count', 20 * 10**6, a=10**6, none_kept='zero')[0], f'WSmeanGT_{y}': r.figure(v, 'mean', 20 * 10**6)[0]}
    compare('wind', got, want); print({k: got.get(k) for k in got if k.endswith('2010')} if isinstance(got, dict) else '')
print('requests', total())
