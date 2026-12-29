"""Runs the project's own functions on Earth Engine, on made-up images, against the rule; and a few more facts."""
import datetime, random, sys, ee
from earth import ask, begin, found, image, images, look, total, DAY
import project, rule as r
begin(); R = ee.Reducer; N = None; rng = random.Random(4); P = ee.Geometry.Point([77.5, 13.5]); BOX = P.buffer(5000).bounds()
T0 = 1656633600000; day = lambda t: t * DAY + T0
def near(a, b, e=1e-6): return (a is None and b is None) or (a is not None and b is not None and abs(a - b) <= e)
def stack(c, band):
    """the values of one band of all images of a collection at the point, in order"""
    return ee.Dictionary({'t': c.aggregate_array('system:time_start'), 'v': c.toList(100).map(lambda i: ee.Image(i).select(band).unmask(-9999).reduceRegion(R.first(), P, 1000).get(band))})
def clean(a): return [None if v == -9999 else v for v in a['v']]
wanted = sys.argv[1:]
def part(k): return not wanted or k in wanted
H = project.module('computing/misc/hls_interpolated_ndvi.py'); C = project.module('computing/lulc/utils/cropping_frequency.py'); S = project.module('computing/lulc/utils/cropland.py'); B = project.module('computing/plantation/utils/harmonized_ndvi.py')

if part('quality'):
    cases = {'own value': (.5, .1, 3), 'QA 0': (N, .3, 0), 'QA 1': (N, .3, 1), 'QA 2': (N, .3, 2), 'QA 3': (N, .3, 3), 'no QA': (N, .3, N), 'QA 1.5': (N, .3, 1.5), 'no MODIS, QA 0': (N, N, 0), 'nothing': (N, N, N)}
    model = ee.Image([1, 0]).rename(['scale', 'offset']).toDouble(); out = {}
    for k, (l, m, q) in cases.items():
        i = image(l, day(0), 'float', 'NDVI_lsc').addBands(image(m, band='NDVI_modis')).addBands(image(q, band='SummaryQA_modis'))
        for f, X in (('hls', H), ('lulc', C), ('plant', B)):
            g = X.gapfillLSM(model, 'NDVI_lsc', 'NDVI_modis')(i); g = ee.Image(g).set('system:time_start', day(0)); out[f'{k}, {f}, mark'] = g.select('SummaryQA'); out[f'{k}, {f}, kept'] = ee.Image(X.mask_low_QA(g)).select('gapfilled_NDVI_lsc')
    names = list(out); got = ask('quality marks', lambda: ee.Image.cat([out[k].rename(f'b{i}') for i, k in enumerate(names)]).reduceRegion(R.first(), P, 1000))
    if isinstance(got, dict):
        for i, k in enumerate(names): print(k, got[f'b{i}'])

if part('line'):
    for f, X, go in (('hls', H, H.interpolate_timeseries), ('lulc', C, C.interpolate_timeseries), ('plant', B, B.interpolate_timeseries), ('radar', S, S.interpolate_sar_timeseries)):
        days = [0]
        for _ in range(17): days.append(days[-1] + rng.choice([16, 16, 14, 40, 60, 61, 120, 121]))
        vals = [N if rng.random() < .6 else rng.randint(-200, 900) for _ in days]; vals[0] = N; vals[-1] = N
        ims = [image(None if v is N else v / 1000, day(t), 'float', 'VV' if f == 'radar' else 'x') for t, v in zip(days, vals)]
        ims = [i.addBands(i.multiply(2).rename('VH')).set('system:time_start', day(t)) if f == 'radar' else i.addBands(ee.Image(1).rename('SummaryQA')).set('system:time_start', day(t)) for t, i in zip(days, ims)]
        got = ask(f'line, {f}', lambda: stack(ee.ImageCollection(go(ee.ImageCollection.fromImages(ims))), 'VV' if f == 'radar' else 'x'))
        want = r.by_line(days, vals, 120, a=1000)                       # millionths
        if isinstance(got, dict):
            g = clean(got); bad = [(d, v, a, w) for d, v, a, w in zip(days, vals, g, want) if not near(None if a is None else a * 1e6, w[0], 1)]
            print(f'{f}: {len(days)} dates, {sum(v is N for v in vals)} gaps, ways {sorted({w[1] for w in want})}, longest {max(w[2] for w in want)} days, different {len(bad)}', bad)

if part('radar'):
    # VV on days 0, 16, 32; VH only on days 0 and 32: what does the gap of VH become?
    def two(v, h, t): return image(v, day(t), 'double', 'VV').addBands(image(h, band='VH')).set('system:time_start', day(t))
    got = ask('radar, VH missing where VV is there', lambda: stack(ee.ImageCollection(S.interpolate_sar_timeseries(ee.ImageCollection.fromImages([two(-10, -20, 0), two(-10, N, 16), two(-10, N, 32), two(-10, -12, 64)]))), 'VH'))
    print('VH -20, gap, gap, -12 with VV everywhere gives', got if isinstance(got, str) else clean(got), 'rule', r.by_line([0, 16, 32, 64], [-20, N, N, -12], 120, a=1000))
    got = ask('radar, windows', lambda: stack(S.Get_S1_16Day_VV_VH_TimeSeries('2022-07-01', '2022-09-30', ee.ImageCollection.fromImages([two(v, v, t) for v, t in ((-10, 0), (-20, 0), (-12, 15), (-7, 16), (N, 48), (-9, 80))])), 'VV'))
    print('windows of radar', got if isinstance(got, str) else ([(t - T0) / DAY for t in got['t']], clean(got)))
    one = lambda y: ee.ImageCollection('COPERNICUS/S1_GRD').filterBounds(ee.Geometry.Rectangle([76, 13, 78, 15])).filterDate(f'{y}-07-01', f'{y + 1}-07-01').filter(ee.Filter.eq('instrumentMode', 'IW'))
    ask('radar images of a year in 76-78 E 13-15 N, and those without VH', lambda: ee.List([[y, one(y).size(), one(y).filter(ee.Filter.listContains('transmitterReceiverPolarisation', 'VH').Not()).size()] for y in range(2015, 2025)]))

if part('windows'):
    # an image every fifth day over two years, whose value is its day; the project first keeps those before the end date
    every = images(list(range(2, 760, 5)), [day(t) for t in range(2, 760, 5)], 'float').map(lambda i: i.rename('NDVI').copyProperties(i, ['system:time_start']))
    series = [(day(t), t) for t in range(2, 760, 5)]
    for name, X, a, b, step in (('hls 14', H, '2022-07-01', '2023-06-30', 14), ('hls 16', H, '2022-07-01', '2023-06-30', 16), ('lulc', C, '2022-07-01', '2023-06-30', None), ('plant', B, '2022-07-01', '2023-06-30', None)):
        c = ee.ImageCollection(every).filterDate(a, b); more = (step,) if step else ()
        got = ask(f'windows, {name}', lambda: stack(X.Get_LS_16Day_NDVI_TimeSeries(a, b, c, BOX, *more), 'NDVI'))
        w = r.steps(r.first_of(2022, 7), r.first_of(2023, 7) - 1, step or 16, 16, 'cut'); want = [r.figure(r.inside(series, x), 'percentile', a=2) for x in w]
        if isinstance(got, dict):
            g = clean(got); print(name, len(g), len(w), 'different', [(x, y) for x, y in zip(g, want) if not near(None if x is None else 2 * x, y[0])], 'last', g[-3:], 'images in the last three', [x[2] for x in want[-3:]], 'last date', datetime.datetime.fromtimestamp(got['t'][-1] / 1000, datetime.UTC).date())
print('requests', total())
