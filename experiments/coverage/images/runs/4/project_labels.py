"""Entries 87 to 92: the project's own functions on made-up images, against rule.py. One cell for each case.
Without a word it does all but the month without radar, which `water radar` adds."""
from made import *
import itertools, random, rule as r
begin(); N = None; rng = random.Random(4); want_part = sys.argv[1:]
def part(k): return not want_part or k in want_part
YEAR = ('2022-07-01', '2023-06-30'); from datetime import datetime, timezone
def ms(day): return int(datetime.fromisoformat(day).replace(tzinfo=timezone.utc).timestamp() * 1000)
def s2(ndvi, ndwi, when='2022-10-01'):
    """an image of Sentinel-2 whose two indices are these, in thousandths: near infrared 1 in 10,000 parts, red and green from it. A second image is without a value"""
    from fractions import Fraction as F
    nir = 3000; other = lambda v, sign: None if v is N else nir * (1000 - sign * v) / (1000 + sign * v)
    b = ee.Image.cat([row([nir] * len(ndvi), 'B8'), row([other(v, 1) for v in ndvi], 'B4'), row([other(v, -1) for v in ndwi], 'B3'), row([0] * len(ndvi), 'QA60', 'Int')]).toFloat().addBands(row([0] * len(ndvi), 'QA60', 'Int'), None, True)
    return b.set({'system:time_start': ms(when), 'CLOUDY_PIXEL_PERCENTAGE': 5})
def dw(vals, day='2022-12-01'): return ee.Image.cat([row(vals, 'label', 'Int'), row([0] * len(vals), 'water'), row([0] * len(vals), 'built'), row([0] * len(vals), 'bare'), row([0] * len(vals), 'shrub_and_scrub')]).set('system:time_start', ms(day))
def check(name, got, want):
    if isinstance(got, str): print(name, got); return
    bad = [(k, g, w) for k, (g, w) in enumerate(zip(got[0], want)) if g != w]; print(name, len(want), 'cells, different', len(bad), bad[:6])
none = lambda: ee.ImageCollection([row([0], 'label')]).filter(ee.Filter.eq('nothing', 1))

if part('built'):
    c = list(itertools.product([6, 5, 7, 0, N], [N, 200, 249, 251, 300], [N, 100, 499, 501, 600])); D, W, V = zip(*c); t = {S2: ee.ImageCollection([s2(V, W)]), DW: ee.ImageCollection([dw(D)])}
    got = ask_row('88, built-up', lambda: code('computing/lulc/utils/built_up.py', t).get_builtup_prediction(region(), *YEAR), len(c), ['predicted_label']); check('88', got, [r.label(0, *r.built(d, *(None if x is N else x * 1000 for x in (w, v))))[0] for d, w, v in c])
if part('bare'):
    c = [7, 6, 0, 8, N]; M = code('computing/lulc/misc.py', {DW: ee.ImageCollection([dw(c * 14)])}); lab = [x for x in [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 0, 5, N] for _ in range(5)]
    M2 = code('computing/lulc/misc.py', {DW: ee.ImageCollection([dw([5, 4, 8, 0, N] * 14)])})
    got = ask_row('89 and 90, barren and shrubs', lambda: M.get_barrenland_prediction(region(), *YEAR).rename('bare').addBands(M2.dw_based_shrub_cleaning(region(), row(lab, 'predicted_label', 'Int'), *YEAR).rename('shrub')), 70, ['bare', 'shrub'])
    check('89', got[:1], [r.label(0, *r.bare(d))[0] for d in c * 14]); check('90', got[1:], [r.label(l, *r.shrub(d))[0] for l, d in zip(lab, [5, 4, 8, 0, N] * 14)])
if part('crop'):
    c = list(itertools.product([5, 6, 7], [N, 29.9, 30.0, 30.1], [N, 100, 149, 151, 299, 301])); K, G, V = zip(*c); n = len(c); C = code('computing/lulc/utils/cropland.py', {S2: ee.ImageCollection([s2(V, [0] * n)])}); both = [f'{k}_{p}' for p in ('VV', 'VH') for k in range(23)]
    C.ee = Library({S2: ee.ImageCollection([s2(V, [0] * n)])}); C.get_trained_model = lambda p: ee.Classifier.smileRandomForest(20, seed=1).setOutputMode('MULTIPROBABILITY').train(ee.FeatureCollection([ee.Feature(None, {'class': k - 5, **{b: float(-k) for b in both}}) for k in (5, 6, 7) for _ in range(8)]), 'class', both)
    C.Get_S1_ImageCollections = C.Get_S1_16Day_VV_VH_TimeSeries = lambda *a: None; C.interpolate_sar_timeseries = lambda x: ee.ImageCollection([row([-k for k in K], 'VV').addBands(row([-k for k in K], 'VH'))] * 23); C.Get_slope = lambda b: row(G, 'slope')
    got = ask_row('87, crops and trees', lambda: C.get_cropland_prediction(*YEAR, region()), n, ['predicted_label']); check('87', got, [r.label(k, *r.crop(None if g is N else round(g * 10**6), None if v is N else v * 1000))[0] for k, g, v in c])
if part('water'):
    n = 220; mo = [f'2022-{m:02}-10' for m in range(7, 13)] + [f'2023-{m:02}-10' for m in range(1, 7)]
    sar = [[rng.choice([-20., -20., -15., N]) for _ in range(n)] for _ in range(4)]; wet = [[rng.choice([0, 0, 1, 4, N]) for _ in range(n)] for _ in range(8)]; W = [rng.choice([N, -100, 149, 151, 400]) for _ in range(n)]
    for k in range(8): sar[k % 4][k] = N; wet[k % 8][k] = N
    for q in sar + wet: q[0] = N
    vv = ee.ImageCollection([row(v, 'VV').set({'system:time_start': ms(d), 'transmitterReceiverPolarisation': ['VV', 'VH']}) for v, d in zip(sar, mo)])
    def case(name, gone):
        d = ee.ImageCollection([dw(v, x) for k, (v, x) in enumerate(zip(wet, mo[4:])) if k not in gone]); got = ask_row(name, lambda: code('computing/lulc/utils/water_body.py', {S1: vv, DW: d, S2: ee.ImageCollection([s2([0] * n, W)])}).get_water_prediction(region(), *YEAR), n, ['predicted_label'])
        check(name, got, [r.water([None if v[k] is N else int(v[k] < -16) for v in sar], [0 if m in gone else None if v[k] is N else int(v[k] == 0) for m, v in enumerate(wet)], None if W[k] is N else W[k] * 1000)[0] for k in range(n)])
    case('91 and 92, water', ()); case('91 and 92, two months without Dynamic World', (0, 5))
    if 'radar' not in want_part: sys.exit(print(total()))
    few = ee.ImageCollection([row(v, 'VV').set({'system:time_start': ms(d), 'transmitterReceiverPolarisation': ['VV', 'VH']}) for v, d in zip(sar[1:], mo[1:])])
    ask_row('91, a month without radar', lambda: code('computing/lulc/utils/water_body.py', {S1: few, DW: ee.ImageCollection([dw(v, x) for v, x in zip(wet, mo[4:])]), S2: ee.ImageCollection([s2([0] * n, W)])}).get_water_prediction(region(), *YEAR), n, ['predicted_label'])
print(total())
