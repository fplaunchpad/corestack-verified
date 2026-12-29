"""Entries 57 and 62 on Earth Engine: get_spi and get_monthly_vci of generate_layers.py, on made-up images with 12 wide cells of half a degree, against rule 7."""
from made6 import *
import datetime, random, statistics as st
import project6, rule as r
from rule import M, F
begin(); rng = random.Random(57); n = 12; FIRST, NOW = 2010, 2022; day0 = lambda y, k: (datetime.date(y, 1, 1) - datetime.date(1970, 1, 1)).days + k - 1; D0 = 191          # 10 July 2022
def wide(vals, name, kind='Double'):
    k = ee.Image.pixelLonLat().select('longitude').subtract(77).divide(.5).floor().toInt().clamp(0, n - 1); i = getattr(ee.Image(ee.Array([0.0 if v is None else v for v in vals])).arrayGet(k), 'to' + kind)().rename(name)
    return i.updateMask(ee.Image(ee.Array([int(v is not None) for v in vals])).arrayGet(k)) if None in vals else i
def boxes(groups): return ee.FeatureCollection([ee.Feature(ee.Geometry.Rectangle([77 + .5 * a + .1, 13.1, 77 + .5 * b - .1, 13.4], None, False), {'uid': f'u{k:02d}'}) for k, (a, b) in enumerate(groups)])
def out(fc): return ee.FeatureCollection(fc).toList(50).map(lambda f: ee.Feature(f).toDictionary())
base = {'ee': ee, 'current_year': NOW}
for k in ('get_day_of_year', 'concat', 'date2str', 'rename_column'): project6.functions('computing/drought/generate_layers.py', [k], base)

# SPI. Rain in micrometres; cell 0 has the same total in each past year, cell 1 no rain at all in the past
years = range(FIRST, NOW + 1); days = range(D0, D0 + 29); wetness = [rng.uniform(1, 9) for _ in range(n)]
rain = {(y, d): [round(rng.expovariate(1 / w) * 1000) if rng.random() < .5 else 0 for w in wetness] for y in years for d in days}
for (y, d), v in rain.items():
    if y < NOW: v[0] = 1000; v[1] = 0
w = dict(base, chirps_available_from_year=FIRST, chirps=ee.ImageCollection([wide([x / 1000 for x in v], 'precipitation').set('system:time_start', day0(y, d) * DAY) for (y, d), v in rain.items()]))
project6.functions('computing/drought/generate_layers.py', ['get_spi'], w)
got = ask('57 get_spi', lambda: out(w['get_spi'](ee.Date('2022-07-10'), boxes([(k, k + 1) for k in range(n)]))))
if not isinstance(got, str):
    got = [f.get('spi_2022-7-10') for f in sorted(got, key=lambda f: f['uid'])]; images = sorted((day0(y, d), v) for (y, d), v in rain.items())
    print('cell, code, the same with the mean of a day for the window, rule')
    for k in range(n):
        im = [(d, [v[k]]) for d, v in images]; win = lambda y: (day0(y, D0), day0(y, D0) + 29); past = [win(y) for y in range(FIRST, NOW)]
        tot = [sum(rain[y, d][k] for d in days) for y in range(FIRST, NOW)]; x = sum(rain[NOW, d][k] for d in days); s = st.pstdev(tot); like = (x / 29 - st.fmean(tot)) / s if s else None
        print(f'  {k:2} {got[k]}  {like}  {r.rain_score(im, [1], win(NOW), past, "deviation", 3)}')

# VCI. Each image: red, near infrared, green. Cell 0: the same in each year. 1: masked in the season. 2: masked in all years for the green band
starts = [d for d in range(177, 226, 8)]; band = lambda: [rng.randint(300, 5000) for _ in range(n)]
pic = {(y, d): [band(), band(), band()] for y in years for d in starts}
for (y, d), v in pic.items():
    v[0][0], v[1][0] = 1000, 3000
    if y == NOW: v[0][1] = M
    v[2][2] = M
nd = lambda a, b, name: ee.ImageCollection([wide([None if x is M or z is M else (x - z) / (x + z) for x, z in zip(v[a], v[b])], name).set('system:time_start', day0(y, d) * DAY) for (y, d), v in pic.items()])
w = dict(base, modis_available_from_year=FIRST, modis_scale=5000, modis_ndvi=nd(1, 0, 'NDVI'), modis_ndwi=nd(2, 1, 'NDWI')); project6.functions('computing/drought/generate_layers.py', ['get_monthly_vci'], w)
groups = [(k, k + 1) for k in range(n)] + [(1, 4), (3, 5), (5, 7)]; crop = [1] * n; crop[5] = 0; crop[11] = 0
got = ask('62 get_monthly_vci', lambda: out(w['get_monthly_vci'](ee.Date('2022-07-10'), boxes(groups), wide(crop, 'mask'))))
if isinstance(got, str): print(got)
else:
    got = [f.get('vci_2022-7-10') for f in sorted(got, key=lambda f: f['uid'])]; order = sorted(pic); d_ = [day0(*k) for k in order]
    win = [(day0(y, D0), day0(y, D0) + 29) for y in years]; pix = [[(*[pic[k][b][c] for b in range(3)], 0) for k in order] for c in range(n)]
    print('cells, code, rule with the arguments of the code, millionths of a percent')
    for (a, b), g in zip(groups, got):
        cs = [c for c in range(a, b) if crop[c]]
        def ask_rule(**k): return r.green_score(d_, [pix[c] for c in cs], [1] * len(cs), win, 'start', 'green', (0, 32767), 'zero', 'all', 'mean', 'count', 1, 'zero', 'none', how='nearest', scale=(10**6, 1), **k)
        print(f'  {a}-{b - 1} {g}   ', ask_rule(gone='zero') if cs else 'no pixel: Size', ask_rule(gone='leave')[0] if cs else '')
print('requests', total())
