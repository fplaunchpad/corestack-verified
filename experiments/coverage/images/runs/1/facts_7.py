"""Real pixels: how many clear images stand behind a 16-day composite, pixels that come twice at one time, clouds over fires, and the first and last date of a year of the NDVI series."""
import datetime, ee
from earth import begin, found, total, DAY
from facts_6_places import PLACES, once
import project, rule as r
begin(); R = ee.Reducer; A = r.first_of(2022, 7); U = 10**6
def ee_day(d): return str(datetime.date(1970, 1, 1) + datetime.timedelta(d))
def rows(name, c, bands, scale, k, a='2022-07-01', b='2023-06-30'):
    p = ee.Geometry.Point(PLACES[k]); return once(f'{name}, {k}', lambda: ee.ImageCollection(c).filterDate(a, b).filterBounds(p).select(bands).getRegion(p, scale).slice(1).map(lambda x: ee.List(x).slice(3)))
for k in ('Chintamani', 'Punjab', 'Bastar'):
    s = []
    for name, c, nir in (('HLS Landsat', 'NASA/HLS/HLSL30/v002', 'B5'), ('HLS Sentinel', 'NASA/HLS/HLSS30/v002', 'B8')):
        for t, red, n, q in rows(name, c, ['B4', nir, 'Fmask'], 30, k):
            v = None if red is None or n is None else r.difference(round(n * U), round(red * U)); s.append((int(t), v, q is not None and int(q) & 0b1110 == 0))
    w = r.steps(A, A + 364, 14, 16, 'cut'); all_ = [(t, v) for t, v, _ in s]; clear = [(t, v if c else None) for t, v, c in s]
    a, c = ([r.figure(r.inside(x, y), 'percentile', a=2) for y in w] for x in (all_, clear)); times = [t // DAY for t, v in all_ if v is not None]
    print(f'{k}: {len(s)} images, {len(times)} with a value, days with two or more {sum(times.count(d) > 1 for d in set(times))}; 27 windows of 14 days: values used by the code {[x[3] for x in a]}, clear ones {[x[3] for x in c]}; windows with no clear image {sum(x[3] == 0 for x in c)}, with one {sum(x[3] == 1 for x in c)}')
for k in ('Chintamani', 'Punjab', 'Bastar'):
    g = rows('fire', 'MODIS/061/MOD14A1', ['FireMask', 'MaxFRP'], 1000, k, b='2023-07-01'); m = [int(x[1]) for x in g if x[1] is not None]
    print(f'fire, {k}: {len(g)} images of 365 days, cloud (4) {m.count(4)}, land without fire (5) {m.count(5)}, fire (7 to 9) {sum(x > 6 for x in m)}, others {sorted(x for x in m if x < 4 or x == 6)}, days with MaxFRP {sum(x[2] is not None for x in g)}, of these 0 {sum(x[2] == 0 for x in g)}')
there = {int(x[0]) // DAY for x in found()['fire, Punjab']['answer']}; print('days without an image of fires in 2022-23', [ee_day(d) for d in range(A, A + 365) if d not in there])
H = project.module('computing/misc/hls_interpolated_ndvi.py')
for k in ('Chintamani', 'Punjab', 'Bastar'):
    p = ee.Geometry.Point(PLACES[k]); box = p.buffer(100).bounds(); band = 'gapfilled_NDVI_lsc'
    def ends(a, b): l = H.get_padded_ndvi_ts_image(a, b, box, 14).toList(40); return ee.List([ee.List([ee.Image(l.get(i)).date().format('YYYY-MM-dd'), ee.Image(l.get(i)).select([band]).reduceRegion(R.first(), p, 30).get(band)]) for i in (0, 1, 25, 26)])
    got = once(f'NDVI at the ends of two years, {k}', lambda: ee.List([ends('2021-07-02', '2022-07-01'), ends('2022-07-01', '2023-06-30')])); print(k, got)
print('requests', total())
