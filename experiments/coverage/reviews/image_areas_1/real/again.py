"""Works out again the figures of section 6 of rule_3.md that the first review of the proof disputed, by other code than the review's."""
import json, math, os, pathlib, random
import numpy as np, rasterio
from rasterio.features import rasterize
from shapely.geometry import shape, Polygon, box
from shapely import affinity
R = pathlib.Path(os.environ['REPO']); I = R/'native/build/india'
W = json.load(open(I/'watersheds.json'))['features']; low = []
for y in range(2017, 2025):
    with rasterio.open(I/f'{y}.tif') as r: q, T = r.read(1), r.transform
    for f in W:
        g = shape(f['geometry']); a = rasterize([(g, 1)], q.shape, transform=T, dtype='uint8') == 1
        low.append((np.isin(q[a], (8, 9, 10, 11)).mean(), f['properties']['uid'], y)) if y in (2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024) else None
print('crops, lowest shares:', [(round(float(100*s), 2), u, y) for s, u, y in sorted(low)[:3]])
def metres(lat):
    s = math.sin(math.radians(lat))**2; e = 0.00669437999014; m = 6378137*(1-e)/(1-e*s)**1.5; n = 6378137/math.sqrt(1-e*s); return math.radians(1)*n*math.cos(math.radians(lat)), math.radians(1)*m
for lat in (13.4, 31): x, y = metres(lat); d = 10/(6378137*math.pi/180); print(lat, 'north, pixel of 10 m in degrees:', round(x*y*d*d, 2), 'm2')
r = random.Random(20261229); got = {}
for name, w, h in (('100 by 100 m', 100, 100), ('90 by 111 m', 90, 111.12), ('50 by 200 m', 50, 200)):
    t, k = [], []
    for i in range(4000):
        g = affinity.translate(affinity.rotate(box(0, 0, w, h), 0 if i < 1000 else 90*r.random()), 30*r.random(), 30*r.random()); a, b, c, d = (math.floor(v/30) for v in g.bounds)
        A = [g.intersection(box(30*i, 30*j, 30*i+30, 30*j+30)).area for i in range(a, c+1) for j in range(b, d+1)]; t.append(sum(v > 1e-6 for v in A)); k.append(sum(v > 900-1e-6 for v in A))
    print(name, 'touches', min(t), 'to', max(t), 'pixels of 30 m, whole', min(k), 'to', max(k))
found = json.load(open(R/'experiments/coverage/images/runs/3/found.json')); p = found['149 the project']['answer']; print("149, the project's count at 1,500 m:", p.get('1500m_pixel_count'))
src = (R/'experiments/coverage/images/runs/3/facts_7.py').read_text(); space = {'__file__': str(R/'experiments/coverage/images/runs/3/facts_7.py')}; random.seed(7); import sys; sys.argv = ['x']; exec(src[:src.index("if 'ask'")], space)
n, area = [], []
for s in space['SHAPES']:
    g = Polygon(s).buffer(0).__class__(Polygon(s).exterior) if Polygon(s).is_valid else Polygon(s).buffer(0); x0, y0, x1, y1 = (math.floor(100*v) for v in g.bounds); cells = [box(i/100, j/100, (i+1)/100, (j+1)/100) for i in range(x0, x1+1) for j in range(y0, y1+1)]
    n.append(sum(g.intersection(c).area > 1e-13 for c in cells)); area.append(g.area*1e4)
print(len(n), 'made-up areas: size in pixels of 0.01 degrees', round(min(area), 1), 'to', round(max(area), 1), ', pixels touched', min(n), 'to', max(n))
