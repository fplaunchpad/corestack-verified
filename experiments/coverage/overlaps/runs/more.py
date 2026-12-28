"""How far the strips are from the ellipsoid, random shapes against Shapely, edges, gaps, ties, and real watersheds against made-up zones."""
import json, math, pathlib, random
from fractions import Fraction as F
import numpy as np, pandas as pd, pyproj, shapely
from shapely.geometry import shape, Polygon
from shapely.geometry.polygon import orient
from shared import *
import rule
R = pathlib.Path(__file__).resolve().parents[4]; geod = pyproj.Geod(ellps='WGS84'); e2 = 1 / 298.257223563 * (2 - 1 / 298.257223563)
dens = lambda y: math.cos(math.radians(y)) / (1 - e2 * math.sin(math.radians(y)) ** 2) ** 2
avg = lambda a, b: np.mean([dens(a + (b - a) * (i + .5) / 200) for i in range(200)])
print('largest relative error of a place: in its strip, and in degrees for a region 0.13, 0.5, 1 and 2 degrees high')
for y in (8, 13.5, 28.6, 37, 60):
    y = y if y < 60 else 59.99
    e = lambda h, s: max(abs(dens(q) / avg(s, s + h) - 1) for q in (s, s + h))
    print('  %5.1f  %.1e ' % (y, e(.01, math.floor(y * 100) / 100)), ' '.join('%.1e' % e(h, y - h if y > 59 else y) for h in (.13, .5, 1, 2)))
rnd = random.Random(5); bad = worst = 0; big = {}
def star(cx, cy, r, n, twist):
    p = [(cx + r * rnd.uniform(.4, 1) * math.cos(2 * math.pi * i / n), cy + r * rnd.uniform(.4, 1) * math.sin(2 * math.pi * i / n)) for i in range(n)]
    if twist: rnd.shuffle(p)
    return [(round(x, 6), round(y, 6)) for x, y in p]
N = 300
for k in range(N):
    a, b = (star(78 + rnd.uniform(-.02, .02), 13.5 + rnd.uniform(-.02, .02), .03, rnd.randint(4, 14), rnd.random() < .5) for _ in 'ab')
    ex = float(sum((v for q, v in atoms([[[a]], [[b]]], 'degrees').items() if len(q) == 2), F(0)))
    d = abs(ex - shapely.make_valid(Polygon(a)).intersection(shapely.make_valid(Polygon(b))).area); worst = max(worst, d / 1e-3)
print('random shapes, half of them crossing themselves:', N, 'largest difference from Shapely after make_valid, as a part of 0.001 square degrees: %.1e' % worst)
for y in (8.3, 13.5, 28.6, 36.9):
    big[y] = 0
    for k in range(40):
        s = rnd.choice([.0005, .002, .01, .06]); a, b = (star(78 + rnd.uniform(-s, s) / 2, y + rnd.uniform(-s, s) / 2, s, 9, False) for _ in 'ab')
        o = atoms([[[a]], [[b]]]); t = sum(o.values()); i = sum((v for q, v in o.items() if len(q) == 2), F(0))
        big[y] = max(big[y], abs(float(i / t) - true_area([[[a]], [[b]]], lambda q: 1 in q) / true_area([[[a]], [[b]]])))
print('random pairs from 50 m to 6 km, largest error of a share by strips:', {k: '%.1e' % v for k, v in big.items()})
print('edge of 0.001, 0.01, 0.1 and 1 degree, east-west and slanted: middle in degrees to the middle of the geodesic, and to that in EPSG:6933, in m')
T = pyproj.Transformer.from_crs(4326, 6933, always_xy=True)
for y in (13.5, 28.6):
    for L in (.001, .01, .1, 1):
        r = []
        for sl in (0, 1):
            p, q = (78, y), (78 + L, y + sl * L); az, _, d = geod.inv(*p, *q); lon, lat, _ = geod.fwd(*p, az, d / 2); r.append(abs(lat - (y + sl * (lon - 78))) * 110700 / math.hypot(1, sl))
            (x0, y0), (x1, y1) = T.transform(*p), T.transform(*q); lo, la = T.transform((x0 + x1) / 2, (y0 + y1) / 2, direction='INVERSE'); r.append(abs(la - (y + sl * (lo - 78))) * 110700 / math.hypot(1, sl))
        print('  ', y, L, 'geodesic %.4f %.4f  6933 %.4f %.4f' % (r[0], r[2], r[1], r[3]))
W = json.load(open(R / 'native/build/india/watersheds.json'))['features']; g = [shape(f['geometry']) for f in W]
def ga(s): return sum(abs(geod.geometry_area_perimeter(Polygon(p.exterior))[0]) - sum(abs(geod.geometry_area_perimeter(Polygon(i))[0]) for i in p.interiors) for p in getattr(s, 'geoms', [s]))
own = [float(sum(atoms([[[[(repr(x), repr(y)) for x, y in r.coords[:-1]] for r in [p.exterior, *p.interiors]] for p in getattr(s, 'geoms', [s])]]).values())) / 1e8 for s in g]
print('watersheds, strips against geodesic edges: largest relative difference %.1e' % max(abs(ga(s) / 1e4 / o - 1) for s, o in zip(g, own)))
st = sorted(((float(f['properties']['area_in_ha']) / o - 1, f['properties']['uid'], round(o, 2)) for f, o in zip(W, own)), key=lambda q: -abs(q[0])); print('stored area against the shape:', st[:4], 'more than 0.01% off:', sum(abs(q[0]) > 1e-4 for q in st))
u = shapely.union_all(g); full = u.buffer(1e-5, join_style='mitre', mitre_limit=2).buffer(-1e-5, join_style='mitre', mitre_limit=2)
print('union of the watersheds: parts', len(getattr(u, 'geoms', [u])), 'holes', sum(len(p.interiors) for p in getattr(u, 'geoms', [u])), 'closing gaps of 1e-5 degree adds %.1e of the area' % (full.area / u.area - 1), 'places in two watersheds: %.1e' % (sum(s.area for s in g) / u.area - 1))
bad = {}
for n in (10, 17, 40):
    m = 0
    for t in range(200):
        v = np.array([rnd.random() for _ in range(n - 2)]); v = np.insert(v, sorted(rnd.sample(range(n - 1), 2)), 2.); d = pd.DataFrame({'v': v}); m += int(d.sort_values('v', ascending=False).index[0] != int(np.argmax(v)))
    bad[n] = m
print('two equal largest among n: how often pandas does not take the first, of 200:', bad)
# a project across a made-up zone border
al = [p for f in json.load(open(R / 'native/build/india/watersheds.json'), parse_float=str)['features'][:20] for p in of_json(f['geometry'])]
b = box_of(al); mid = '78.05'; z = [(4, rect(b[0] - 1, b[1] - 1, mid, b[3] + 1)), (13, rect(mid, b[1] - 1, b[2] + 1, b[3] + 1))]
o = rule.overlaps(al, z); print('20 watersheds as one shape, zone border at', mid, rule.show(o), rule.ordered(o, F(1, 1000)), rule.largest(o))
