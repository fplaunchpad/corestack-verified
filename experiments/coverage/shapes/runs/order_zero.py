"""`safe_reduce_max` of computing/utils.py on the published water bodies of Chintamani, with a stand-in for
Earth Engine: shapely in UTM 43 north, and a pixel belongs to a shape when its centre is inside, which is how the
documentation of Earth Engine describes a maximum. Every pixel has the value 1, so 0 means "no pixel".
The grid of the real raster is not known here, so four places of the grid are tried."""
import json, sys, numpy as np, geopandas as gpd, shapely
from pathlib import Path
from shapely.geometry import shape, box
from pull import pull
ROOT = Path(__file__).resolve().parents[4]

class Num:
    def __init__(s, v): s.v = v
    def lt(s, o): return s.v < o
class Geo:
    def __init__(s, g): s.g = g
    def dissolve(s, maxError): return Geo(shapely.union_all(shapely.get_parts(shapely.make_valid(s.g))))
    def simplify(s, m): return Geo(s.g.simplify(m))
    def area(s): return Num(s.g.area)
    def buffer(s, m): return Geo(s.g.buffer(m))
class Img:
    def __init__(s, ox, oy): s.o = ox, oy
    def unmask(s, v): return s
    def reduceRegion(s, geometry, scale, **k):
        g = geometry.g; x0, y0, x1, y1 = g.bounds; ox, oy = s.o
        cx = np.arange(np.floor((x0 - ox) / scale), np.ceil((x1 - ox) / scale) + 1) * scale + ox + scale / 2
        cy = np.arange(np.floor((y0 - oy) / scale), np.ceil((y1 - oy) / scale) + 1) * scale + oy + scale / 2
        X, Y = np.meshgrid(cx, cy); hit = shapely.contains_xy(g, X.ravel(), Y.ravel()).any()
        return {'b1': 1 if hit else None}
class ee:
    class Reducer: max = staticmethod(lambda: None)
    class Algorithms: If = staticmethod(lambda c, a, b: a if c else b)
    Geometry = staticmethod(lambda g: g); Number = staticmethod(lambda v: v)
f = pull('computing/utils.py', {'clean_geometry', 'safe_reduce_max'}, ee=ee)['safe_reduce_max']
strip = lambda x0, w, h: Geo(box(x0, 0, x0 + w, h))
for name, g in (('29 x 30 m, from 16 m', strip(16, 29, 30)), ('10 x 89 m, from 0', strip(0, 10, 89)), ('10 x 90 m, from 0', strip(0, 10, 90)), ('10 x 300 m, from 0', strip(0, 10, 300))):
    print(f'{name:22} area {g.g.area:6.0f}  value {f(Img(0, 0), g)}')
d = json.load(open(ROOT / 'native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))
s = gpd.GeoSeries([shape(q['geometry']) for q in d['features']], crs=4326).to_crs(32643)
for o in ((0, 0), (15, 0), (0, 15), (7, 21)):
    z = [g.area for g in s if f(Img(*o), Geo(g)) == 0]
    print('grid from', o, 'bodies', len(s), 'below 900 m2', sum(g.area < 900 for g in s), 'value 0:', len(z), 'largest', round(max(z)) if z else None, 'm2')
