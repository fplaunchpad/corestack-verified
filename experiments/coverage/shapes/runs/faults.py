"""Runs behind faults.md, on made-up input with the project's own functions. usage: faults.py SCRATCH"""
import warnings; warnings.filterwarnings('ignore')
import ast, json, os, sys, io, contextlib, numpy as np, pandas as pd, geopandas as gpd, shapely, fiona
from shapely import geometry
from shapely.geometry import Polygon, box
from pull import pull, R
tmp = sys.argv[1]; gpd.options.io_engine = 'pyogrio'
quiet = lambda f, *a: contextlib.redirect_stdout(io.StringIO()).__enter__() and None or f(*a)
def silent(f, *a):
    with contextlib.redirect_stdout(io.StringIO()) as o: r = f(*a)
    return r, o.getvalue()

print('== area of an uploaded site')
pu = pull('computing/plantation/utils/plantation_utils.py', {'combine_kmls', 'convert_to_2d'}, gpd=gpd, pd=pd, fiona=fiona, Polygon=Polygon)
class Kml:
    def __init__(s, name, pts):
        s.name = s.kml_hash = name; s.file = os.path.join(tmp, name + '.kml'); c = ' '.join(f'{x},{y},0' for x, y in pts + pts[:1])
        open(s.file, 'w').write('<?xml version="1.0"?><kml xmlns="http://www.opengis.net/kml/2.2"><Document><Placemark><Polygon><outerBoundaryIs><LinearRing>'
                                f'<coordinates>{c}</coordinates></LinearRing></outerBoundaryIs></Polygon></Placemark></Document></kml>')
a, b, c, d = (78, 13), (78.002, 13), (78.002, 13.002), (78, 13.002)
for n, p in (('corners in order', [a, b, c, d]), ('two corners exchanged', [a, c, b, d]), ('one corner a little off', [a, (78.002, 13.0011), (78.002, 13.0009), c, d])):
    g, _ = silent(pu['combine_kmls'], [Kml(n, p)]); m = gpd.GeoSeries([shapely.make_valid(g.geometry[0])], crs=4326).to_crs(6933).area.sum() / 1e4
    print(f'{n:26} area_ha {g.area_ha[0]:.3f}   area inside the lines {m:.3f}')

print('== crop grid of a tehsil whose outline crosses itself')
cg = pull('computing/crop_grid/crop_grid.py', {'gen_grids'}, json=json, geometry=geometry)
def cells(rings):
    _, o = silent(cg['gen_grids'], os.path.join(tmp, 'g'), rings)
    return [len(json.load(open(os.path.join(tmp, f'g_grids_without_LULC_{i + 1}.geojson')))['features']) for i in range(len(rings))], o.count('Error')
s = .004; at = lambda *q: [[78 + s * x, 13 + s * y] for x, y in q]
whole = at((0, 0), (20, 0), (20, 20), (0, 20), (0, 0)); loop = at((0, 0), (20, 0), (20, 20), (9.7, 20), (10.3, 20.4), (9.7, 20.4), (10.3, 20), (0, 20), (0, 0))
print('square of 20 x 20 cells', cells([whole])); print('with a loop on its north side', cells([loop]), 'cells and messages')
print('a part of half a cell each way', cells([at((0, 0), (.5, 0), (.5, .5), (0, .5), (0, 0))]))
print('size of a cell in ha at 8, 13.5, 28.6 and 34 degrees:', (gpd.GeoSeries([box(78, l, 78 + s, l + s) for l in (8, 13.5, 28.6, 34)], crs=4326).to_crs(6933).area / 1e4).round(1).tolist())

print('== watersheds without a stored area')
h = pull('computing/local_compute_helper.py', {'get_watershed_areas_in_hectares', 'filter_large_watersheds', 'compute_pixel_area_grid'}, gpd=gpd, pd=pd, np=np, MIN_WATERSHED_AREA_HA=400.0)
W = gpd.GeoDataFrame(dict(uid=['a', 'b', 'c'], area_in_ha=['1080', None, '1,080']), geometry=[box(78 + i * .05, 13, 78.03 + i * .05, 13.03) for i in range(3)], crs=4326)
print('three of 1,080 ha, stored as 1080, blank and 1,080: kept', h['filter_large_watersheds'](W).uid.tolist())
W['area_in_ha'] = None; print('all blank: kept', h['filter_large_watersheds'](W).uid.tolist())

print('== ranges of a plantation profile')
f = pull('computing/plantation/utils/process_profile.py', {'generate_labels_and_ranges'})['generate_labels_and_ranges']
for t in ('5-10', '10-5', '5-10, 30-20', '5\u201310, 20-30', '5-10,20-30'):
    try: r, o = silent(f, t); print(repr(t), r, o.strip())
    except Exception as e: print(repr(t), repr(e))

print('== fires of a watershed, pixels weighted by the part inside as in the documentation of Earth Engine')
src = ast.parse((R / 'computing/forest_fire/forest_fire.py').read_text())
fn = next(n for n in ast.walk(src) if isinstance(n, ast.FunctionDef) and n.name == 'compute_fire_metrics')
class Num:
    def __init__(s, v): s.v = v.v if isinstance(v, Num) else v
    def multiply(s, o): return Num(s.v * o)
    def lt(s, o): return s.v < o
class Img:
    def __init__(s, band, px): s.band, s.px = band, px
    def reduceRegion(s, reducer, geometry, **k): return {s.band: reducer(s.px)}
class Feat(dict):
    def geometry(s): return None
    def set(s, p): return p
class ee:
    Number = Num; Feature = lambda g: Feat()
    class Algorithms: If = staticmethod(lambda c, a, b: a if c else b); IsEqual = staticmethod(lambda a, b: a is b)
    class Reducer:
        sum = staticmethod(lambda: lambda px: sum(w * v for w, v in px)); mean = staticmethod(lambda: lambda px: sum(w * v for w, v in px) / sum(w for w, _ in px))
        max = staticmethod(lambda: lambda px: max(v for w, v in px if w > .5))
def fires(parts, days, power, years=21):
    e = dict(ee=ee, SCALE=1000, MAXPIX=1e13, n_years=years, fire_count_img=Img('sum', [(w, d / years) for w, d in zip(parts, days)]),
             frp_mean_img=Img('mean', [(w, p / years) for w, p in zip(parts, power)]), frp_max_img=Img('max', list(zip(parts, power))))
    exec(compile(ast.Module([fn], []), 'forest_fire', 'exec'), e); return {k: round(getattr(v, 'v', v), 4) for k, v in e['compute_fire_metrics'](Feat()).items() if k != 'uid'}
print('one fire of 80 MW in 21 years, pixel all inside ', fires((1, 1, 1), (1, 0, 0), (80, 0, 0))); print('the same, 6/10 of the pixel inside            ', fires((.6, 1, 1), (1, 0, 0), (80, 0, 0)))
