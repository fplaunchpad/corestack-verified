"""Made-up maps with a known answer, for what the published data never holds: land beyond the raster,
a period without data, both shapes of the earth, and years or maps that have to be refused.
Usage: edges.py RUN LAYER_ZIP     (needs numpy, geopandas and shapely; the zip only gives the projection)"""
import ast, csv, json, math, pathlib, struct, subprocess, sys, tempfile, zipfile, zlib
import geopandas as gpd, numpy as np
from shapely.geometry import Polygon, mapping
run, layer = (str(pathlib.Path(p).resolve()) for p in sys.argv[1:])
prj = zipfile.ZipFile(layer); prj = prj.read([n for n in prj.namelist() if n.endswith('.prj')][0])
X, Y, D = 77.0, 13.0, 2 ** -13
tree = ast.parse((pathlib.Path(__file__).resolve().parents[1]/'areas/edges.py').read_text())
tree.body = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'tif']; exec(compile(tree, 'areas/edges.py', 'exec'))
at = lambda i, j: (X + i*D, Y - j*D); box = lambda i, j, k, l: Polygon([at(i, j), at(k, j), at(k, l), at(i, l)])
YEARS = '2017,2018,2019,2022,2023,2024'; ones = np.ones((40, 40), 'u1')
def go(values, zones, years=YEARS, earth='sphere', change=None):
    """The rows of the table by watershed and theme, or the message of a refusal."""
    with tempfile.TemporaryDirectory() as d:
        maps = {y: ones*v for y, v in zip((2017, 2018, 2019, 2022, 2023, 2024), values)} | {2020: ones, 2021: ones, 2025: ones, 15: ones} | (change or {})
        for y, a in maps.items(): tif(f'{d}/{y}.tif', a)
        gpd.GeoDataFrame(dict(uid=list(zones)), geometry=list(zones.values()), crs=4326).to_file(f'{d}/l.shp')
        json.dump(dict(type='FeatureCollection', features=[dict(type='Feature', properties=dict(uid=u), geometry=mapping(p)) for u, p in zones.items()]), open(f'{d}/w.json', 'w'))
        with zipfile.ZipFile(f'{d}/l.zip', 'w') as z:
            for e in ('shp', 'dbf', 'shx'): z.write(f'{d}/l.{e}', f'l.{e}')
            z.writestr('l.prj', prj)
        r = subprocess.run([run, earth, d, f'{d}/w.json', f'{d}/l.zip', years, f'{d}/o.csv'], capture_output=True, text=True)
        if r.returncode: return r.stderr.strip()
        return {(x['uid'], int(x['theme'])): {k: int(v) for k, v in x.items() if k not in ('uid', 'theme')} for x in csv.DictReader(open(f'{d}/o.csv'))}
def ground(earth, rows):
    """Square centimetres of one pixel in each row, added up."""
    a, b = 6378137.0, 6356752.314245179; e = math.sqrt(1 - b*b/a/a)
    def upto(lat):
        s = math.sin(math.radians(lat)); return a*a*s if earth == 'sphere' else b*b/2*(s/(1 - e*e*s*s) + math.atanh(e*s)/e)
    return sum(round(math.radians(D)*(upto(Y - r*D) - upto(Y - (r + 1)*D))*1e4) for r in rows)
bad = 0
def check(name, ok, got=''):
    global bad; bad += not ok; print('right' if ok else 'WRONG', name, '' if ok else got)
ZONES = dict(a=box(2, 2, 12, 12), half=box(-10, 2, 10, 12), beyond=box(100, 100, 110, 110), tiny=box(5.1, 5.1, 5.3, 5.3))
for earth in ('sphere', 'ellipsoid'):
    t = go((6, 6, 6, 1, 1, 1), ZONES, earth=earth); area = 10*ground(earth, range(2, 12))
    far = 10*ground(earth, range(100, 110))
    def row(uid, theme, **want):
        got = t[uid, theme]; full = dict.fromkeys(got, 0) | want; check(f'{earth}: {uid}, theme {theme}', got == full, got)
    row('a', 2, code_2=area, total=area, changed=area)                             # trees to built-up
    row('a', 4, other=area, total=area)                                            # a pair that theme 4 does not count
    row('half', 2, code_2=area, missing=area, total=2*area, changed=area)
    row('half', 4, other=area, missing=area, total=2*area)
    row('beyond', 2, missing=far, total=far); row('tiny', 2)
    t = go((6, 6, 6, 0, 0, 0), dict(a=ZONES['a']), earth=earth); row('a', 2, missing=area, total=area); row('a', 4, missing=area, total=area)
    t = go((0, 5, 6, 1, 0, 0), dict(a=ZONES['a']), earth=earth); row('a', 2, code_2=area, total=area, changed=area)
A = dict(a=ZONES['a']); trees = (6, 6, 6, 1, 1, 1)
for name, years in {'five years': '2017,2018,2019,2022,2023', 'seven years': YEARS + ',2025', 'a year twice': '2017,2017,2019,2022,2023,2024',
        'late years first': '2022,2023,2024,2017,2018,2019', 'periods that overlap': '2017,2018,2019,2019,2020,2021', 'a gap in a period': '2017,2018,2020,2022,2023,2024',
        'a year in another notation': '0x0f,2018,2019,2022,2023,2024'}.items():
    r = go(trees, A, years); check(f'{name}: refused', isinstance(r, str) and ('six years' in r or 'three years in a row' in r or 'four digits' in r), r)
r = go(trees, A, '2017,2018,2019,2020,2021,2022'); check('periods that touch: accepted', isinstance(r, dict), r)
r = go(trees, A, change={2019: np.ones((40, 39), 'u1')}); check('maps of two sizes: refused', isinstance(r, str) and 'grids differ' in r, r)
r = go(trees, A, change={2019: ones*14}); check('a value that is not a class: refused', isinstance(r, str), r)
r = go(trees, dict(a=box(2, 2, 12, 12), far=box(-11*10**5, 2, 5 - 11*10**5, 12))); check('a watershed far from the raster: refused', isinstance(r, str) and 'far from the raster' in r, r)
sys.exit(bad > 0)
