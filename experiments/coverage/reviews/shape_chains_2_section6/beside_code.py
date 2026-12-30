"""The four functions of dpr/gen_mws_report.py at 800ff992 that entry 294 names, taken out of the file by their names and run on small layers."""
import ast, subprocess, warnings; warnings.filterwarnings('ignore')
import geopandas as gpd, pandas as pd, shapely
from shapely.geometry import *
src = subprocess.run(['git', '-C', str(__import__('pathlib').Path(__file__).resolve().parents[4] / '.tools/core-stack-backend'), 'show', '800ff992:dpr/gen_mws_report.py'], capture_output=True, text=True).stdout
t = ast.parse(src); names = ('create_gdf', 'filter_within_boundary', 'calculate_river_length', 'calculate_area')
exec(compile(ast.Module([n for n in t.body if isinstance(n, ast.FunctionDef) and n.name in names], []), 'code', 'exec'))
print('geopandas', gpd.__version__, 'shapely', shapely.__version__)
def ask(title, regions, items):
    b = gpd.GeoDataFrame(geometry=regions, crs='EPSG:4326'); d = create_gdf([dict(geometry=g, tags={}, name=n) for n, g in items])
    try:
        p, l, _ = filter_within_boundary(d, b, shapely.unary_union(regions)); print(title, '| lengths', [(x['name'], round(x['length'], 2)) for x in calculate_river_length(l) + calculate_river_length(p)], '| areas', [(x['name'], round(x['area_sq_m'], 2)) for x in calculate_area(p)])
    except Exception as x: print(title, '|', type(x).__name__, str(x)[:200])
o = box(78, 13.495, 78.01, 13.505); east = box(78.01, 13.495, 78.02, 13.505); L = lambda *c: LineString(c)
ask('level line', [o], [('a', L((77.99, 13.5), (78.03, 13.5)))])
ask('upright line', [o], [('a', L((78.005, 13.49), (78.005, 13.51)))])
for n, r in (('west region', o), ('east region', east)): ask('along the common side, ' + n, [r], [('a', L((78.01, 13.49), (78.01, 13.51)))])
ask('touches a corner', [o], [('a', L((77.99, 13.495), (78, 13.505), (77.99, 13.515)))])
ask('a line twice, and names as written', [o], [('Asha', L((77.99, 13.5), (78.03, 13.5))), ('asha', L((77.99, 13.5), (78.03, 13.5))), ('Asha', L((77.99, 13.5), (78.03, 13.5)))])
ask('a line there and back', [o], [('a', L((77.99, 13.5), (78.03, 13.5), (77.99, 13.5)))])
ask('a loop run twice over a side', [o], [('a', L((78.002, 13.5), (78.004, 13.5), (78.004, 13.502), (78.002, 13.5), (78.004, 13.5)))])
ask('a river polygon', [o], [('a', box(78.005, 13.5, 78.015, 13.501))])
ask('one lake, two pieces of the region', [o, box(78.03, 13.495, 78.04, 13.505)], [('a', box(78.004, 13.5, 78.036, 13.501))])
ask('one river, two pieces of the region', [o, box(78.03, 13.495, 78.04, 13.505)], [('a', L((78.004, 13.5), (78.036, 13.5)))])
ask('two pieces with a common side, a line along it', [o, east], [('a', L((78.01, 13.49), (78.01, 13.51)))])
ask('a lake outside', [o], [('a', box(79, 13.5, 79.1, 13.501)), ('b', box(78.001, 13.5, 78.002, 13.501))])
ask('a figure of eight', [o], [('a', Polygon([(78.002, 13.5), (78.004, 13.502), (78.004, 13.5), (78.002, 13.502)]))])
ask('the whole square', [o], [('a', o)])
