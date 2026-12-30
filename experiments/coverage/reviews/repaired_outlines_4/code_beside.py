"""What the functions of CoRE Stack that repair outlines do with special shapes. code_beside.py CHECKOUT ROOT. The functions are read from the revision 800ff992 and run, not copied."""
import ast
import json
import pathlib
import subprocess
import sys
import warnings

import geopandas as gpd
import numpy as np
import shapely
from shapely import wkt
from shapely.geometry import LineString, MultiLineString, MultiPolygon, Polygon, box, shape
from shapely.validation import explain_validity, make_valid

warnings.filterwarnings('ignore')
checkout, root = sys.argv[1:3]


def pull(path, *names):
    text = subprocess.run(['git', '-C', checkout, 'show', f'800ff992:{path}'], capture_output=True, text=True, check=True).stdout
    space = dict(gpd=gpd, shapely=shapely, explain_validity=explain_validity, make_valid=make_valid, MultiPolygon=MultiPolygon, shape=shape, Any=object, BaseGeometry=shapely.Geometry, shapely_make_valid=make_valid, np=np)
    for node in ast.parse(text).body:
        if isinstance(node, ast.FunctionDef) and node.name in names:
            node.returns = None
            for a in node.args.args:
                a.annotation = None
            exec(compile(ast.Module([node], []), path, 'exec'), space)
    return space


validate = pull('computing/local_compute_helper.py', 'validate_geometry')['validate_geometry']
fix = pull('computing/utils.py', 'fix_invalid_geometry_in_gdf')['fix_invalid_geometry_in_gdf']
fixes = pull('computing/plantation/utils/plantation_utils.py', 'fix_invalid_geometries')['fix_invalid_geometries']
to_geom = pull('computing/surface_water_bodies/clip_swb_local.py', '_to_geom')['_to_geom']
admin = pull('utilities/scripts/admin_assets/build_admin_boundary_assets.py', 'repair_geometry', 'polygonal_geometry')['repair_geometry']


def told(f, *shapes):
    try:
        out = f(gpd.GeoDataFrame({'n': range(len(shapes))}, geometry=list(shapes), crs=4326))
        return [(int(n), 'None' if g is None else g.wkt[:90]) for n, g in zip(out.n, out.geometry)]
    except Exception as e:
        return f'{type(e).__name__}: {str(e)[:100]}'


eight = Polygon([(0, 0), (1, 2), (1, 0), (0, 1)])
flat = Polygon([(0, 0), (2, 2), (1, 1)])
point_line = LineString([(1, 1), (1, 1)])
spike = Polygon([(0, 0), (2, 0), (2, 2), (2, 3), (2, 2), (0, 2)])
for name, its in {'figure of eight': [eight], 'an outline without area, and a square': [flat, box(0, 0, 1, 1)], 'blank, and a square': [None, box(0, 0, 1, 1)], 'blank, and a figure of eight': [None, eight],
                  'an empty polygon': [Polygon()], 'a line of one point twice, and a line': [point_line, LineString([(0, 0), (1, 1)])], 'two lines, one of them one point': [MultiLineString([[(1, 1), (1, 1)], [(0, 0), (1, 1)]])]}.items():
    print(name)
    for f in (validate, fix, fixes):
        print('   ', f.__name__, told(f, *its))
print('make_valid: spike', make_valid(spike).wkt, '; eight', make_valid(eight).geom_type, '; no area', make_valid(flat).wkt)
print('admin repair_geometry: spike', admin(spike).wkt, '; no area', admin(flat))
region = to_geom(spike)
for name, water in {'a water body across it': box(1, 1, 3, 3), 'one that meets the spike only': box(1.5, 2.4, 3, 2.6), 'one inside': box(.5, .5, 1, 1)}.items():
    try:
        g = water.intersection(region)
        print('cut to a region with a spike,', name, '; meets it:', water.intersects(region), '; the cut:', g.wkt[:150])
    except Exception as e:
        print(name, type(e).__name__, str(e)[:120])
line_only = to_geom(flat)
print('a region without area:', line_only.wkt, '; the code goes on with it, as it is not empty')
for f in json.loads(pathlib.Path(root, 'native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json').read_text())['features']:
    g = shape(f['geometry'])
    if not g.is_valid:
        h = make_valid(g)
        print('published water body that is not valid:', explain_validity(g), g.geom_type, '-> make_valid', h.geom_type, [q.geom_type for q in getattr(h, 'geoms', [])], 'buffer(0)', g.buffer(0).geom_type, 'corners', len(shapely.get_coordinates(g)), len(shapely.get_coordinates(g.buffer(0))))
