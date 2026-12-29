"""Asks Earth Engine what its reducers do with the pixels of an area. Uses the small tools of runs/1; the answers are kept in found.json beside this file.

The made-up images lie on a grid of 30 m in EPSG:32643 with its corner at (X, Y). Column i and row j count from there to the east and to the south."""
import pathlib, sys
sys.dont_write_bytecode = True
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '1'))
import ee, earth
earth.FOUND = HERE / 'found.json'
from earth import ask, begin, found, total
X, Y, S, CRS = 180000 + 30 * 200, 1480000, 30, 'EPSG:32643'
GRID = [S, 0, X, 0, -S, Y]


def once(name, thing):
    """asks only when there is no answer yet. An error is an answer; with the word `again` behind the script it is asked anew"""
    a = found().get(name, {}).get('answer')
    return a if a is not None and not (isinstance(a, str) and a.startswith('ERROR') and 'again' in sys.argv) else ask(name, thing)


def proj(): return ee.Projection(CRS, GRID)
def shape(points): return ee.Geometry.Polygon([[[X + S * i, Y - S * j] for i, j in points]], ee.Projection(CRS), False)
def box(i0, j0, i1, j1): return shape([(i0, j0), (i1, j0), (i1, j1), (i0, j1)])
def columns():
    """an image whose value is the number of the column, and one for the row"""
    p = ee.Image.pixelCoordinates(proj()); return p.select('x').floor().rename('i'), p.select('y').floor().rename('j')


def regions(image, shapes, reducer, names=('sum',), **grid):
    """for each shape the figures, in one request"""
    grid = grid or dict(crs=CRS, crsTransform=GRID)
    fc = ee.FeatureCollection([ee.Feature(s, {'n': k}) for k, s in enumerate(shapes)])
    r = image.reduceRegions(collection=fc, reducer=reducer, **grid)
    return r.sort('n').map(lambda f: ee.Feature(None, f.toDictionary()))


def table(name, thing):
    a = once(name, thing); return a if isinstance(a, str) else [f['properties'] for f in a['features']]


def project_module(path):
    """a file of the checkout, loaded with the tools of runs/1 and stand-ins for the parts of the project that it only names"""
    import project
    for n in ('computing.misc', 'computing.misc.hls_interpolated_ndvi', 'computing.surface_water_bodies', 'computing.surface_water_bodies.swb', 'computing.mws', 'computing.mws.utils', 'computing.water_rejuvenation', 'computing.plantation', 'computing.plantation.utils', 'computing.plantation.utils.harmonized_ndvi', 'projects', 'projects.models', 'waterrejuvenation', 'waterrejuvenation.utils', 'waterrejuvenation.models', 'gee_computing', 'gee_computing.utils', 'gee_computing.models', 'geoadmin', 'geoadmin.models'):
        if n not in sys.modules: project.stub(n)
    return project.module(path)
