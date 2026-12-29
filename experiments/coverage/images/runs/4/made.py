"""Made-up images with one value for each of a row of small cells, the project's functions with these images in place of the real collections, and the answers kept in found.json.
Cell k is the square of 0.01 degrees that begins at 77 + 0.01 k east. A `None` in a list is a masked pixel."""
import pathlib, sys
HERE = pathlib.Path(__file__).resolve().parent; sys.path.append(str(HERE.parent / '1'))
import ee, earth, project
earth.FOUND = HERE / 'found.json'
from earth import ask, begin, DAY
STEP = .01; COUNT = HERE / 'requests.txt'; real = ee.ComputedObject.getInfo


def counted(self):
    """every request, also those inside the project's functions"""
    COUNT.write_text(str(total() + 1) + '\n'); return real(self)
def total(): return int(COUNT.read_text()) if COUNT.exists() else 0
ee.ComputedObject.getInfo = counted


def row(vals, name='x', kind='Double', t=None):
    """an image with these values from west to east"""
    n = len(vals); k = ee.Image.pixelLonLat().select('longitude').subtract(77).divide(STEP).floor().toInt().clamp(0, n - 1)
    i = getattr(ee.Image(ee.Array([0.0 if v is None else v for v in vals])).arrayGet(k), 'to' + kind)().rename(name)
    if None in vals: i = i.updateMask(ee.Image(ee.Array([int(v is not None) for v in vals])).arrayGet(k))
    return i if t is None else i.set('system:time_start', t)


def points(n): return ee.FeatureCollection([ee.Feature(ee.Geometry.Point([77 + STEP * (k + .5), 13.5]), {'k': k}) for k in range(n)])
def region(): return ee.FeatureCollection([ee.Feature(ee.Geometry.Rectangle([76.9, 13.4, 80, 13.6], None, False), {'ae_regcode': 1})])
def ask_row(name, thing, n, bands):
    """one request: for each band the values of the n cells"""
    got = ask(name, lambda: ee.Image.cat([thing().toDouble(), ee.Image(0).rename('nothing')]).reduceRegions(points(n), ee.Reducer.first(), 100).toList(n).map(lambda f: ee.Feature(f).toDictionary()))
    if isinstance(got, str): return got
    got = sorted(got, key=lambda d: d['k']); return [[g.get(b) for g in got] for b in bands]


class Has:
    """a class of ee in which some names stand for things that are made up"""
    def __init__(self, real, table, seen=None): self.real, self.table, self.seen = real, table, seen
    def __call__(self, *a):
        out = self.table[a[0]] if a and isinstance(a[0], str) and a[0] in self.table else self.real(*a)
        if self.seen is not None: self.seen.append(out)
        return out
    def __getattr__(self, k): return getattr(self.real, k)


class Library:
    def __init__(self, table): self.seen = []; self.ImageCollection, self.FeatureCollection, self.Image = Has(ee.ImageCollection, table, self.seen), Has(ee.FeatureCollection, table), Has(ee.Image, table)
    def __getattr__(self, k): return getattr(ee, k)


S1, S2, DW = 'COPERNICUS/S1_GRD', 'COPERNICUS/S2_HARMONIZED', 'GOOGLE/DYNAMICWORLD/V1'
sys.modules['utilities.constants'].__dict__.update(SENTINEL1_GRD=S1, SENTINEL2_LEVEL_1C_TOA=S2, LAND_COVER_CLASSIFICATION_10_METER=DW, GEE_DATASET_PATH='x', LANDSAT7_T1_CALIBERATED_TOA='LANDSAT/LE07/C02/T1_TOA', LANDSAT8_T1_CALIBERATED_TOA='LANDSAT/LC08/C02/T1_TOA')
def code(path, table):
    """a file of the project that reads these collections"""
    if path != 'computing/lulc/misc.py': code('computing/lulc/misc.py', table)
    m = project.module(path); m.ee = Library(table); return m
