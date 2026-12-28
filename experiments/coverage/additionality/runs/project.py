"""Loads CoRE Stack's forest code from the checkout, unchanged, with stand-ins for what is not installed.

GDAL's Python module is replaced by a few functions on rasterio. In ModelEvaluation three methods that need
OGR are replaced as a whole: the outline of the mask, the sums in a cell, and burning the residuals.
Run with a Python that has rasterio, geopandas and shapely. SciPy is not in that one, so its two functions are
handed to another Python, .tools/venv, which has it.
"""
import pickle, subprocess, sys, types
from pathlib import Path
import numpy as np, rasterio
import shapely.ops
from rasterio import features
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[4]
CO = ROOT / '.tools/core-stack-backend'


class Band:
    def __init__(s, d): s.d = d
    def ReadAsArray(s):
        with rasterio.open(s.d.fn) as r: return r.read(1)
    def GetMaximum(s):
        with rasterio.open(s.d.fn) as r: v = r.tags(1).get('STATISTICS_MAXIMUM')
        return None if v is None else float(v)
    def SetNoDataValue(s, v): s.d.nodata = v
    def WriteArray(s, a):
        t = s.d.t; a = np.asarray(a)
        a = a.astype(t) if t.startswith('float') else np.clip(np.trunc(a), np.iinfo(t).min, np.iinfo(t).max).astype(t)
        with rasterio.open(s.d.fn, 'w', driver='GTiff', width=s.d.RasterXSize, height=s.d.RasterYSize, count=1, dtype=t, crs=s.d.crs, transform=s.d.tr, nodata=s.d.nodata) as w: w.write(a, 1)
    def FlushCache(s): pass


class Data:
    def __init__(s, fn, w=None, h=None, t=None):
        s.fn, s.nodata, s.t = str(fn), None, t
        if w is None:
            with rasterio.open(fn) as r: s.RasterXSize, s.RasterYSize, s.crs, s.tr = r.width, r.height, r.crs, r.transform
        else: s.RasterXSize, s.RasterYSize = w, h
    def GetRasterBand(s, i): return Band(s)
    def GetGeoTransform(s): return s.tr.to_gdal()
    def SetGeoTransform(s, g): s.tr = rasterio.Affine.from_gdal(*g)
    def GetProjection(s): return s.crs.to_wkt()
    def SetProjection(s, p): s.crs = rasterio.crs.CRS.from_wkt(p)
    def FlushCache(s): pass


class Any(types.ModuleType):
    def __getattr__(s, n):
        if n.startswith('__'): raise AttributeError(n)
        return Any(n)
    def __call__(s, *a, **k): return None


def add(name, m): sys.modules[name] = m; return m


gdal = types.ModuleType('osgeo.gdal'); gdal.UseExceptions = lambda: None; gdal.Open = lambda fn, *a: Data(fn)
gdal.GDT_Int16, gdal.GDT_Float32, gdal.GDT_Byte = 'int16', 'float32', 'uint8'
gdal.GetDriverByName = lambda n: types.SimpleNamespace(Create=lambda fn, w, h, c, t, options=None: Data(fn, w, h, t))
const = types.ModuleType('osgeo.gdalconst'); const.GA_ReadOnly = 0
osgeo = types.ModuleType('osgeo'); osgeo.gdal, osgeo.ogr, osgeo.osr, osgeo.gdalconst = gdal, Any('osgeo.ogr'), Any('osgeo.osr'), const
for n, m in (('osgeo', osgeo), ('osgeo.gdal', gdal), ('osgeo.gdalconst', const), ('osgeo.ogr', osgeo.ogr), ('osgeo.osr', osgeo.osr)): add(n, m)
for n in ('ee', 'folium', 'geemap', 'matplotlib', 'matplotlib.pyplot', 'seaborn', 'utilities', 'utilities.constants', 'utilities.gee_utils'): add(n, Any(n))
for n in ('computing', 'computing.forest_additionality'):
    p = types.ModuleType(n); p.__path__ = [str(CO / n.replace('.', '/'))]; add(n, p)

WORK = """
import pickle, sys
from scipy.ndimage import distance_transform_edt
from scipy.spatial import Voronoi
name, x = pickle.load(sys.stdin.buffer)
if name == 'edt': y = distance_transform_edt(x)
else: v = Voronoi(points=x); y = v.vertices, v.ridge_vertices
pickle.dump(y, sys.stdout.buffer, 4)
"""


def scipy_there(name, x):
    r = subprocess.run([str(ROOT / '.tools/venv/bin/python'), '-B', '-c', WORK], input=pickle.dumps((name, x), 4), stdout=subprocess.PIPE, check=True, env={})
    return pickle.loads(r.stdout)


def voronoi(points):
    v, r = scipy_there('voronoi', points); return types.SimpleNamespace(vertices=v, ridge_vertices=r)


for n in ('scipy', 'scipy.stats', 'scipy.ndimage', 'scipy.spatial'): add(n, Any(n))
sys.modules['scipy.ndimage'].distance_transform_edt = lambda a: scipy_there('edt', a)
sys.modules['scipy.spatial'].Voronoi = voronoi

from computing.forest_additionality.GEE_Manager import GEEManager
from computing.forest_additionality.VulnerabilityMap import VulnerabilityMap
from computing.forest_additionality.ModelEval import ModelEvaluation
from computing.forest_additionality.FC_Change import generate_afforestation_mask
from computing.forest_additionality.deforestation_area_estimation import get_deforestation_area_estimation

manager = GEEManager.__new__(GEEManager)      # without its start, which logs in


def save(fn, a, x0=8_000_000.0, y0=1_700_000.0, step=25.0, crs='EPSG:6933', down=None, **k):
    a = np.asarray(a)
    with rasterio.open(fn, 'w', driver='GTiff', width=a.shape[1], height=a.shape[0], count=1, dtype=a.dtype, crs=crs,
                       transform=rasterio.Affine(step, 0, x0, 0, -(down or step), y0), **k) as w: w.write(a, 1)


def load(fn):
    with rasterio.open(fn) as r: return r.read(1)


class Evaluation(ModelEvaluation):
    def create_mask_polygon(self, mask):
        import geopandas as gpd
        from shapely.geometry import shape
        with rasterio.open(mask) as r:
            a = r.read(1); g = [shape(s) for s, v in features.shapes(a, mask=a > 0, transform=r.transform)]
            gpd.GeoDataFrame(geometry=g, crs=r.crs).to_file('POLYGONIZED_MASK.shp')
    def zonal_stats(self, vector_path, raster_path, nodata_value=None, global_src_extent=False):
        import geopandas as gpd
        with rasterio.open(raster_path) as r: a, t = r.read(1), r.transform
        g = gpd.read_file(vector_path).geometry
        return [{'sum': float(a[(features.rasterize([(s, 1)], out_shape=a.shape, transform=t, dtype='uint8') == 1) & (a != nodata_value)].sum(dtype='float64'))} for s in g]
    def vector_to_raster(self, *a, **k): pass
