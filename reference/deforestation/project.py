"""Runs CoRE Stack's own functions for the risk of deforestation from its checkout, unchanged.

GDAL is not installed. `osgeo.gdal` is replaced by a small stand-in on rasterio, written here, which
reads and writes one band of a GeoTIFF. Earth Engine, folium, geemap and the project's settings are
replaced by empty modules, so nothing can call a server. Nothing is written in the checkout.
"""
import contextlib
import importlib
import io
import os
import pathlib
import sys
import types
import warnings

import numpy as np
import rasterio
from rasterio.transform import Affine

CHECKOUT = pathlib.Path(os.environ.get("CORE_STACK") or pathlib.Path(__file__).resolve().parents[2] / ".tools/core-stack-backend")
TYPES = {1: "uint8", 3: "int16", 5: "int32", 6: "float32", 7: "float64"}         # GDAL's own numbers
NAMES = {1: "Byte", 3: "Int16", 5: "Int32", 6: "Float32", 7: "Float64"}


class Band:
    def __init__(self, data):
        self.data = data
        self.DataType = next(k for k, v in TYPES.items() if v == data.dtype.name)

    def ReadAsArray(self):
        return self.data.copy()

    def GetMaximum(self):
        return None

    def ComputeRasterMinMax(self):
        return float(self.data.min()), float(self.data.max())


class Image:
    def __init__(self, path):
        with rasterio.open(path) as r:
            self.data, at, self.crs = r.read(1), r.transform, r.crs
        self.at = at.to_gdal()
        self.RasterYSize, self.RasterXSize = self.data.shape

    def GetGeoTransform(self):
        return self.at

    def GetProjection(self):
        return self.crs.to_wkt()

    def GetRasterBand(self, number):
        assert number == 1
        return Band(self.data)


class Writer:
    """A new file. It is written when the values are given, as the project gives them last."""

    def __init__(self, path, width, height, bands, kind, options=()):
        assert bands == 1
        self.path, self.shape, self.kind = path, (height, width), TYPES[kind]
        self.at = self.crs = self.nodata = None

    def SetProjection(self, wkt):
        self.crs = wkt

    def SetGeoTransform(self, at):
        self.at = at

    def GetRasterBand(self, number):
        assert number == 1
        return self

    def SetNoDataValue(self, v):
        self.nodata = v

    def WriteArray(self, a):
        assert a.shape == self.shape and self.at and self.crs
        if self.kind.startswith("int"):
            limits = np.iinfo(self.kind)
            assert a.min() >= limits.min and a.max() <= limits.max
        with rasterio.open(self.path, "w", driver="GTiff", height=self.shape[0], width=self.shape[1], count=1,
                           dtype=self.kind, crs=self.crs, transform=Affine.from_gdal(*self.at), nodata=self.nodata) as w:
            w.write(a.astype(self.kind), 1)

    def FlushCache(self):
        pass


def _stand_ins():
    gdal = types.ModuleType("osgeo.gdal")
    gdal.UseExceptions = lambda: None
    gdal.Open = Image
    gdal.GetDriverByName = lambda name: types.SimpleNamespace(Create=Writer)
    gdal.GetDataTypeName = NAMES.get
    gdal.GDT_Byte, gdal.GDT_Int16, gdal.GDT_Int32, gdal.GDT_Float32, gdal.GDT_Float64 = 1, 3, 5, 6, 7
    osgeo = types.ModuleType("osgeo")
    osgeo.gdal = gdal
    ee = types.ModuleType("ee")
    ee.image = types.SimpleNamespace(Image=object)                         # named in annotations only
    ee.Image = ee.Geometry = ee.FeatureCollection = ee.ImageCollection = object
    settings, tools = types.ModuleType("utilities.constants"), types.ModuleType("utilities.gee_utils")
    settings.SOI_DISTRICT = None
    for name in ("sync_raster_to_gcs", "check_task_status", "download_tif_from_gcs", "gcs_file_exists"):
        setattr(tools, name, None)
    package = types.ModuleType("computing")                                # without running its __init__
    package.__path__ = [str(CHECKOUT / "computing")]
    sys.modules.update({"osgeo": osgeo, "osgeo.gdal": gdal, "ee": ee, "folium": types.ModuleType("folium"),
                        "geemap": types.ModuleType("geemap"), "utilities": types.ModuleType("utilities"),
                        "utilities.constants": settings, "utilities.gee_utils": tools, "computing": package})


sys.dont_write_bytecode = True
_stand_ins()
RiskMaps = importlib.import_module("computing.forest_additionality.FinalClass").RiskMaps
estimate = importlib.import_module("computing.forest_additionality.deforestation_area_estimation").get_deforestation_area_estimation


@contextlib.contextmanager
def quiet():
    """The project prints a lot and changes the folder."""
    here = os.getcwd()
    try:
        with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings(), np.errstate(all="ignore"):
            warnings.simplefilter("ignore")
            yield
    finally:
        os.chdir(here)
