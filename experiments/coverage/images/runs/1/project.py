"""Loads the project's own functions from the checkout, with the real Earth Engine library and stand-ins for the settings."""
import importlib.util, pathlib, sys, types
sys.dont_write_bytecode = True
CODE = pathlib.Path(__file__).resolve().parents[5] / '.tools/core-stack-backend'


class Names(types.ModuleType):
    """a module in which each unknown name is its own text"""
    def __getattr__(self, k):
        if k.startswith('__'): raise AttributeError(k)
        return k


def stub(name, **have): m = Names(name); m.__path__ = []; m.__dict__.update(have); sys.modules[name] = m; return m


for n in ('utilities', 'utilities.constants', 'utilities.gee_utils', 'utilities.geoserver_utils', 'utilities.logger', 'nrm_app', 'nrm_app.settings', 'nrm_app.celery', 'computing', 'computing.lulc', 'computing.lulc.misc', 'computing.lulc.utils', 'computing.et_downscale', 'computing.utils'): stub(n)
sys.modules['utilities.constants'].__dict__.update(VEGETATION_INDEX_OF_16_DAY='MODIS/061/MOD13Q1', HARMONIZED_LANDSAT_SENTINEL='NASA/HLS/HLSL30/v002', NBAR_MSI='NASA/HLS/HLSS30/v002', SENTINEL1_GRD='COPERNICUS/S1_GRD', LAND_COVER_CLASSIFICATION_10_METER='GOOGLE/DYNAMICWORLD/V1')


def module(path):
    """a file of the checkout, such as computing/misc/hls_interpolated_ndvi.py"""
    name = path[:-3].replace('/', '.'); s = importlib.util.spec_from_file_location(name, CODE / path); m = importlib.util.module_from_spec(s); sys.modules[name] = m; s.loader.exec_module(m); return m
