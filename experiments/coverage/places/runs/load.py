"""Loads single modules of CoRE Stack from the checkout, with stand-ins for Django, Celery, Earth Engine
and the parts of the project that need a server. utilities/pipelines is the project's own.
Nothing is written in the checkout."""
import importlib.util, sys, types
from pathlib import Path
from unittest.mock import MagicMock

ROOT = Path(__file__).resolve().parents[4]
CODE = ROOT / ".tools/core-stack-backend"
sys.dont_write_bytecode = True


class _App:
    def task(self, *a, **k):
        return lambda f: f


def _package(name, path):
    m = types.ModuleType(name)
    m.__path__ = [str(path)]
    sys.modules[name] = m


def stubs():
    if "nrm_app.celery" in sys.modules:
        return
    app = types.ModuleType("nrm_app.celery")
    app.app = _App()
    sys.modules["nrm_app"] = types.ModuleType("nrm_app")
    sys.modules["nrm_app.celery"] = app
    for n in ("ee", "boto3", "django", "django.conf", "geoadmin", "geoadmin.models", "nrm_app.settings",
              "computing.utils", "utilities.constants", "utilities.gee_utils", "utilities.geoserver_utils"):
        sys.modules[n] = MagicMock(name=n)
    for n in ("requests", "rasterio", "rasterio.features", "rasterio.mask", "rasterio.warp", "rasterio.windows",
              "rasterio.transform", "rasterio.enums", "rasterio.merge", "rasterio.crs"):
        try:
            importlib.import_module(n)
        except ImportError:
            sys.modules[n] = MagicMock(name=n)
    config = MagicMock(name="config")
    for n in ("DATA_DIR", "PRECOMPUTED_TEHSIL_WATERSHED_DIR", "PROJECT_ROOT", "AEZ_VECTOR_PATH", "LOCAL_ADMIN_BOUNDARY_DIR",
              "LULC_BASE_DIR", "VILLAGE_BOUNDARIES_DIR"):
        setattr(config, n, Path("/nowhere"))
    sys.modules["computing.config_loader"] = config
    sys.modules["utilities.constants"].ADMIN_BOUNDARY_GPKG = "none.gpkg"
    _package("utilities", CODE / "utilities")
    _package("computing", CODE / "computing")
    _package("computing.misc", CODE / "computing/misc")
    _package("computing.terrain_descriptor", CODE / "computing/terrain_descriptor")
    for p in ("facilities", "livestocks", "antyodaya"):
        _package("computing.misc." + p, CODE / "computing/misc" / p)


def module(name):
    stubs()
    return importlib.import_module(name)


def config(folder, name):
    import yaml
    return yaml.safe_load((CODE / "computing/misc" / folder / name).read_text())
