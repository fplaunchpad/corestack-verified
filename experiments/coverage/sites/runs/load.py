"""Loads single modules of CoRE Stack from the checkout with stand-ins for Django, Celery,
Earth Engine and fiona. Nothing is written in the checkout."""
import importlib.util, sys, types
from pathlib import Path
from unittest.mock import MagicMock

ROOT = Path(__file__).resolve().parents[4]
CODE = ROOT / ".tools/core-stack-backend"
sys.dont_write_bytecode = True


class _App:
    def task(self, *a, **k):
        return lambda f: f


class _Lulc:
    pass


def _fiona():
    """fiona.open for one layer, by pyogrio through geopandas."""
    import geopandas as gpd
    from shapely.geometry import mapping
    m = types.ModuleType("fiona")

    class Open(list):
        def __init__(self, path, mode="r"):
            g = gpd.read_file(path)
            rows = g.drop(columns="geometry").to_dict("records")
            clean = lambda v: None if v is None or v != v else v
            super().__init__(
                {"geometry": mapping(s), "properties": {k: clean(v) for k, v in p.items()}}
                for s, p in zip(g.geometry, rows))
            self.bounds = tuple(g.total_bounds)
        def __enter__(self): return self
        def __exit__(self, *a): return False
    m.open = Open
    return m


def stubs():
    app = types.ModuleType("nrm_app.celery"); app.app = _App()
    sys.modules.setdefault("nrm_app", types.ModuleType("nrm_app"))
    sys.modules["nrm_app.celery"] = app
    for n in ("ee", "utilities", "utilities.gee_utils", "utilities.constants", "computing",
              "computing.utils", "computing.config_loader", "computing.local_compute_helper",
              "dpr", "clart_pkg"):
        if n not in sys.modules:
            sys.modules[n] = MagicMock(name=n)
    sys.modules["utilities.constants"].CRS_4326 = "EPSG:4326"
    if "fiona" not in sys.modules:
        sys.modules["fiona"] = _fiona()


def module(path, name=None):
    stubs()
    p = CODE / path
    package = "cs_" + p.parent.name
    if package not in sys.modules:
        k = types.ModuleType(package); k.__path__ = [str(p.parent)]; sys.modules[package] = k
    name = f"{package}.{p.stem}"
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, p)
    m = importlib.util.module_from_spec(spec); sys.modules[name] = m
    spec.loader.exec_module(m)
    return m
