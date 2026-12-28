"""Loads the project's code from the checkout, with stand-ins for Django, the queue and Earth Engine, and the data."""
import importlib, json, sys, types
from pathlib import Path
from unittest.mock import MagicMock
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[4]
CO = ROOT / '.tools/core-stack-backend'
BUILD = ROOT / 'native/build'


def stub(name, **k):
    m = MagicMock(name=name); m.__path__ = []; m.__name__ = name; m.__spec__ = None
    for a, b in k.items(): setattr(m, a, b)
    sys.modules[name] = m
    if '.' in name:
        up, last = name.rsplit('.', 1)
        if up in sys.modules: setattr(sys.modules[up], last, m)
    return m


def package(name):
    m = types.ModuleType(name); m.__path__ = [str(CO / name.replace('.', '/'))]; sys.modules[name] = m


def ready(ee=None):
    for n in ('computing', 'computing.soil_health', 'computing.cropping_intensity', 'computing.forest_additionality', 'computing.misc',
              'computing.tree_in_grassland', 'computing.tree_health', 'computing.tree_health.gee', 'computing.forest_fringe', 'utilities'): package(n)
    app = types.SimpleNamespace(task=lambda *a, **k: (lambda f: f))
    stub('nrm_app'); stub('nrm_app.celery', app=app); stub('nrm_app.settings')
    here = Path('/nowhere')
    class Paths(types.ModuleType):
        def __getattr__(self, n):
            if n.startswith('__'): raise AttributeError(n)
            return (lambda *a, **k: here) if n.islower() else here
    sys.modules['computing.config_loader'] = Paths('computing.config_loader')
    for n in ('requests', 'computing.base_layer_setup', 'computing.utils', 'computing.path_utils', 'utilities.gee_utils', 'utilities.geoserver_utils', 'utilities.geoserver_sync_gate',
              'gee_computing', 'gee_computing.models', 'projects', 'projects.models', 'dotenv', 'environ'): stub(n)
    if ee is not None: sys.modules['ee'] = ee
    else: stub('ee')
    c = types.ModuleType('utilities.constants')
    import enum, re
    text = (CO / 'utilities/constants.py').read_text()
    body = re.search(r'^class LulcClass\(IntEnum\):\n(?:    .*\n|\n)+', text, re.M).group(0)
    exec(body, {'IntEnum': enum.IntEnum}, c.__dict__)       # only the codes, not the settings of the file
    c.__getattr__ = lambda n: (_ for _ in ()).throw(AttributeError(n)) if n.startswith('__') else MagicMock(name=n)
    sys.modules['utilities.constants'] = c


def module(name): return importlib.import_module(name)
def published(): return json.load(open(BUILD / 'pipelines/B/crop_intensity.chik_ballapur_chintamani_intensity.json'))
