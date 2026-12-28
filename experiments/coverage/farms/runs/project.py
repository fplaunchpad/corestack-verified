"""Loads CoRE Stack's code for farms from the checkout, with empty modules for what is not installed here.
Nothing is written and nothing is asked of a server. `et`, `convert`, `tehsil` are the project's modules, and
`windows(start, end)` runs its loop over the years of an NDVI series."""
import ast, datetime, logging, pathlib, sys, types, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
root = pathlib.Path(__file__).resolve().parents[4]
checkout = root / '.tools/core-stack-backend'


class Any_(types.ModuleType):
    def __getattr__(self, name):
        if name.startswith('__'): raise AttributeError(name)
        return lambda *a, **k: None


def fake(name, path=None, **content):
    m = Any_(name); m.__path__ = [str(path)] if path else []
    for k, v in content.items(): setattr(m, k, v)
    sys.modules[name] = m
    if '.' in name: setattr(sys.modules[name.rsplit('.', 1)[0]], name.rsplit('.', 1)[1], m)
    return m


class Lulc: DOUBLE_CROPPING = 10; TRIPLE_ANNUAL_PERENNIAL = 11


try: import pyogrio                       # looks for pyarrow itself, so before the empty one
except ImportError: pass
try: import pyarrow
except ImportError:
    for n in ('pyarrow', 'pyarrow.compute', 'pyarrow.parquet'): fake(n)
fake('utilities'); fake('utilities.constants', BASE_DATA_DIR='/none', FARM_BOUNDARIES_PATH='/none', AEZ_GEOJSON='/none',
                        LOCAL_ET_RASTERS_PATH='/none', LulcClass=Lulc)
fake('computing', checkout / 'computing'); fake('computing.farm_boundaries', checkout / 'computing/farm_boundaries')
fake('computing.base_layer_setup')
import computing.farm_boundaries.convert as convert
import computing.farm_boundaries.tehsil_boundary as tehsil
import computing.farm_boundaries.et_intersection as et
logging.disable(logging.CRITICAL)


def windows(start, end):
    """The windows that `_generate_data` of ndvi_time_series.py makes for two dates."""
    tree = ast.parse((checkout / 'computing/misc/ndvi_time_series.py').read_text())
    f = next(n for n in tree.body if getattr(n, 'name', '') == '_generate_data')
    seen = []
    class Yes:
        def __getattr__(self, n): return self
        def __call__(self, *a, **k): return self
        def __gt__(self, o): return False
        def __str__(self): return 'x'
    def ndvi(*a): seen.append((a[4].date(), a[9].date())); return None, None
    space = dict(datetime=datetime, GEEAccount=Yes(), build_gee_helper_paths=Yes(), is_gee_asset_exists=lambda a: False,
                 _generate_ndvi=ndvi, check_task_status=Yes(), print=lambda *a: None)
    exec(compile(ast.Module([f], []), 'ndvi_time_series.py', 'exec'), space)
    ids, last = space['_generate_data']('x', [], 'a', 's', 'd', start, end, Yes(), 1, 1, 1)
    return seen, last
