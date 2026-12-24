"""CoRE Stack's tile loop, run on daily rain with NumPy in place of CuPy.

process_tile and calculate_runoff_cupy are taken from the source at run time.
Raster loading and storage are replaced by lists, one pixel per rain series."""
import ast, logging, types
from collections import defaultdict
import numpy as np
import source

class Cupy:
    """NumPy under the CuPy name, with a memory pool that does nothing."""
    get_default_memory_pool = staticmethod(lambda: types.SimpleNamespace(free_all_blocks=lambda: None))
    def __getattr__(self, name): return getattr(np, name)

def method(repo, path, name, env):
    fn, = [n for n in ast.walk(ast.parse(source.text(repo, path))) if isinstance(n, ast.FunctionDef) and n.name == name]
    fn.decorator_list = []
    exec(compile(ast.Module([fn], []), path, 'exec'), env)
    return env[name]

def run(repo, lead_in, rain, retentions):
    """rain is days by pixels, lead_in the five days before. Returns runoff and
    the antecedent total the loop used, both days by pixels."""
    used, out = [], defaultdict(dict)
    formula = source.gpu_function(repo)
    def runoff(P, P5, *s): used.append(np.array(P5)); return formula(P, P5, *s)
    day = lambda i, r: dict(data=np.array(r, np.float32)[None, :], timestamp=i)
    path = 'computing/hydrology_gpu/algorithms/tiled_timeseries.py'
    env = dict(np=np, cp=Cupy(), defaultdict=defaultdict, ANTECEDENT_DAYS=5, gc=types.SimpleNamespace(collect=lambda: None),
               LegacyCodes=types.SimpleNamespace(calculate_runoff_cupy=runoff),
               rainfall=types.SimpleNamespace(LoadTile_from_database=lambda *a, **k: types.SimpleNamespace(main=lambda: (day(i, r) for i, r in enumerate(rain)))),
               Runoff=lambda: types.SimpleNamespace(load_sr_inputs=lambda: (None,)*3, sr_for=lambda *a: [np.full((1, len(rain[0])), s) for s in retentions]))
    total = method(repo, path, 'antecedent_sum', env)
    me = types.SimpleNamespace(tile_shapes=lambda b: [1], logger=logging.getLogger('tile'), _empty_series_entry=list,
        antecedent_sum=lambda im: total(im) if total.__code__.co_argcount == 1 else total(None, im),
        load_lead_in_images=lambda *a: [day(0, r)['data'] for r in lead_in],
        add_to_series=lambda series, ws, raster, name: out[id(series)].__setitem__(name, np.array(raster)[0]),
        write_tile_series=lambda i, a, b: out.__setitem__('runoff', out[id(b)]))
    tile = types.SimpleNamespace(bounds=None, width=1, height=1, rasterize_by_id=lambda s: np.ones((1, len(rain[0])), int))
    method(repo, path, 'process_tile', env)(me, tile, 0, 1)
    q = out['runoff']
    return np.array([q[i] for i in range(len(rain))]), np.array(used)[:, 0, :]
