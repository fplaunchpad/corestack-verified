"""Runs clart_layer of CoRE Stack on a small stand-in for Earth Engine made of numpy arrays, beside sections 5 and 6."""
import sys, os, warnings; sys.path.insert(0, os.path.dirname(__file__)); warnings.filterwarnings("ignore")
import numpy as np
from fractions import Fraction as F
import rule_1 as R
from load import module
arr = lambda o: o.a if isinstance(o, Im) else o
class Im:
    def __init__(s, a): s.a = a if not isinstance(a, str) else DATA[a]
    def _b(f): return lambda s, o: Im(f(np.asarray(s.a, float), arr(o)))
    add, subtract, multiply = _b(np.add), _b(np.subtract), _b(np.multiply)
    divide = _b(lambda a, b: np.divide(a, b, out=np.zeros(np.broadcast(a, b).shape), where=np.asarray(b) != 0))   # as documented
    eq, neq, lte, gte, gt = _b(np.equal), _b(np.not_equal), _b(np.less_equal), _b(np.greater_equal), _b(np.greater)
    And, Or = _b(lambda a, b: (a != 0) & (b != 0)), _b(lambda a, b: (a != 0) | (b != 0))
    def tan(s): return Im(np.tan(s.a))
    def clip(s, g): return s
    def select(s, b): return s
    def where(s, m, v): return Im(np.where(arr(m) != 0, arr(v), s.a))
    def reduceRegion(s, reducer, **k): v = Im(reducer(s.a)); return type("D", (), {"get": lambda q, n: v})()
DATA = {}
m = module("computing/clart/clart.py"); e = m.ee; m.print = lambda *a: None
e.Image = Im; e.Number = lambda v: v if isinstance(v, Im) else Im(np.asarray(v)); e.Terrain.slope = lambda i: i
e.Reducer.max.return_value, e.Reducer.min.return_value = np.max, np.min
m.valid_gee_text = lambda s: s; m.get_gee_asset_path = lambda *a: "p/"; m.is_gee_asset_exists = lambda a: False
m.SRTM_DIGITAL_ELEVATION, m.INDIA_LINEAMENTS, m.GEE_LITHOLOGY_ASSET_PATH = "dem", "lin", "l/"
def code(dd, lin, rock, percent):
    DATA.update({"dem": np.degrees(np.arctan(np.array(percent, float) / 100)), "lin": np.array(lin, float),
                 "p/drainage_density_d_b": np.array(dd, float), "l/s/s_lithology": np.array(rock, float)})
    got = []
    m.export_raster_asset_to_gee = lambda image, **k: got.append(image.a)
    m.clart_layer("s", "d", "b"); return [int(v) for v in got[0]]
if __name__ == "__main__":
    print("all flat, good recharge      ", code([0, 1], [1, 1], [1, 1], [0, 0]))
    print("one steep pixel: 5% and 60%  ", code([0, 1, 1], [1, 1, 1], [1, 1, 1], [5, 60, 100]), " with one of 313%:", code([0, 1, 1], [1, 1, 1], [1, 1, 1], [5, 60, 313]))
    print("equal density everywhere     ", code([3, 3], [0, 0], [2, 2], [1, 100]))
    print("no class of rock (0)         ", code([0, 1], [1, 0], [0, 0], [1, 100]))
    rng = np.random.default_rng(2); bad = n = 0
    for _ in range(400):
        k = 12; dd, li, ro, sl = rng.integers(0, 1001, k), rng.integers(0, 2, k), rng.integers(1, 4, k), rng.integers(0, 101, k)
        if sl.max() == 0: continue
        rc = R.recharge([(1, int(d), int(l), int(q)) for d, l, q in zip(dd, li, ro)])
        w = R.clart([(1, c, F(int(s), 100) ** 2) for c, s in zip(rc, sl)])
        M = int(sl.max())
        for a, b, s in zip(code(dd, li, ro, sl), w, sl):
            if any(100 * int(s) == q * M for q in (20, 25, 30)): continue        # on a limit the tangent is rounded
            n += 1; bad += a != b
    print("random pixels", n, "differ", bad)
