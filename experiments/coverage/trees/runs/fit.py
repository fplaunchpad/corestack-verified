"""The results of this rule as input of the areas of classes (native/class_areas), entries 208, 211 and 214, on made-up maps."""
import importlib.util, pathlib, sys
sys.dont_write_bytecode = True
import numpy as np
import rule as R
from rule import M
D = pathlib.Path(__file__).resolve().parents[2] / 'class_areas/runs'
def other(n):
    s = importlib.util.spec_from_file_location(n, D / (n + '.py')); m = importlib.util.module_from_spec(s); sys.modules[n] = m; s.loader.exec_module(m); return m
A = other('rule'); T = other('tables'); rng = np.random.default_rng(2)
S = (60, 60); w, h, a = R.ground(13.7, 3e-4, 3e-4, 60); area = np.repeat(a[:, None], 60, 1); ids = np.repeat(np.repeat([[1, 2], [3, 0]], 30, 0), 30, 1)
base = rng.choice([6, 13, 8, 12, 0], (15, 15), p=[.4, .1, .2, .28, .02]).repeat(4, 0).repeat(4, 1)
def year(): y = base.copy(); q = rng.random(S) < .15; y[q] = rng.choice([6, 13, 8, 12, 7, 0], q.sum()); return y
Y = [year() for _ in range(6)]; early, late = (R.usual_map(*x, 'tree') for x in (Y[:3], Y[3:]))
(s1, ring), (s2, _) = (R.patches(np.where(t == M, 0, t), w, h, a) for t in (early, late)); ch = R.change(s1, s2)
health = rng.choice([M, -1, 0, 1, 3, 5], S); lost = np.where((early == 1) & (late != 1), 3, np.where((early == 1) & (late == 1), 1, 0)); gain = np.where((early != 1) & (late == 1), 3, np.where((early == 1) & (late == 1), 1, 0))
over = R.overall(lost, gain, health, 'missing')
def check(name, maps, table, wanted):
    got = A.fast(3, area, ids, maps, table); bad = 0
    for k in range(3):
        for j, m in wanted.items(): bad += got[k][1][j][0] != int(area[(ids == k + 1) & m].sum())
    print(name, 'accepted, figures compared', 3 * len(wanted), 'different', bad)
check('208', [ch, over, early, ring], T.FRINGE, {0: ring == 1, 1: np.isin(ch, (6, 7)) & (early == 1), 2: (over == -1) & (early == 1), 3: np.isin(ch, (6, 7)) & (early == 1) & (ring == 1)})
c = [R.context(y, w, h, 0) for y in Y]; s, e = R.usual_context(*c[:3]), R.usual_context(*c[3:])
check('211', [s, e, Y[1], Y[4]], T.SHRUBS, {2: np.isin(s, (1, 2)), 3: s == 1, 4: (s == 1) & ((e == 0) | (e == M))})
check('214 density', [R.canopy(rng.choice([0, 1, M], S), early, 2, 'name')], T.DENSITY, {})
check('214 change', [over], T.CHANGE, {k: over == v for k, v in enumerate((-2, -1, 0, 1, 2))})
