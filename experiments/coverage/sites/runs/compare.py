"""The rules against CoRE Stack's own functions, where these run here."""
import sys, os, io, contextlib, warnings
sys.path.insert(0, os.path.dirname(__file__)); warnings.filterwarnings("ignore")
import numpy as np, geopandas as gpd
from fractions import Fraction as F
from math import radians, sin, cos, sqrt, pi
from shapely.geometry import LineString
import rule_1 as R, rule_2 as T
from load import module, ROOT
from faults_recharge import dd, burn, b as pix
from lithology_runs import run
from soil_runs import st, spec, nut, P, G
print("---- compare")
rng = np.random.default_rng(5)
ws = gpd.read_file(ROOT / "native/build/india/watersheds.json").set_crs(4326, allow_override=True).iloc[:6]
u = lambda p: (round(p[0] * 1e9) * 10 ** 6, round(p[1] * 1e9) * 10 ** 6)
x0, y0, x1, y1 = ws.total_bounds; ls = []
for k in range(60):
    p = np.array([rng.uniform(x0, x1), rng.uniform(y0, y1)]); q = [p]
    for _ in range(6): p = p + rng.normal(0, .004, 2); q.append(p)
    ls.append((int(rng.integers(0, 13)), LineString(q)))
L = gpd.GeoDataFrame({"ORDER": [o for o, _ in ls]}, geometry=[g for _, g in ls], crs=4326)
W = dd._compute_drainage_density(ws[["area_in_ha", "geometry"]], L)
r1 = []
for (_, w), (_, c) in zip(ws.iterrows(), W.iterrows()):
    g = w.geometry; parts = [g] if g.geom_type == "Polygon" else list(g.geoms)
    o = [[[u(p) for p in r.coords[:-1]] for r in [q.exterior, *q.interiors]] for q in parts]
    f = 1 / 298.257223563; e2 = f * (2 - f); la = radians(g.centroid.y); v = 1 - e2 * sin(la) ** 2
    kx, ky = round(pi / 180 * 6378137000 * cos(la) / sqrt(v)), round(pi / 180 * 6378137000 * (1 - e2) / v ** 1.5)
    r = R.density(o, [(k, [[u(p) for p in l.coords]]) for k, l in ls], kx, ky, round(w.area_in_ha * 1e8), 100)
    if r["plain"]: r1 += [(c.drainage_density_std * 1e6 / r["plain"], c.drainage_density_weighted * 1e6 / r["weighted"])]
print("density, code over rule, 13.5 degrees north:", np.min(r1, 0), np.max(r1, 0), "watersheds with lines", len(r1))
bad = n = 0
S = 278 * 10 ** 9
for _ in range(150):
    it = []
    for k in range(int(rng.integers(1, 5))):
        a, c, e, h = rng.integers(0, 90, 2).tolist() + rng.integers(7, 60, 2).tolist()
        j = rng.uniform(.001, .099, 4).round(5)          # no side on a line of the grid
        it.append((a / 10 + j[0], c / 10 + j[1], (a + e) / 10 + j[2], (c + h) / 10 + j[3], k + 1))
    with contextlib.redirect_stdout(io.StringIO()):
        try: got = burn([(pix(*q[:4]), float(q[4])) for q in it])[0]
        except ValueError: got = None
    q = lambda v: round(v * S)
    want = R.paint([([[[(q(a), q(c)), (q(e), q(c)), (q(e), q(h)), (q(a), q(h))]]], k) for a, c, e, h, k in it], S, "cut", "touched")
    if got is None: bad += want != "Small"; n += 1; continue
    want = np.array([[0 if v is None else v for v in l] for l in want]); n += want.size
    bad += want.shape != got.shape or (want != got).sum()
print("map of an attribute, code against cut and touched:", n, "pixels,", bad, "differ")
V = ["SAND", "SHALE", "AND", "LIMESTONE", "BASALT", "CLAY", "GNEISS", "SANDSTONE", "SCHIST"]
tx = lambda k: " ".join(rng.choice(V, k)); bad = 0
for _ in range(60):
    ro = [(tx(2), tx(3), tx(1)) for _ in range(4)]; aq = [(tx(1), tx(2), tx(1), int(rng.integers(0, 25))) for _ in range(6)]
    for g, r in zip(run(ro, [(*a[:3], float(a[3])) for a in aq]), ro):
        k, _, c, _ = R.rock_class(r, [(*a[:3], a[3] * 100) for a in aq], how="part", skip=0, once=0)
        w = (None, None, None) if k == 0 else (aq[k - 1][0], aq[k - 1][3], c)
        bad += tuple(None if x is None or x != x else x for x in g) != w
print("class of rock, code against part, 240 rocks:", bad, "differ")
bad = 0
for _ in range(4000):
    v = [int(x) for x in rng.integers(0, 6, rng.integers(0, 9))]; q = [(x, 1) for x in v]
    c = T.most(q, T.TOP, "missing", "after"); bad += st._aggregate_values(v, spec["topsoil_texture"]) != (None if c is None else T.TOP[c])
    c = T.most(q, T.DRAIN["from0"], "value", "after"); bad += st._aggregate_values(v, spec["soil_drainage_classes"]) != (None if c is None else T.DRAIN["from0"][c])
print("most frequent class, 8,000:", bad, "differ")
bad = half = 0
for _ in range(4000):
    v = [int(x) for x in rng.integers(0, 90000, rng.integers(1, 12))]
    a, c = st._aggregate_values([x / 1e4 for x in v], spec["topsoil_ph"]), T.summary([(x * 100, 1) for x in v], "missing")["mean"]
    d = (None if a is None else round(a * 1e4)) != c; bad += d
    k = [x for x in v if x]; half += d and 2 * sum(k) % (2 * len(k)) == len(k)
print("mean of a property, 4,000:", bad, "differ, of these exact halves", half)
