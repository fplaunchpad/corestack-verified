"""The project's own functions beside rule_1.py and rule_2.py, on made-up data and on real outlines (counts only)."""
import json, random
import geopandas as gpd, numpy as np, pandas as pd
from shapely.geometry import Point, box, shape
import rule_1 as a, rule_2 as b
from rule_2 import M
from load import ROOT, module, config
from faults import frame, village, facility, nearest

rng = random.Random(3)
G = 10**12                                    # positions on a grid of 0.001 degree
deg = lambda u: u / a.UNIT
rect = lambda w, s, e, n: [[[(w, s), (e, s), (e, n), (w, n)]]]
geo = lambda r: box(*[deg(v) for v in r])


def some(lo=0, hi=300, side=60):
    x, y = rng.randrange(lo, hi), rng.randrange(lo, hi)
    return tuple(v * G for v in (x, y, x + rng.randrange(1, side), y + rng.randrange(1, side)))


s = module("computing.terrain_descriptor.store_watersheds_for_tehsils")
c = module("computing.misc.green_credit_local_compute")._compute_green_credit_for_watersheds
w_ = module("computing.misc.nrega_local_compute")._compute_nrega_for_watersheds
inv = module("computing.misc.facilities.pipeline")._inventory
off = first = largest = given = works = pairs = sel = 0
odd = lambda: (rng.randrange(0, 360) * G + 1234567, rng.randrange(0, 360) * G + 7654321)     # never on a side
for _ in range(300):
    t, ws = some(100, 101, 150), [some() for _ in range(8)]
    g = gpd.GeoDataFrame({"uid": range(1, 9)}, geometry=[geo(r) for r in ws], crs=4326)
    got = set(s._select_microwatersheds_for_tehsil(g, geo(t), False).uid)
    want = {n for n, _ in a.of_tehsil([(("a", "b", "c"), rect(*t))], ("a", "b", "c"), [(i + 1, rect(*r)) for i, r in enumerate(ws)], "touch", 0)[3]}
    sel += got != want
    f = some()
    r = c(g, gpd.GeoDataFrame({"n": [1]}, geometry=[geo(f)], crs=4326))
    u = int(r.uid.iloc[0]) if len(r) else 0
    rule = [a.of_features([(i + 1, rect(*r)) for i, r in enumerate(ws)], [rect(*f)], p)[0] for p in ("first", "largest")]
    given += u > 0
    off += (u > 0) != (rule[0][1] > 0)
    first += u != rule[0][1]
    largest += u != rule[1][1]
    ps = [odd() for _ in range(6)]
    q = w_(g, gpd.GeoDataFrame({"n": range(6)}, geometry=[Point(deg(x), deg(y)) for x, y in ps], crs=4326))
    works += [int(i in set(q.n)) for i in range(6)] != a.works([rect(*r) for r in ws], ps)[0]
    i = inv(frame([facility(k, "s", deg(x), deg(y)) for k, (x, y) in enumerate(ps, 1)]), frame([village("v", geo(r), k, k) for k, r in enumerate(ws, 1)]))
    pairs += sorted(zip(i.facility_uid, i.village_id)) != [(x, y) for x, y, _ in a.inventory([(k, rect(*r)) for k, r in enumerate(ws, 1)], [(k, p, "f") for k, p in enumerate(ps, 1)])[0]]
print("130 touch, of 300:", sel, "differ")
print("256, of 300,", given, "given: found or not", off, "- not the first of the list", first, "- not the largest", largest)
print("350, 6 works each, of 300:", works, "differ.  345, of 300:", pairs, "differ")

n = bad = 0
for file in ("native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json", "native/build/india/watersheds.json"):
    for ft in json.load(open(ROOT / file))["features"]:
        g = shape(ft["geometry"])
        o = [[[(a.near(a.F(x) * a.UNIT), a.near(a.F(y) * a.UNIT)) for x, y in r.coords[:-1]] for r in (p.exterior, *p.interiors)] for p in getattr(g, "geoms", [g])]
        p, q = a.inner_point(o), g.representative_point()
        n += 1
        bad += max(abs(deg(p[0]) - q.x), abs(deg(p[1]) - q.y)) > 1e-9
print("344 point of a village:", n, "outlines,", bad, "differ by more than 10^-9 degree")

wrong = far = n = 0
worst = 0
for _ in range(60):
    x, y = rng.uniform(75, 85), rng.uniform(8, 35)
    fs = [(rng.uniform(x - .2, x + .2), rng.uniform(y - .2, y + .2)) for _ in range(12)]
    near, _ = nearest([village("v", box(x - .01, y - .01, x + .01, y + .01), 1)], [facility(i, "s", *p) for i, p in enumerate(fs, 1)], "min", ("s",))
    v = module("computing.misc.facilities.pipeline")._village_points(frame([village("v", box(x - .01, y - .01, x + .01, y + .01), 1)])).iloc[0]
    u = lambda z: round(z * a.UNIT)
    at = (u(v["_village_lon"]), u(v["_village_lat"]))
    _, i, d, _ = a.nearest([at], [(1, (u(p), u(q))) for p, q in fs], 1)[0][0]
    j, dj = near.facility_uid.iloc[0], near.nearest_distance_km.iloc[0] * 1000
    worst = max(worst, abs(a.metres(at, tuple(map(u, fs[j - 1]))) - dj))
    wrong += i != j
    far = max(far, dj - d)
print("344 nearest, of 60:", wrong, "another facility, up to", round(far), "m farther; same facility: largest difference", round(worst, 3), "m (rounding to 1 m)")

m = module("computing.misc.livestocks.pipeline")
cfg, schema = config("livestocks", "livestocks_pipeline.yaml"), config("livestocks", "livestocks_schema.yaml")
names = cfg["metrics"]["sidecar_columns"][1:]
rows = [[rng.choice([None, rng.randrange(500)]) if rng.random() < .3 else rng.randrange(500) for _ in names] for _ in range(500)]
j = m._derive_livestock_metrics(pd.DataFrame(rows, columns=names), schema)
out = [x + "_total" for x in ("cattle", "buffalo", "sheep", "goat", "pig", "large_animals", "small_animals", "all_livestock")]
bad = sum([int(v) for v in r] != [f[0] for f in b.livestock([(1, [M if x is None else x for x in q])], 1, 1)[0]] for r, q in zip(j[out].to_numpy(), rows))
print("346 with quiet = 1, of 500:", bad, "differ")

an = module("computing.misc.antyodaya.pipeline")
bad = 0
for _ in range(200):
    k = rng.randrange(1, 12)
    rec = {i: (rng.choice([None, rng.randrange(0, 10**6)]), rng.choice([None, "HIGH", "MEDIUM", "LOW"])) for i in range(1, 8)}
    vs = [(rng.randrange(1, 10), rng.randrange(1, 3)) for _ in range(k)]
    f = pd.DataFrame([dict(TEHSIL=g, village_key=v if v in rec else None, x_cat_value=rec.get(v, (None,))[0], x_cat_cluster=rec.get(v, (0, None))[1]) for v, g in vs])
    r = an._overview(f, ["TEHSIL"], {"category_value": ["x_cat_value"], "category_cluster": ["x_cat_cluster"]})
    layer = [(i, [M, M if x is None else x, M, M if c is None else ["HIGH", "MEDIUM", "LOW"].index(c) + 1]) for i, (x, c) in rec.items()]
    for q, z in zip(r.itertuples(), b.summary(vs, layer, "each", "skip", "equal")):
        mean = q.x_cat_value_mean
        same = (q.TEHSIL, q.admin_village_rows, q.matched_antyodaya_rows) == (z[0], z[1], z[3]) and (q.x_cat_cluster_high_count, q.x_cat_cluster_medium_count, q.x_cat_cluster_low_count, q.x_cat_cluster_no_data_count) == z[8]
        bad += not (same and (mean != mean if z[6][1] else abs(mean - z[6][0]) <= .501))
print("349 with each, skip, equal, of 200:", bad, "differ")

h = module("computing.local_compute_helper")
bad = 0
for _ in range(200):
    own = [rng.choice([None, 399, 400, 401, 500]) for _ in range(4)] if rng.random() < .8 else [None] * 4
    side = [rng.choice([.015, .02, .03]) for _ in range(4)]
    g = gpd.GeoDataFrame({"uid": range(1, 5), "area_in_ha": own}, geometry=[box(77, 13, 77 + z, 13 + z) for z in side], crs=4326)
    sh = [round(v * 1e4) for v in g.to_crs(6933).area]
    e = b.eligible(4, [(i, [M if o is None else o * 10**8, z]) for i, (o, z) in enumerate(zip(own, sh), 1)], [(i, [0]) for i in range(1, 5)], "column", 4 * 10**10)
    bad += list(h.filter_large_watersheds(g).uid) != [i for i, z in enumerate(e, 1) if z[1][0] == 1]
print("129 with column, of 200:", bad, "differ")
