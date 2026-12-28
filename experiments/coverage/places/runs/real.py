"""How much the choices change on real outlines: the 114 watersheds and 443 village outlines of Chintamani.
The union of the village outlines stands for the tehsil. Prints counts only, no name and no number of a village."""
import json
import geopandas as gpd, numpy as np
from shapely.geometry import Point
from load import ROOT, module

w = gpd.read_file(ROOT / "native/build/india/watersheds.json").to_crs(4326)
v = gpd.read_file(ROOT / "native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json").to_crs(4326)
t = v.geometry.buffer(0).union_all()
part = w.geometry.intersection(t).area / w.geometry.area
print("watersheds", len(w), "that meet the villages", int(w.intersects(t).sum()))
for least in (0, .001, .01, .05, .1, .5):
    print("  share above", least, int((part > least).sum()))
area = w.to_crs(6933).area / 1e4
print("400 ha by the attribute and by the outline:", int((w.area_in_ha.astype(float) > 400).sum()), int((area > 400).sum()))

m = module("computing.misc.facilities.pipeline")
rng = np.random.default_rng(7)
x0, y0, x1, y1 = w.total_bounds
n = 20000
f = gpd.GeoDataFrame({"facility_uid": range(n), "facility_name": "f"}, geometry=[Point(a, b) for a, b in zip(rng.uniform(x0, x1, n), rng.uniform(y0, y1, n))], crs=4326)
a = v.rename(columns={"vill_name": "NAME", "tehsil": "TEHSIL", "vill_ID": "village_id"}).copy()
a["fid"] = range(len(a))
for c in ("pc11_state_id", "pc11_district_id", "pc11_subdistrict_id", "state_name", "district_name"):
    a[c] = "x"
r = m._inventory(f, a)
print("made-up facilities inside", r.facility_uid.nunique(), "rows", len(r))

c = module("computing.misc.green_credit_local_compute")
g = next(getattr(c, k) for k in dir(c) if k.startswith("_compute") or k.startswith("compute_green"))
from shapely.geometry import box
s = gpd.GeoDataFrame({"s": range(2000)}, geometry=[box(a, b, a + .005, b + .005) for a, b in zip(rng.uniform(x0, x1, 2000), rng.uniform(y0, y1, 2000))], crs=4326)
r = g(w[["uid", "geometry"]], s)
wrong = 0
for q in r.itertuples():
    k = w.geometry.intersection(q.geometry).area
    wrong += w.uid[k.idxmax()] != q.uid
print("made-up squares of 0.005 degree:", len(r), "meet a watershed,", wrong, "are not given to the one with the largest part")
