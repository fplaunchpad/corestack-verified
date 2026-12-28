"""Runs the project's own functions on made-up data, for faults.md. All places, names and numbers are made up."""
import sys, tempfile, contextlib, io
from pathlib import Path
import geopandas as gpd, numpy as np, pandas as pd
from shapely.geometry import Point, Polygon, box
from load import module, config

def show(title, f):
    print("\n##", title)
    try:
        f()
    except Exception as e:
        print("  stops:", type(e).__name__, str(e)[:160])


# 130: watersheds of a tehsil
def tehsils():
    s = module("computing.terrain_descriptor.store_watersheds_for_tehsils")
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        names = [("Aa", "Bb", "Kota (North)"), ("Aa", "Bb", "Kota North"), ("Aa", "Bb", "कोटा"), ("Aa", "Bb", "लोटा"),
                 ("Aa", "Bb", None), ("Aa", "Bb", "None")]
        shapes = [box(i, 0, i + 1, 1) for i in (0, 10, 20, 30, 40, 50)]
        gpd.GeoDataFrame({"STATE": [n[0] for n in names], "District": [n[1] for n in names], "TEHSIL": [n[2] for n in names]},
                         geometry=shapes, crs=4326).to_file(d / "t.geojson", driver="GeoJSON")
        w = gpd.GeoDataFrame({"uid": ["in", "beside", "corner", "part", "far"]},
                             geometry=[box(0.2, 0.2, 0.8, 0.8), box(1, 0, 2, 1), box(1, 1, 2, 2), box(-1, 0, 0.001, 1), box(5, 5, 6, 6)], crs=4326)
        w.to_file(d / "w.geojson", driver="GeoJSON")
        g = s._prepare_tehsil_boundaries(str(d / "t.geojson"))
        for r in g.itertuples():
            print("  key", repr(r._1 if hasattr(r, "_1") else g.loc[r.Index, "__key"]), "name", r.TEHSIL, "area in square degrees", r.geometry.area)
        one = box(0, 0, 1, 1)
        print("  watersheds of the square:", list(s._select_microwatersheds_for_tehsil(w, one, False).uid))


# 129: area of a watershed
def large():
    h = module("computing.local_compute_helper")
    sq = [box(77, 13, 77.03, 13.03)] * 4
    for col in ([500, None, 400, 400.01], [None] * 4, ["500", "1,200", "400", "x"]):
        g = gpd.GeoDataFrame({"uid": [1, 2, 3, 4], "area_in_ha": col}, geometry=sq, crs=4326)
        print("  area_in_ha", col, "kept", list(h.filter_large_watersheds(g).uid))
    g = gpd.GeoDataFrame({"uid": [1]}, geometry=sq[:1], crs=4326)
    print("  the outline alone has", round(float(h.get_watershed_areas_in_hectares(g).iloc[0]), 1), "ha")


# 256: first watershed
def first():
    m = module("computing.misc.green_credit_local_compute")
    f = next(getattr(m, n) for n in dir(m) if "watershed" in n and n.startswith("_compute") or n.startswith("compute_green"))
    print("  function", f.__name__)
    a, b, c = box(0, 0, 1, 1), box(1, 0, 2, 1), box(2, 0, 3, 1)
    site = gpd.GeoDataFrame({"site": ["99% in b", "point on the side of a and b", "beside c", "in all"]},
                            geometry=[box(0.99, 0.2, 1.99, 0.8), Point(1, 0.5), box(3, 0, 4, 1), box(0.5, 0.1, 2.5, 0.9)], crs=4326)
    for order in ("abc", "cba", "bca"):
        w = gpd.GeoDataFrame({"uid": list(order)}, geometry=[dict(a=a, b=b, c=c)[k] for k in order], crs=4326)
        r = f(w, site)
        print("  list", order, dict(zip(r.site, r.uid)))
    rng = np.random.default_rng(1)
    bad = 0
    for _ in range(200):
        p = rng.permutation(100)
        cells = [box(i % 10, i // 10, i % 10 + 1, i // 10 + 1) for i in p]
        w = gpd.GeoDataFrame({"uid": range(100)}, geometry=cells, crs=4326)
        x, y = rng.uniform(1, 8, 2)
        s = box(x, y, x + 1.5, y + 1.5)
        r = f(w, gpd.GeoDataFrame({"site": [1]}, geometry=[s], crs=4326))
        bad += int(r.uid.iloc[0]) != min(i for i, k in enumerate(cells) if k.intersects(s))
    print("  not the first of the list in", bad, "of 200 made-up cases")


# 344, 345: facilities
def village(name, geom, fid, vid=1):
    return dict(fid=fid, pc11_state_id="1", pc11_district_id="1", pc11_subdistrict_id="1", pc11_village_id=vid, village_id=vid,
                NAME=name, state_name="Aa", district_name="Bb", TEHSIL="Cc", geometry=geom)


def facility(uid, cls, x, y, group="g", name="f"):
    return dict(facility_uid=uid, facility_name=name, facility_code=None, latitude=y, longitude=x, class_l1_domain="d",
                class_l2_filter_group=group, class_l3_facility_class=cls, class_l4_facility_subtype=None, urban_rural=None,
                pincode=None, geometry=Point(x, y))


def frame(rows):
    return gpd.GeoDataFrame(rows, geometry="geometry", crs=4326)


def nearest(vill, fac, rollup, classes=("s", "p")):
    m = module("computing.misc.facilities.pipeline")
    tax = pd.DataFrame([dict(class_l1_domain="d", class_l2_filter_group="g", class_l3_facility_class=c, class_l3_label=c) for c in classes])
    cl = {"l2_groups": [{"key": "g", "rollup": rollup}], "l3_classes": [{"key": c, "class_l2_filter_group": "g"} for c in classes]}
    return m._nearest(frame(fac), m._village_points(frame(vill)), tax, cl, set(), 6371.0088)


def facilities():
    v = [village("v", box(76.99, 27.99, 77.01, 28.01), 1)]
    n, s = nearest(v, [facility("east", "s", 77.105, 28), facility("north", "s", 77, 28.1), facility("ph", "p", 77.3, 28)], "max")
    print("  east at 0.105 and north at 0.1 degrees:", list(zip(n.facility_uid, n.nearest_distance_km)))
    east = module("computing.misc.facilities.pipeline")._haversine_km(28, 77, 28, 77.105, 6371.0088)
    print("  the other one is at", round(east, 6), "km. Known, #123")
    n, s = nearest(v, [facility("sub", "s", 77.01, 28)], "max")
    print("  group of two, one not found:", s.filter(like="l2_").iloc[0].to_dict(), "Known, #885")


def no_shape():
    v = [village("v", box(76.99, 27.99, 77.01, 28.01), 1), village("w", None, 2)]
    n, s = nearest(v, [facility("sub", "s", 77.01, 28)], "min", ("s",))
    print("  ", s)


def inventory():
    m = module("computing.misc.facilities.pipeline")
    v = frame([village("v", box(0, 0, 1, 1), 1, 11), village("w", box(1, 0, 2, 1), 2, 12), village("w2", box(1, 0, 2, 1), 3, 13)])
    f = frame([facility("a", "s", 0.5, 0.5), facility("b", "s", 1, 0.5), facility("c", "s", 1.5, 0.5), facility(None, "s", 0.2, 0.2),
               facility(None, "s", 0.3, 0.3), facility("d", "s", 0.4, 0.4, name=" "), facility("d", "s", 0.6, 0.6)])
    r = m._inventory(f, v)
    print("  facilities 7, rows", len(r), list(zip(r.facility_uid, r.village_id, r.title)))


# 346 to 349: livestock and Antyodaya
def livestock():
    m = module("computing.misc.livestocks.pipeline")
    c, schema = config("livestocks", "livestocks_pipeline.yaml"), config("livestocks", "livestocks_schema.yaml")
    animals = ["cattle", "buffalo", "sheep", "goat", "pig"]
    def rec(code, male, female):
        r = {"village_code": code}
        for a in animals:
            r[a + "_male"], r[a + "_female"] = male, female
        return r
    src = pd.DataFrame([rec(1, 1, 2), rec(2, None, 2), rec(3, "1,200", 2), rec(4, -5, 2), rec(6, 1, 1), rec(6, 2, 2), rec(8, 7, 7)])
    adm = pd.DataFrame({"fid": range(1, 10), "pc11_village_id": [1, 2, 3, 4, 5, 6, 7, 8, None], "village_id": [1, 2, 3, 4, 5, 6, 7, None, 9]})
    j = m._derive_livestock_metrics(m._merge_admin_livestock(adm, src, c), schema)
    print(j[["fid", "pc11_village_id", "village_id", "village_code", "cattle_male", "cattle_female", "cattle_total", "all_livestock_total"]].to_string())
    print("  issues", [(i.field, i.count) for i in m._validate_livestock(src, c) if i.field.startswith("cattle")])
    gone = src.drop(columns="buffalo_male")
    j = m._derive_livestock_metrics(m._merge_admin_livestock(adm, gone, c), schema)
    print("  without the column buffalo_male: issues", [(i.field, i.count) for i in m._validate_livestock(gone, c)], "totals", [n for n in j if n.endswith("total")])


def antyodaya():
    m = module("computing.misc.antyodaya.pipeline")
    c = config("antyodaya", "antyodaya_pipeline.yaml")
    src = pd.DataFrame({"village_id": [1, 2, 3, 4], "village_key": ["a", "b", None, "d"], "x_cat_value": [0.0, 1.0, 1.0000001, None],
                        "x_cat_cluster": ["high", " High", "Very High", None]})
    m._normalize_category_clusters(src, ["x_cat_cluster"])
    print("  clusters", list(src.x_cat_cluster), "issues", [(i.field, i.count) for i in m._validate_antyodaya(src, c)])
    adm = pd.DataFrame({"fid": range(5), "village_id": [1, 2, 3, 4, 5], "TEHSIL": ["T"] * 5})
    j = m._merge_admin_antyodaya(adm, src, c)
    print(m._overview(j, ["TEHSIL"], {"category_value": ["x_cat_value"], "category_cluster": ["x_cat_cluster"]}).T.to_string())


# 350: works in an area
def works():
    m = module("computing.misc.nrega_local_compute")
    w = frame([dict(uid="a", geometry=box(0, 0, 1, 1)), dict(uid="b", geometry=box(1, 0, 2, 1))])
    g = gpd.GeoDataFrame({"n": ["in", "between", "outer side", "corner", "out", "no place"]},
                         geometry=[Point(.5, .5), Point(1, .5), Point(2, .5), Point(0, 0), Point(3, 3), None], crs=4326)
    print("  local:", list(m._compute_nrega_for_watersheds(w, g).n))
    u = w.union_all() if hasattr(w, "union_all") else w.unary_union
    print("  within, as nrega.py:93:", list(g[g.geometry.within(u)].n))
    g = gpd.GeoDataFrame({"Work Name": ["x"], "Work.Name": ["y"]}, geometry=[Point(.5, .5)], crs=4326)
    print("  two names that become one:", list(m._compute_nrega_for_watersheds(w, g).columns))


# 131 and 255: heights and classes of the pixels of a watershed
def pixels():
    import rasterio
    from rasterio.transform import from_origin
    d = module("computing.misc.digital_elevation_model_local")
    h = module("computing.local_compute_helper")
    with tempfile.TemporaryDirectory() as t:
        w = frame([dict(uid=1, geometry=box(77, 13, 77.004, 13.001)), dict(uid=2, geometry=box(77.0001, 13.0001, 77.0002, 13.0002)),
                   dict(uid=3, geometry=box(77.002, 13, 77.004, 13.001))])
        def put(name, values, kind, nodata):
            with rasterio.open(f"{t}/{name}.tif", "w", driver="GTiff", height=1, width=4, count=1, dtype=kind, crs="EPSG:4326",
                               transform=from_origin(77, 13.001, 0.001, 0.001), nodata=nodata) as f:
                f.write(np.array([[values]], dtype=kind))
            return f"{t}/{name}.tif"
        r = d._compute_watershed_dem_stats(w, put("dem", [700.25, 700.75, -9999, 710.5], "float32", -9999))
        print(r.drop(columns="geometry").to_string())
        k = [{"value": v, "label": f"class {v}"} for v in range(4)]
        for nd in (None, 255, 0):
            r = h.compute_categorical_raster_areas_for_watersheds(w, put(f"c{nd}", [0, 1, 1, 3], "uint8", nd), k)
            print("  nodata", nd); print(r.drop(columns="geometry").round(3).to_string())


if __name__ == "__main__":
    print("geopandas", gpd.__version__, "pandas", pd.__version__)
    for t, f in (("131, 255 pixels", pixels), ("130 tehsils and watersheds", tehsils), ("129 area of a watershed", large), ("256 first watershed", first),
                 ("344 nearest", facilities), ("344 a village without a shape", no_shape), ("345 inventory", inventory),
                 ("346, 347, 348 livestock", livestock), ("347, 349 Antyodaya", antyodaya), ("350 works", works)):
        show(t, f)
