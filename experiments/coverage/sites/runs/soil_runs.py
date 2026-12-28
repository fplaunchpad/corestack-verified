"""CoRE Stack's own functions for soil, nutrients and profile classes, on made-up data and on Chintamani."""
import sys, os, json, warnings, tempfile, ast
sys.path.insert(0, os.path.dirname(__file__)); warnings.filterwarnings("ignore")
import numpy as np, geopandas as gpd, rasterio
from fractions import Fraction as F
from shapely.geometry import box, shape
from load import module, ROOT, CODE
st = module("computing/soil_type/soil_type_local.py")
spec = {s["column"]: s for s in st.SOIL_PROPERTY_SPECS}
A = st._aggregate_values
print("1. one zone")
print(" mean 2,0,3        ", A([2, 0, 3], spec["topsoil_ph"]), "  only zeros", A([0, 0], spec["topsoil_ph"]))
print(" halves 1.00005 mean", A([1.0000, 1.0001], spec["topsoil_ph"]), A([1.0001, 1.0002], spec["topsoil_ph"]))
print(" tie 3,3,1,1       ", A([3, 3, 1, 1], spec["topsoil_texture"]))
print(" code 9 wins       ", A([9, 9, 9, 2], spec["topsoil_texture"]), "  code 1.5, 2.5", A([1.5], spec["topsoil_texture"]), A([2.5], spec["topsoil_texture"]))
print(" water 7           ", A([7], spec["available_water_capacity"]))
print(" drainage 0,0,4    ", A([0, 0, 4], spec["soil_drainage_classes"]))
print("2. Chintamani: watersheds whose class or mean differs if the most frequent code is replaced by the mean code")
ws = gpd.read_file(ROOT / "native/build/india/watersheds.json").set_crs(4326, allow_override=True)[["uid", "area_in_ha", "geometry"]]
a = ws.to_crs(6933).area / 1e4
print(" area_in_ha over the area on the ellipsoid:", (ws.area_in_ha / a).min(), (ws.area_in_ha / a).max())
E_ = ROOT / "native/build/pipelines/E"
for n, c in (("topsoilPH", "topsoil_ph"), ("topsoilOC", "topsoil_organic_carbon"), ("topsoilTexture", "topsoil_texture"), ("drainage", "soil_drainage_classes"), ("AWC", "available_water_capacity")):
    with rasterio.open(E_ / f"{n}.tif") as src:
        k, v = [], []
        for g in ws.geometry:
            m, _ = rasterio.mask.mask(src, [g], crop=True, filled=False)
            x = m[0].compressed(); k.append(len(x)); v.append(A(x, spec[c]))
    print(" ", n, "pixels", min(k), "to", max(k), " values", sorted(set(map(str, v)))[:4], len(set(v)))
print("3. nutrients")
sh = module("computing/soil_health/soil_health_helper.py")
def nut(vals, pcts=(5, 10, 50, 90, 95), nodata=-9999.0):
    d = tempfile.mkdtemp() + "/n.tif"; v = np.array([vals], dtype="float32")
    with rasterio.open(d, "w", driver="GTiff", height=1, width=len(vals), count=1, dtype="float32", nodata=nodata,
                       crs="EPSG:4326", transform=rasterio.transform.from_origin(78, 13, .001, .001)) as f: f.write(v, 1)
    g = gpd.GeoDataFrame(geometry=[box(78, 12.999, 78 + .001 * len(vals), 13)], crs=4326)
    return sh.nutrient_stats_for_geometries(g, d, pcts, "N").drop(columns="geometry").iloc[0].to_dict()
print(" 10 20 30 40    ", nut([10, 20, 30, 40])); print(" one value 7, nd ", nut([7, -9999])); print(" none           ", nut([-9999, float("nan")])); print(" 0 0 50          ", nut([0, 0, 50]))
rng = np.random.default_rng(3); worst = 0
P = (5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95)
def exact(v, p):
    v = sorted(v); h = F(len(v) - 1) * p / 100; k = h.numerator // h.denominator
    return v[k] + (h - k) * (v[min(k + 1, len(v) - 1)] - v[k])
for _ in range(3000):
    v = [int(x) for x in rng.integers(0, 4000, rng.integers(1, 60))]
    worst = max(worst, max(abs(float(exact(v, p)) - q) for p, q in zip(P, np.percentile(np.array(v, float), P))))
print(" numpy.percentile against exact fractions, 33,000 figures, largest difference", worst)
print("4. profile classes")
pp = module("computing/plantation/utils/process_profile.py"); G = pp.generate_labels_and_classes
for v, t in (("topsoilTexture", "Coarse"), ("topsoilTexture", "coarse"), ("topsoilTexture", "Coarse,Medium"), ("topsoilTexture", ""),
             ("drainage", "Well drained"), ("AWC", "150, 0"), ("aspect", "North, Southwest"), ("LULC", "Flooded vegetation"), ("LULC", "Snow and ice"), ("LULC", "Shrub and scrub, Bare ground"), ("slope", "x")):
    print(" ", v, repr(t), G(t, v))
print("5. the three tables of yields")
def table(path, name):
    for n in ast.walk(ast.parse((CODE / path).read_text())):
        if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", "") == name:
            return ast.literal_eval(n.value if isinstance(n.value, ast.Dict) else n.value.args[0])
T = [table("computing/misc/aquifer_vector_local.py", "YIELD_VALUE_MAP"), table("computing/misc/aquifer_vector.py", "yield_dict"), table("computing/mws/well_depth.py", "diction")]
N = [{k: None if v == "NA" else v for k, v in t.items()} for t in T]
print(" texts", [len(t) for t in T], "equal", N[0] == N[1] == N[2])
