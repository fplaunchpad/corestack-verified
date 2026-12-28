# The rules against CoRE Stack's own functions, on made-up watersheds without missing values, with the arguments that
# stand for the code. Inputs have two decimals, as the workbook stores them.
# Usage: python compare.py FOLDER [watersheds]
import sys, os, io, contextlib, warnings, logging, json, random
sys.dont_write_bytecode = True
warnings.filterwarnings("ignore")
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.abspath(HERE + "/../../../..") + "/native/build/pipelines/B-scout"]
import harness
import pandas as pd
import rule as r

OUT, N = sys.argv[1] + "/", int(sys.argv[2]) if len(sys.argv) > 2 else 400
os.makedirs(OUT + "S/D", exist_ok=True)
U, I, G = harness.load(OUT)
I.fetch_drought_layer_years = lambda: []
logging.disable(logging.CRITICAL)
rnd = random.Random(7)
cm = 10**6  # one hundredth of a hectare in cm2
ws = range(1, N + 1)
uid = lambda w: f"1_{w}"
c = lambda top: rnd.choice([0, rnd.randint(0, top), rnd.randint(0, top)])

farm = {w: (c(4000), c(4000)) for w in ws}
crops = {w: (c(4000), c(4000), c(4000)) for w in ws}
heights = {w: sorted(rnd.randint(-500, 90000) for _ in range(3)) for w in ws}
cover = {w: (rnd.randint(1, 200000), [c(50000) for _ in range(5)], c(50000)) for w in ws}
soil = {w: (sorted(rnd.randint(20000, 34000) for _ in range(11)), c(90000)) for w in ws}
ups = {w: rnd.sample([x for x in ws if x != w], rnd.randint(0, 5)) for w in ws}
trees = {w: ([rnd.randint(1, 50000) for _ in range(3)], c(50000), c(50000)) for w in ws}
labels = {w: [rnd.randint(0, 3) for _ in range(rnd.randint(1, 25))] for w in ws}
streams = {w: [rnd.randint(0, 9000) for _ in range(11)] for w in ws}

b = OUT + "S/D/D_compare.xlsx"
Y = range(2017, 2022)
with pd.ExcelWriter(b, engine="openpyxl") as x:
    put = lambda rows, n: pd.DataFrame(rows).to_excel(x, sheet_name=n, index=False)
    put([{"UID": uid(w), **{f"Precipitation_in_mm_{y}": 700 for y in Y}, **{f"RunOff_in_mm_{y}": 5 for y in Y}, **{f"G_in_mm_{y}": y for y in Y}} for w in ws], "hydrological_annual")
    put([{"UID": uid(w), "farm_to_barren_area_in_ha": farm[w][0] / 100, "farm_to_scrub_land_area_in_ha": farm[w][1] / 100} for w in ws], "change_detection_degradation")
    put([{"UID": uid(w), "double_to_single_area_in_ha": crops[w][0] / 100, "triple_to_double_area_in_ha": crops[w][1] / 100, "triple_to_single_area_in_ha": crops[w][2] / 100} for w in ws], "change_detection_cropintensity")
    put([{"UID": uid(w), "min_elevation_in_m": heights[w][0] / 100, "mean_elevation_in_m": heights[w][1] / 100, "max_elevation_in_m": heights[w][2] / 100} for w in ws], "dem")
    put([{"UID": uid(w), "area_in_ha": cover[w][0] / 100, **{f"shrub_scrub_area_in_ha_{y}": v / 100 for y, v in zip(Y, cover[w][1])}, **{f"tree_forest_area_in_ha_{y}": v / 100 for y, v in zip(Y, trees[w][0])}} for w in ws], "lulc_vector")
    put([{"UID": uid(w), "area_in_ha": cover[w][0] / 100, "sum_area_in_ha": cover[w][2] / 100, "cropping_intensity_unit_less_2017": 1} for w in ws], "croppingIntensity_annual")
    put([{"UID": uid(w), "area_under_cropping_in_ha": soil[w][1] / 100, **{f"N_p{p:02d}_in_kg_per_ha": v / 100 for p, v in zip(r.P, soil[w][0])}} for w in ws], "soil_health")
    put([{"UID": uid(w), "upstream_mws": str([uid(u) for u in ups[w]])} for w in ws], "mws_connectivity")
    U.create_excel_for_overall_tree_change({"features": [{"properties": dict({"uid": uid(w), "area_in_ha": 1, "Degradation": trees[w][1] / 100, "Improvement": trees[w][2] / 100}, **{k: 0 for k in ("Afforestation", "Deforestation", "Missing Data", "No_Change", "Partially_Degraded")})} for w in ws]}, None, x)
    U.create_excel_crop_drou({"features": [{"properties": {"uid": uid(w), "drought_labels_2020": str(labels[w])}} for w in ws]}, None, x, 2020, 2020)
    U.create_excel_for_drainage_density({"features": [{"properties": {"uid": uid(w), "area_in_ha": 1, "drainage_density_weighted": 1, "drainage_density_std": 1, "stream_length_km": str([v / 100 for v in streams[w]])}} for w in ws]}, x)
with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
    I.generate_mws_data_for_kyl_filters("S", "D", "compare", "json", regenerate=True)
K = {q["mws_id"]: q for q in json.load(open(OUT + "S/D/D_compare_KYL_filter_data.json"))}
sheet = lambda n: {q["UID"]: q for q in pd.read_excel(b, sheet_name=n).to_dict("records")}
T, D, Q = sheet("overall_tree_change"), sheet("croppingDrought_kharif"), sheet("drainage_density")

L = lambda f: [(w, f(w)) for w in ws]
Hs = r.heights(L(lambda w: dict(zip(("lo", "m", "hi"), [v * 10 for v in heights[w]]))), None, N, "equal", "strict")
worst = {}
def eq(name, code, mine, scale):
    d = abs(code * scale - mine[0]) if mine[1] == 0 else 0 if code in (-9999, float("inf")) or code != code else 9e99
    n, m, top = worst.get(name, (0, 0, 0))
    # half of the last decimal that the code writes: four for an area, else two
    half = 0.0000501 if name.endswith("area") else 0.00501
    worst[name] = (n + 1, m + (d / scale > half), max(top, d / scale))
fl = L(lambda w: {"fb": farm[w][0] * cm, "fs": farm[w][1] * cm})
cl = L(lambda w: dict(zip(("ds", "td", "ts"), [v * cm for v in crops[w]])))
ll = L(lambda w: {"A": cover[w][0] * cm, "C": cover[w][2] * cm, **dict(zip(Y, [v * cm for v in cover[w][1]]))})
sl = L(lambda w: {"C": soil[w][1] * cm, **dict(enumerate(v * 10 for v in soil[w][0]))})
tl = L(lambda w: dict(zip((2017, 2018, 2019), [v * cm for v in trees[w][0]])))
gl = L(lambda w: {"d": trees[w][1] * cm, "g": trees[w][2] * cm})
for w in ws:
    k = K[uid(w)]
    at = lambda l: [l[w - 1]]
    eq("273 area", k["degradation_land_area"], r.worse(at(fl), at(cl), w), 10**8)
    eq("278 relief", k["relief"], Hs[0][w - 1], 1000)
    eq("278 relative", k["relative_mean_elevation"], Hs[4][w - 1], 1000)
    eq("279 shrub", k["lulc_shrub_percent"], r.mean_share(at(ll), w, list(Y), "strict")[0], 100)
    eq("279 crops", k["lulc_crop_percent"], r.cropped_share(at(ll), at(ll), w), 100)
    eq("280 upstream", k["upstream_mws_count"], r.upstream([(w, {"up": ups[w]})], w), 1)
    lo = r.low(at(sl), w, 280000, "with")
    eq("281 percent", k["low_nitrogen_percent"], lo[0], 100)
    eq("281 area", k["low_nitrogen_area"], lo[3], 10**8)
    tm = r.tree_mean(at(tl), at(gl), w, "strict")
    eq("284 mean", T[uid(w)]["area_under_tree_cover_in_ha"], tm[0], 10**8)
    eq("284 loss", T[uid(w)]["degradation_in_percent"], tm[3], 100)
    eq("284 gain", T[uid(w)]["improvement_in_percent"], tm[4], 100)
    for n, v in zip(("No_Drought", "Mild", "Moderate", "Severe"), r.weeks([(w, {"labels": labels[w]})], w)):
        eq("291 " + n, D[uid(w)][f"{n}_in_weeks_2020"], v, 1)
    eq("286", Q[uid(w)]["stream_order_length_in_km"], r.streams([(w, {"len": [v * 10000 for v in streams[w]]})], w), 10**6)
print(f"{'figure':18}{'compared':>9}{'beyond rounding':>17}   largest difference, in the unit of the code")
for n, (a, m, t) in worst.items():
    print(f"{n:18}{a:9}{m:17}   {t:.6f}")
