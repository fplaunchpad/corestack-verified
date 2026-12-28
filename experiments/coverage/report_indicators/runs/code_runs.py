# Runs CoRE Stack's own functions on made-up sheets and layers, with stand-ins for Django.
# Usage: python code_runs.py FOLDER, where FOLDER is an empty folder for the workbooks.
import sys, os, io, contextlib, warnings, logging, json, math
sys.dont_write_bytecode = True
warnings.filterwarnings("ignore")
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
sys.path.insert(0, R + "/native/build/pipelines/B-scout")
import harness
import pandas as pd
import openpyxl

OUT = sys.argv[1] + "/"
os.makedirs(OUT + "S/D", exist_ok=True)
U, I, G = harness.load(OUT)
I.fetch_drought_layer_years = lambda: []
logging.disable(logging.CRITICAL)
nan = float("nan")
count = 0


def sheet(rows):
    return pd.DataFrame(rows)


# The indicators of the watersheds 1_1, 1_2, ... from the sheets that are given.
def run(sheets, n=1):
    global count
    count += 1
    name = f"r{count}"
    hydro = sheet([dict({"UID": f"1_{i+1}"}, **{f"Precipitation_in_mm_{y}-{y+1}": 700 + 10 * y % 7 for y in range(2017, 2024)},
                        **{f"RunOff_in_mm_{y}-{y+1}": 50 for y in range(2017, 2024)},
                        **{f"G_in_mm_{y}-{y+1}": y - 2020 for y in range(2017, 2024)}) for i in range(n)])
    with pd.ExcelWriter(OUT + f"S/D/D_{name}.xlsx", engine="openpyxl") as w:
        hydro.to_excel(w, sheet_name="hydrological_annual", index=False)
        for k, v in sheets.items():
            (v if isinstance(v, pd.DataFrame) else sheet(v)).to_excel(w, sheet_name=k, index=False)
    log = io.StringIO()
    with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
        r = I.generate_mws_data_for_kyl_filters("S", "D", name, "json", regenerate=True)
    p = OUT + f"S/D/D_{name}_KYL_filter_data.json"
    if not os.path.exists(p):
        return [r.data], None
    text = open(p).read()
    return json.loads(text), text


# The rows of a sheet that a writer of the workbook makes.
def written(f, *a, name=None):
    b = io.BytesIO()
    with pd.ExcelWriter(b, engine="openpyxl") as w:
        pd.DataFrame({"x": [1]}).to_excel(w, sheet_name="none", index=False)
        for g, n in a[-1]:
            pd.DataFrame(g).to_excel(w, sheet_name=n, index=False)
        f(*a[:-1], w) if name != "args" else None
    b.seek(0)
    d = pd.read_excel(b, sheet_name=None)
    return {k: v for k, v in d.items() if k not in ["none"] + [n for _, n in a[-1]]}


def show(t, x):
    print(f"{t}: {x}")


def try_run(t, f):
    try:
        show(t, f())
    except Exception as e:
        show(t, f"raises {type(e).__name__}: {str(e)[:90]}")


D = "change_detection_degradation"
C = "change_detection_cropintensity"
deg = lambda b, s: [{"UID": "1_1", "farm_to_barren_area_in_ha": b, "farm_to_scrub_land_area_in_ha": s}]
cro = lambda a, b, c: [{"UID": "1_1", "double_to_single_area_in_ha": a, "triple_to_double_area_in_ha": b, "triple_to_single_area_in_ha": c, "total_change_crop_intensity_area_in_ha": 1}]
show("273 all known", run({D: deg(1, 2), C: cro(3, 4, 5)})[0][0]["degradation_land_area"])
show("273 one of five blank", run({D: deg(1, nan), C: cro(3, 4, 5)})[0][0]["degradation_land_area"])
show("273 all blank", run({D: deg(nan, nan), C: cro(nan, nan, nan)})[0][0]["degradation_land_area"])
show("273 no sheet of crops", run({D: deg(1, 2)})[0][0]["degradation_land_area"])

F = "facilities_proximity"
V = "mws_intersect_villages"
def bank(rows, vs="[101, 102]"):
    r = run({V: [{"MWS UID": "1_1", "Village IDs": vs}], F: rows, "livestock": [{"village_id": 101, "large_animals_total": 10, "small_animals_total": nan}, {"village_id": 102, "large_animals_total": 1, "small_animals_total": 2}],
             "antyodaya": [{"village_id": 101, "shg_pen_feat_value": 0.5}]})[0][0]
    return {k: r.get(k) for k in ("mws_intersect_villages", "distance_to_bank", "dist_to_coops", "max_livestock_score", "shg_penetration")}
fac = lambda i, a, b, c, d: {"village_id": i, "bank_mitra_distance_in_km": a, "bank_branch_distance_in_km": b, "bank_atm_distance_in_km": c, "cooperative_cat_distance_in_km": d}
show("275 villages 101, 102", bank([fac(101, 1, 2, 3, 4), fac(102, 7, 8, 9, 10)]))
show("275 branch and ATM blank in 101", bank([fac(101, 1, nan, nan, nan), fac(102, 7, 8, 9, 10)]))
r = run({V: [{"MWS UID": "1_1", "Village IDs": "[101, 102]"}], "antyodaya": [{"village_id": 101, "shg_pen_feat_value": 0.5}, {"village_id": nan, "shg_pen_feat_value": 0.7}]})[0][0]
show("275 self help groups, sheet with one row without village id", r["shg_penetration"])

dem = lambda *a: [{"UID": u, "min_elevation_in_m": x, "max_elevation_in_m": y, "mean_elevation_in_m": z} for u, x, y, z in a]
K = ("relief", "mean_elevation", "relative_mean_elevation")
el = lambda rows, n: [[x[k] for k in K] for x in run({"dem": dem(*rows)}, n)[0]]
show("278 three watersheds, the third absent", el([("1_1", 700, 800, 750), ("1_2", 600, 640, 610)], 3))
show("278 mean of the tehsil 0", el([("1_1", -5, 5, 3), ("1_2", -5, 5, -3)], 2))
show("278 one mean blank", el([("1_1", 700, 800, 750), ("1_2", 600, 640, nan)], 2))

L = lambda s, t, area=100: [dict({"UID": "1_1", "area_in_ha": area}, **{f"shrub_scrub_area_in_ha_{2017+i}": v for i, v in enumerate(s)}, **{f"tree_forest_area_in_ha_{2017+i}": v for i, v in enumerate(t)})]
lc = lambda *a: [run({"lulc_vector": L(*a)})[0][0][k] for k in ("lulc_shrub_percent", "lulc_forest_percent")]
show("279 three years", lc([10, 20, 30], [1, 1, 2]))
show("279 one year blank", lc([10, nan, 30], [1, 1, 2]))
show("279 area 0", lc([10, 20, 30], [1, 1, 2], 0))
show("279 rounded twice, 1 in 3000 ha, 1.004 and 1.006", lc([1.004, 1.006], [0.01, 0.0], 3))
cp = lambda s, a: [run({"croppingIntensity_annual": [{"UID": "1_1", "area_in_ha": a, "sum_area_in_ha": s, "cropping_intensity_unit_less_2017-2018": 1}]})[0][0][k] for k in ("lulc_crop_percent", "cropping_area")]
show("279 crops 30 of 90, 30 of 0, blank of 90", [cp(30, 90), cp(30, 0), cp(nan, 90)])

up = lambda v: run({"mws_connectivity": [{"UID": "1_1", "upstream_mws": v}]}, 2)[0]
for v in ("['1_2', '1_3']", "[]", "unknown", "1_2", nan):
    show(f"280 upstream {v!r}", [x["upstream_mws_count"] for x in up(v)])
con = lambda u: written(U.create_excel_for_mws_connectivity, {"features": [{"properties": {"uid": "1_1", "direction": 1, "downstream": "1_9", "upstream": u}}]}, [])
show("280 what the workbook has for an empty upstream", con("")["mws_connectivity"].to_dict("records"))
show("280 fire -9999", run({"forest_fire": [{"UID": "1_1", "fire_count_per_year": -9999}]}, 2)[0][0]["fire_count_per_year"])

P = [5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95]
def low(vals, area=100):
    r = run({"soil_health": [dict({"UID": "1_1", "area_under_cropping_in_ha": area}, **{f"N_p{p:02d}_in_kg_per_ha": v for p, v in zip(P, vals)})]})[0][0]
    return [r["low_nitrogen_percent"], r["low_nitrogen_area"]]
b = [200 + 10 * i for i in range(11)]
show("281 200 to 300", low(b))
show("281 all above", low([v + 81 for v in b]))
show("281 p05 is 280", low([v + 80 for v in b]))
show("281 p95 is 280", low([v - 20 for v in b]))
show("281 p95 is 280.01, p90 is 279", low([v - 20 for v in b[:9]] + [279, 280.01]))
show("281 one blank", low([nan] + b[1:]))
show("281 area blank", low(b, nan))
show("281 all 280", low([280] * 11))

lab = "croppingDrought_kharif"
dr = lambda v: written(U.create_excel_crop_drou, {"features": [{"properties": {"uid": "1_1", "drought_labels_2020": v}}]}, None, [])
def drought(v):
    b = io.BytesIO()
    with pd.ExcelWriter(b, engine="openpyxl") as w:
        U.create_excel_crop_drou({"features": [{"properties": {"uid": "1_1", "drought_labels_2020": v}}]}, None, w, 2020, 2020)
    b.seek(0)
    d = pd.read_excel(b, sheet_name=lab)
    return [int(d[f"{k}_in_weeks_2020"][0]) for k in ("No_Drought", "Mild", "Moderate", "Severe")]
for v in ("[0,1,2,3,3]", "[]", None, "[0, -1, 2]", "[0.0, 1.0]", "[-9999, 0]"):
    try_run(f"291 {v!r}", lambda: drought(v))

def drain(vals):
    fs = [{"properties": {"uid": f"1_{i}", "area_in_ha": 1, "drainage_density_weighted": 1, "drainage_density_std": 1, **({} if v == "absent" else {"stream_length_km": v})}} for i, v in enumerate(vals)]
    return written(U.create_excel_for_drainage_density, {"features": fs}, [])["drainage_density"]["stream_order_length_in_km"].tolist()
for v in (["[1.5, 0.25]", "[]"], ["[1.5]", "absent"], ["[1.5]", None], ["[1.5, None]"], [[1.5, 2]]):
    try_run(f"286 {v}", lambda: drain(v))

def crop(p, end=2020):
    b = io.BytesIO()
    with pd.ExcelWriter(b, engine="openpyxl") as w:
        U.create_excel_crop_inten({"features": [{"properties": dict(uid="1_1", area_in_ha=100, **p)}]}, None, w, 2020, end)
    b.seek(0)
    return pd.read_excel(b)["sum_area_in_ha"].tolist()
E_ = "total_cropable_area_ever_hydroyear_2017_2020"
for p in ({E_: 50, "sum": 10000}, {E_: 0, "sum": 10000}, {"sum": 750000}, {}, {E_: None, "sum": None}, {"total_cropable_area_ever_hydroyear_2017_2019": 40}):
    try_run(f"290 {p}", lambda: crop(p))

def tree(lulc, props=None):
    p = {"uid": "1_1", "area_in_ha": 1000, "Afforestation": 1, "Deforestation": 1, "Degradation": 5, "Improvement": 0, "Missing Data": 0, "No_Change": 1, "Partially_Degraded": 1}
    b = io.BytesIO()
    with pd.ExcelWriter(b, engine="openpyxl") as w:
        pd.DataFrame([{"UID": "1_1"}]).to_excel(w, sheet_name="none", index=False)
        if lulc is not None:
            pd.DataFrame(lulc).to_excel(w, sheet_name="lulc_vector", index=False)
        U.create_excel_for_overall_tree_change({"features": [{"properties": p}]}, None, w)
    b.seek(0)
    return pd.read_excel(b, sheet_name="overall_tree_change")
cols = ["area_under_tree_cover_in_ha", "degradation_in_percent", "improvement_in_percent"]
T = lambda *v: [dict({"UID": "1_1"}, **{f"tree_forest_area_in_ha_{2017+i}": x for i, x in enumerate(v)})]
for v in (T(30, 60, 90), T(30, nan, 90), T(30, 60), T(0, 0, 0), None):
    try_run(f"284 {v and list(v[0].values())[1:]}", lambda: tree(v)[cols].values.tolist())
r, text = run({"overall_tree_change": tree(T(0, 0, 0))})
i = text.find("reduction_canopy")
show("284 no trees, the text of the filter file", text[i - 1:i + 100].replace("\n", " "))

aq = lambda v: written(U.create_excel_for_aquifer, {"features": [{"properties": {"uid": "1_1", "area_in_ha": 1, **v}}]}, [])["aquifer_vector"]["aquifer_class"].tolist()
show("276 aquifer absent, None, Hard-Rock, Hard Rock", [aq({}), aq({"aquifer_class": None}), aq({"aquifer_class": "Hard-Rock"}), aq({"aquifer_class": "Hard Rock"})])
nd = run({"aquifer_vector": [{"UID": "1_1", "aquifer_class": aq({"aquifer_class": "No Data"})[0]}]})[0][0]
show("276 aquifer No Data: the workbook, the filter", [aq({"aquifer_class": "No Data"}), nd["aquifer_class"]])
soil = lambda d, t: [run({"soil_type": [{"UID": "1_1", "soil_drainage_classes": d, "subsoil_texture": t, "topsoil_ph": 7}]})[0][0][k] for k in ("soil_drainage", "soil_texture")]
show("276 soil", [soil("Imperfectly drained", "Loam"), soil("Poorly drained", "Sand"), soil(nan, "clay")])

flags = ("lcw_conflict", "mining", "green_credit", "factory_csr", "canal_available", "river_available")
names = ("lcw_conflict", "mining", "green_credit", "factory_csr", "canal", "river")
fl = lambda rows: [run({n: rows for n in names})[0][0][k] for k in flags]
show("277 a row with values, a blank row, no row, no sheet", [fl([{"UID": "1_1", "a": 1}]), fl([{"UID": "1_1", "a": nan}]), fl([{"UID": "1_2", "a": 1}]), [run({})[0][0][k] for k in flags]])
