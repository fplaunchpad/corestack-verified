# Runs CoRE Stack's table of villages and gram panchayats, its village indicators and its count of mines on made-up input.
# Usage: python code_villages.py FOLDER, where FOLDER is a folder for the files.
import sys, os, io, contextlib, warnings, logging, importlib
sys.dont_write_bytecode = True
warnings.filterwarnings("ignore")
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
sys.path.insert(0, R + "/native/build/pipelines/B-scout")
import harness
import pandas as pd

OUT = sys.argv[1] + "/"
os.makedirs(OUT + "S/D", exist_ok=True)
U, I, G = harness.load(OUT)
logging.disable(logging.CRITICAL)
nan = float("nan")


def table(source, ours):
    p = OUT + "gp.csv"
    open(p, "w").write("village_id,village_name,gp_id,gp_name\n" + "\n".join(source) + "\n")
    U._resolve_village_gp_mapping_csv = lambda: p
    U._load_village_gp_source.cache_clear()
    b = io.BytesIO()
    with pd.ExcelWriter(b, engine="openpyxl") as w:
        pd.DataFrame({"x": [1]}).to_excel(w, sheet_name="none", index=False)
        U.create_excel_for_village_gp_mapping({"features": [{"properties": {"vill_ID": a, "vill_name": n}} for a, n in ours]}, w)
    b.seek(0)
    s = [k for k in pd.ExcelFile(b).sheet_names if k != "none"]
    return pd.read_excel(b, sheet_name=s[0]).values.tolist() if s else "no sheet"


def show(t, rows):
    print(t)
    for r in rows if isinstance(rows, list) else [rows]:
        print("   ", r)


src = ["101,Asha,9,Nine", "102,Bela,9,Nine", "103,Chand,10,Ten", "104,Dera,,", "105,Eka,10,Ten"]
show("293 ours 101, 103, 104, 200", table(src, [(101, "Asha"), (103, "Chand"), (104, "Dera"), (200, "Far")]))
show("293 one polygon of ours without id, and the source has a row without id in GP 77", table(src + [",Lost,77,Far off", "301,Other,77,Far off"], [(101, "Asha"), (None, "Forest")]))
show("293 ours with id 0, twice, and the source has a row with 0", table(src + ["0,Zero,77,Far off", "301,Other,77,Far off"], [(101, "Asha"), (0, "Forest"), (0, "Lake")]))
show("293 101 stands under two GPs", table(src + ["101,Asha,10,Ten"], [(101, "Asha")]))
show("293 two polygons of 200, not in the source, and two of 101", table(src, [(101, "Asha"), (101, "Asha"), (200, "Far"), (200, "Far")]))
show("293 ids as text", table(src, [("101", "Asha")]))
show("293 GP without a name", table(["101,Asha,9,"], [(101, "Asha")]))

VI = importlib.import_module("stats_generator.village_indicators")
f = lambda **k: VI.clean_results([VI.extract_facilities(pd.DataFrame([dict({"village_id": 1}, **k)]), 1)])[0]
r = f(essential_education_cat_distance_in_km=nan, higher_education_cat_distance_in_km=nan)
print("259 village, two distances that are blank:", r["essential_education_infra"], r["higher_education_infra"])
print("259 village without a row of livestock:", VI.extract_livestock(pd.DataFrame([{"village_id": 2, "large_animals_total": 1, "small_animals_total": 1}]), 1))

for n in ("geopandas", "environ", "fiona", "plotly", "matplotlib"):
    try:
        importlib.import_module(n)
    except ImportError:
        harness.stub(n)
T = importlib.import_module("dpr.gen_tehsil_report")
def mines(rows):
    p = OUT + "S/D/D_B.xlsx"
    with pd.ExcelWriter(p, engine="openpyxl") as w:
        pd.DataFrame([{"UID": f"1_{i}", "sum_area_in_ha": 10, "area_in_ha": 100} for i in (1, 2)]).to_excel(w, sheet_name="croppingIntensity_annual", index=False)
        pd.DataFrame(rows).to_excel(w, sheet_name="mining", index=False)
    real = T.read_sheet
    T.read_sheet = lambda path, name: pd.read_excel(p, sheet_name=name)
    try:
        return T.get_mining_presence_data("S", "D", "B")
    finally:
        T.read_sheet = real
print("277 mines in 1_1:", mines([{"UID": "1_1", "sector_moefcc": "Coal"}, {"UID": "1_1", "sector_moefcc": "unknown"}]))
print("277 blank rows for 1_1 and 1_2:", mines([{"UID": "1_1", "sector_moefcc": nan}, {"UID": "1_2", "sector_moefcc": nan}]))
