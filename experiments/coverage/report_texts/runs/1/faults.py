"""Runs behind faults_1.md: CoRE Stack's own functions on made-up sheets, with stand-ins for Django.
usage: .tools/venv/bin/python faults.py SCRATCH"""
import contextlib, io, logging, os, sys, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
R = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../../../..'))
sys.path.insert(0, R + '/native/build/pipelines/B-scout')
import harness, importlib
import pandas as pd
from unittest.mock import MagicMock
OUT = sys.argv[1].rstrip('/') + '/'
os.makedirs(OUT + 'S/D', exist_ok=True)
U, I, G = harness.load(OUT)
harness.stub('environ')
T = importlib.import_module('dpr.gen_tehsil_report')
T.DATA_DIR_TEMP = OUT
logging.disable(logging.CRITICAL)
nan = float('nan')
count = 0
YEARS = range(2017, 2025)


def book(**sheets):
    """A workbook of the tehsil b<number> with these sheets."""
    global count
    count += 1
    with pd.ExcelWriter(OUT + f'S/D/d_b{count}.xlsx', engine='openpyxl') as w:
        for k, v in sheets.items():
            pd.DataFrame(v).to_excel(w, sheet_name=k, index=False)
    return 'S', 'D', f'b{count}'


def quiet(f, *a):
    with contextlib.redirect_stdout(io.StringIO()):
        return f(*a)


def ids(n):
    return [f'1_{i + 1}' for i in range(n)]


def terrain(rows, area=None):
    """rows: plain, ridge, slope, valley, hill, in percent"""
    return [dict(UID=u, area_in_ha=(area or [1000] * len(rows))[i], plain_area_percent=r[0], ridge_area_percent=r[1], slopy_area_percent=r[2],
                 valley_area_percent=r[3], hill_slope_area_percent=r[4], terrain_description='Broad Plains and Slopes') for i, (u, r) in enumerate(zip(ids(len(rows)), rows))]


def cover(uids, trees, crops=(0, 0, 0, 0), shrubs=0, barren=0, area=1000):
    return [dict(UID=u, area_in_ha=area, forests_area_percent=trees, shrub_scrubs_area_percent=shrubs, barren_area_percent=barren, single_kharif_area_percent=crops[0],
                 single_non_kharif_area_percent=crops[1], double_cropping_area_percent=crops[2], triple_cropping_area_percent=crops[3]) for u in uids]


print('== 1. trees on slopes, share of the tehsil')
flat, steep = (90, 5, 0, 5, 0), (50, 5, 40, 5, 0)
for n in (1, 10):
    rows = [steep] + [flat] * (n - 1)
    b = book(terrain=terrain(rows), terrain_lulc_slope=cover(ids(1), 40))
    r = quiet(G.get_terrain_data, *b, '1_1')
    print(f'{n:3} watersheds, one with slopes, 40% trees there: watershed {r[5][2]:.2f}, tehsil {r[6][2]:.2f}')

print('== 2. one watershed without terrain figures')
rows = [(90, 5, 0, 5, 0), (10, 10, 60, 10, 10), (80, 5, 5, 5, 5), (nan,) * 5]
for t, rr in (('three watersheds', rows[:3]), ('and one that is blank', rows), ('and one with 0 in all', rows[:3] + [(0,) * 5])):
    b = book(terrain=terrain(rr))
    out = []
    for u in ids(len(rr)):
        r = quiet(G.get_terrain_data, *b, u)
        out.append('differs' if 'differs' in r[3] else 'similar' if 'similar' in r[3] else '-')
    print(f'{t:24}', out, 'tehsil', [round(float(x), 1) for x in r[2]])

print('== 3. extraction of an alluvial watershed by its class')
hydro = lambda n, g=lambda y: y - 2016: [dict({'UID': u}, **{f'G_in_mm_{y}-{y+1}': g(y) for y in YEARS}) for u in ids(n)]
for c in ('Safe', 'Semi-Critical', 'Semi Critical', 'Critical', 'Over Exploited', 'Not Assessed', 'Not Accessed', 'Salinity', None):
    b = book(aquifer_vector=[dict(UID='1_1', aquifer_class='Alluvium')], soge_vector=[dict(UID='1_1', class_name=c)], hydrological_annual=hydro(1))
    print(f'{str(c):15}', quiet(G.get_soge_data, *b, '1_1')[:66])

print('== 4. patterns of the tehsil: a blank class of ground water')
crop = lambda n: [dict({'UID': u, 'area_in_ha': 1000, 'sum_area_in_ha': 500}, **{f'cropping_intensity_unit_less_{y}-{y+1}': 1.2 for y in YEARS}) for u in ids(n)]
b = book(croppingIntensity_annual=crop(4), hydrological_annual=hydro(4, lambda y: 2016 - y), soge_vector=[dict(UID=u, class_name=c) for u, c in zip(ids(3), ('Safe', 'Critical', None))])
p = quiet(T.get_pattern_intensity, *b); s = quiet(T.get_agri_water_stress_data, *b)
print('Safe, Critical, blank, no line: patterns met', list(p['intensity'].values()), ' stressed', [bool(x) for x in s['mws_pattern'].values()])

print('== 5. a year without drought figures')
def drought(ms, n=1):
    return [dict({'UID': u}, **{f'Mild_in_weeks_{y}': 0 for y in YEARS}, **{f'Moderate_in_weeks_{y}': m for y, m in zip(YEARS, ms)}, **{f'Severe_in_weeks_{y}': 0 if m == m else nan for y, m in zip(YEARS, ms)},
                 **{f'monsoon_onset_{y}': f'{y}-06-10' for y in YEARS}, **{f'drysp_unit_4_weeks_{y}': 0 for y in YEARS}) for u in ids(n)]
def water(rain):
    return [dict({'UID': '1_1'}, **{f'Precipitation_in_mm_{y}-{y+1}': v for y, v in zip(YEARS, rain)}, **{f'RunOff_in_mm_{y}-{y+1}': 100 for y in YEARS}, **{f'ET_in_mm_{y}-{y+1}': 1 for y in YEARS},
                 **{f'DeltaG_in_mm_{y}-{y+1}': 1 for y in YEARS}, **{f'G_in_mm_{y}-{y+1}': y for y in YEARS})]
season = [dict({'UID': '1_1'}, **{f'delta g_{s}_in_mm_{y}-{y+1}': 1 for s in ('kharif', 'rabi', 'zaid') for y in YEARS})]
for t, ms in (('8 weeks in 2017', [8] + [0] * 7), ('2017 blank', [nan] + [0] * 7)):
    b = book(hydrological_annual=water([300] + [800] * 7), croppingDrought_kharif=drought(ms), hydrological_seasonal=season)
    r = quiet(G.get_water_balance_data, *b, '1_1')
    print(f'{t:17}', '|', r[2][:150], '|', r[3][:90])

print("   the sheet that the project writes for a watershed whose labels are blank in 2017:")
b = io.BytesIO()
with pd.ExcelWriter(b, engine="openpyxl") as w:
    U.create_excel_crop_drou({"features": [{"properties": {"uid": "1_1", "drought_labels_2017": None}}]}, None, w, 2017, 2017)
b.seek(0)
print("  ", {k: v for k, v in pd.read_excel(b).iloc[0].items() if "Moderate" in k or "Severe" in k})

print('== 6. water bodies with a declining trend')
def bodies(rows):
    fs = [dict(properties=dict({'area_ored': 6}, **{f'area_{y-2000}-{y-1999}': v for y, v in zip(YEARS, r)})) for r in rows]
    G.requests.get = lambda *a, **k: MagicMock(status_code=200, json=lambda: dict(features=fs))
    return quiet(G.get_waterbody_stats, 'S', 'D', 'b', '1_1')
print('6 ha in each of 8 years', bodies([[6] * 8]), ' the last 4 blank', bodies([[6] * 4 + [None] * 4]), ' the last 3 blank', bodies([[6] * 5 + [None] * 3]), ' the last blank', bodies([[6] * 7 + [None]]))

print('== 7. cropping intensity that falls once and then rises')
for t, v in (('rises after a fall', [1.5, 1.0, 1.1, 1.2, 1.3, 1.4, 1.6, 1.7]),):
    c = [dict({'UID': '1_1', 'area_in_ha': 1000, 'sum_area_in_ha': 500}, **{f'cropping_intensity_unit_less_{y}-{y+1}': x for y, x in zip(YEARS, v)})]
    b = book(croppingIntensity_annual=c, croppingDrought_kharif=drought([0] * 8))
    print(t, v, '|', quiet(G.get_cropping_intensity, *b, '1_1')[0])

print('== 8. rain of 700 to 1700 mm')
print({r: G.get_rainfall_type(r) for r in (739.99, 740, 959.99, 960, 1199.99, 1200, 1619.99, 1620, nan)})

print('== 9. land use on plains of a watershed without a line')
b = book(terrain=terrain([flat, flat]), terrain_lulc_plain=cover(ids(1), 40, (30, 0, 0, 0)))
r = quiet(G.get_terrain_data, *b, '1_2'); print('bars of the watershed', r[7], 'tehsil', r[8])
