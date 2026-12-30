"""Runs functions of CoRE Stack at 800ff992 on made-up sheets and shapes. They are read with `git show`; nothing of the code is stored here.
Run with the Python of .tools/kept/scripts/places_env.sh and pymannkendall on the path."""
import ast, contextlib, io, json, logging, math, os, subprocess, sys, types, warnings
from collections import defaultdict
from pathlib import Path
import numpy as np, pandas as pd, geopandas as gpd
from shapely.geometry import LineString, Point, Polygon, box
import pymannkendall as mk
warnings.filterwarnings('ignore'); CODE = Path(__file__).resolve().parents[4] / '.tools/core-stack-backend'; quiet = logging.getLogger('q'); quiet.addHandler(logging.NullHandler()); quiet.propagate = False
NS = types.SimpleNamespace; nan = float('nan')
def pull(path, names, **given):
    src = subprocess.run(['git', '-C', str(CODE), 'show', '800ff992:' + path], capture_output=True, text=True, check=True).stdout
    label = lambda n: n.name if isinstance(n, ast.FunctionDef) else n.targets[0].id if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) else None
    nodes = [n for n in ast.parse(src).body if label(n) in names]; assert {label(n) for n in nodes} == set(names)
    for n in nodes:
        if isinstance(n, ast.FunctionDef): n.decorator_list = []
    space = dict(logger=quiet, math=math, json=json, os=os, pd=pd, np=np, gpd=gpd, Point=Point, defaultdict=defaultdict, mk=mk, print=lambda *a, **k: None) | given
    exec(compile(ast.Module(nodes, []), path, 'exec'), space); return space

print('== 1 a settlement whose name has a colon and a space (gen_dpr.py:296-321)')
class Cell:
    def __init__(s): s.text = ''; s.paragraphs = [NS(add_run=lambda t: NS(bold=0), runs=[])]
    def add_table(s, rows, cols): return Table(rows, cols)
class Table:
    def __init__(s, rows, cols): s.rows = [NS(cells=[Cell() for _ in range(cols)]) for _ in range(rows)]
class Doc:
    def __init__(s): s.t = []
    def add_table(s, rows, cols): s.t.append(Table(rows, cols)); return s.t[-1]
    def add_heading(s, *a, **k): pass
    def __getattr__(s, n): return lambda *a, **k: NS(add_run=lambda t: NS(bold=0), runs=[])
gdf = [dict(type='Feature', properties=dict(uid=u), geometry=box(*b).__geo_interface__) for u, b in (('1_1', (0, 0, 1, 1)), ('1_2', (1, 0, 2, 1)))]
name = NS(village_name='V', gram_panchayat='G', tehsil_soi=NS(tehsil_name='T'), district_soi=NS(district_name='D'), state_soi=NS(state_name='S'), id=1)
for names in (('Asha', 'Bela'), ('Asha', 'Bela: East'), ('Asha; North', 'Bela')):
    seen = [(n, .5, x) for n, x in zip(names, (.5, 1.5))]
    g = pull('dpr/gen_dpr.py', ['add_section_b', 'create_table_village_brief', 'get_mws_uid_for_settlement_gdf'], to_utf8=str, get_settlement_coordinates_for_plan=lambda i: seen)
    d = Doc()
    try: g['add_section_b'](d, name, 2, dict(features=gdf)); got = [r.cells[1].text for r in d.t[0].rows][-1]
    except Exception as e: got = type(e).__name__ + ': ' + str(e)
    w = pull('dpr/get_dpr_sectionwise_data.py', ['get_section_b_data'], to_utf8=str, get_settlement_coordinates_for_plan=lambda i: seen, get_mws_uid_for_settlement_gdf=g['get_mws_uid_for_settlement_gdf'])
    print(f'{str(names):28} document {got:28} page', w['get_section_b_data'](name, 2, dict(features=gdf))[0]['village_coordinates'])

vil = pull('dpr/gen_village_report.py', ['_cluster_to_color', '_cluster_label', '_safe_cluster', '_color_to_score', '_format_raw_param', '_build_raw_params', 'SECTION_RAW_PARAMS', 'get_education_institutions', 'get_ecological_climate_resiliance', 'get_all_villages_ecological_climate_resiliance'])
print('== 2 a village with two lines of works: the text takes the first line, the map the last')
s = pd.DataFrame([dict(village_id='1', agriculture_organic_farming_cat_value=.5)])
for a, b in ((400, 20), (20, 400)):
    f = pd.DataFrame([dict(vill_id='1', vill_name=n, Plantations_count_2019=v) for n, v in (('Asha', a), ('Asha East', b))])
    r = vil['get_ecological_climate_resiliance']('S', 'D', 'b', '1', df=s.copy(), df_nrega=f.copy()); m = vil['get_all_villages_ecological_climate_resiliance']('S', 'D', 'b', df=s.copy(), df_nrega=f.copy())['1']
    print(f'{a} and {b} works: text {r["data"][2]:.0f} {r["data"][3]}, composite {r["composite_score"]:.3f}; map {m["nrega_work_color"]}')

print('== 3 distances are rounded to 10 m in the sheet before the class (stats_generator/utils.py:1572-1573)')
cols = ('primary', 'upper_primary', 'secondary', 'higher_secondary'); keep = {}
class Frame(pd.DataFrame):
    @property
    def _constructor(s): return Frame
    def to_excel(s, *a, **k): keep['f'] = pd.DataFrame(s)
fake = types.ModuleType('pd'); fake.__dict__.update(pd.__dict__); fake.DataFrame = Frame
sheet = pull('stats_generator/utils.py', ['create_excel_for_facilities'], pd=fake, EXCEL_SHEET_BY_KEY=dict(facilities_proximity='f'))['create_excel_for_facilities']
def edu(f): r = vil['get_education_institutions']('S', 'D', 'b', '1', df_facilities=f); return r[2], r[3]
for e, h in ((2.004, 9.0), (1.996, 3.0), (2.006, 9.0)):
    p = dict(village_id='1', **{f'l3_school_{c}_distance_km': v for c, v in zip(cols, (1.0, 1.0, e, h))}); sheet(dict(features=[dict(properties=p)]), None)
    raw = pd.DataFrame([{'village_id': '1'} | {f'school_{c}_distance_in_km': v for c, v in zip(cols, (1.0, 1.0, e, h))} | dict(college_distance_in_km=None, universities_distance_in_km=None)])
    print(e, h, 'from the sheet', edu(keep['f'].copy()), 'from the layer', edu(raw))

print('== 4 a river as a line and as a polygon (gen_mws_report.py:85-103, 744-755)')
m = pull('dpr/gen_mws_report.py', ['calculate_river_length', 'filter_within_boundary'])
ws = gpd.GeoDataFrame(geometry=[box(0, 0, .02, .02)], crs=4326); riv = gpd.GeoDataFrame(dict(name=['Asha Nadi'] * 2), geometry=[LineString([(0, .01), (.01, .01)]), box(.01, .0095, .02, .0105)], crs=4326)
poly, line, _ = m['filter_within_boundary'](riv, ws, ws.geometry[0]); L = m['calculate_river_length']; print([(r['name'], round(r['length'] / 1000, 1)) for r in L(line) + L(poly)], 'the river is 2.2 km long')

print('== 5 drought: a watershed taken for two years of 5 weeks (gen_tehsil_report.py:1601, 1696)')
book = {}
teh = pull('dpr/gen_tehsil_report.py', ['get_agri_water_drought_data', 'get_socio_economic_nrega_data', 'get_fishery_water_potential_data'], DATA_DIR_TEMP='', read_sheet=lambda f, s: book[s].copy())
def drought(rows, areas):
    book.update(croppingIntensity_annual=pd.DataFrame([dict(UID=i, sum_area_in_ha=a) for i, a in enumerate(areas)]), croppingDrought_kharif=pd.DataFrame([dict(UID=i) | {k: v for y, (p, q, d) in enumerate(r) for k, v in ((f'Moderate_in_weeks_{2017 + y}', p), (f'Severe_in_weeks_{2017 + y}', q), (f'drysp_unit_4_weeks_{2017 + y}', d))} for i, r in enumerate(rows)]))
    r, t = teh['get_agri_water_drought_data']('S', 'D', 'b'); return r['total_area'], r['total_all_area'], t
print(drought([[(3, 2, 2), (5, 0, 2), (0, 0, 2)]], [1])); print('nothing known', drought([[(nan, nan, 2)] * 3], [1])); print('rule 3.1 with later = above:', drought([[(3, 2, 2), (5, 0, 2), (0, 0, 2)], [(6, 0, 1), (6, 0, 1), (0, 0, 3)], [(0, 0, 4), (0, 0, 2), (6, 0, 0)], [(0, 0, 0)] * 3], [1, 2, 3, 4]))

print('== 6 villages marked that are in no list of villages (gen_tehsil_report.py:2585-2640)')
kinds = ['Soil and water conservation', 'Land restoration', 'Plantations', 'Irrigation on farms', 'Other farm works', 'Off-farm livelihood assets', 'Community assets']
book.update(nrega_annual=pd.DataFrame([dict(mws_id=u) | {f'{k}_count_2005': v if k == 'Plantations' else 0 for k in kinds} for u, v in (('1_1', 99), ('1_2', 100))]), mws_intersect_villages=pd.DataFrame([{'MWS UID': u, 'Village IDs': str(l)} for u, l in (('1_1', [11, 98, 99]), ('1_2', [11, 12]))]), social_economic_indicator=pd.DataFrame(dict(village_id=[11, 12])))
r = teh['get_socio_economic_nrega_data']('S', 'D', 'b')[0]; print({k: v for k, v in r.items() if 'total' in k}, r['village_pattern'])

print('== 7 households that are blank (gen_dpr.py:682, get_dpr_sectionwise_data.py:272)')
w = [(NS(beneficiary_settlement=s, households_benefitted=h), '1_1') for s, h in (('Asha', 5), ('asha', None))]; sk = pull('dpr/utils.py', ['sort_key'])['sort_key']
print('page', pull('dpr/get_dpr_sectionwise_data.py', ['get_well_summary_data'], sort_key=sk)['get_well_summary_data'](w))
try: pull('dpr/gen_dpr.py', ['populate_consolidated_well_tables'], sort_key=sk, to_utf8=str)['populate_consolidated_well_tables'](Doc(), w); print('document made')
except Exception as e: print('document', type(e).__name__, e)
