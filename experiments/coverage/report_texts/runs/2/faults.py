"""Runs behind faults_2.md: the project's own functions on made-up input. usage: faults.py SCRATCH"""
import warnings; warnings.filterwarnings('ignore')
import ast, contextlib, io, json, os, sys
from collections import defaultdict
from datetime import datetime
from types import SimpleNamespace as NS
from unittest.mock import MagicMock
import geopandas as gpd, numpy as np, pandas as pd, pymannkendall as mk
from shapely.geometry import Point, box
from pull import pull
tmp = sys.argv[1] + '/'; os.makedirs(tmp + 'S/D', exist_ok=True); BOOK = tmp + 'S/D/d_b.xlsx'
def quiet(f, *a, **k):
    with contextlib.redirect_stdout(io.StringIO()): return f(*a, **k)
def tried(f, *a, **k):
    try: return quiet(f, *a, **k)
    except Exception as e: return f'{type(e).__name__}: {e}'
def book(**sheets):
    with pd.ExcelWriter(BOOK) as w:
        for n, d in sheets.items(): pd.DataFrame(d).to_excel(w, sheet_name=n, index=False)
read = lambda p, s: pd.read_excel(p, sheet_name=s)
SHEETS = defaultdict(lambda: 'x', nrega_annual='nrega_annual', nrega_assets_village='nrega_assets_village')
stats = pull('stats_generator/utils.py', ['create_excel_for_nrega_assets', 'create_excel_village_nrega_assets', 'get_season', 'process_feature'],
             gpd=gpd, pd=pd, datetime=datetime, json=json, EXCEL_SHEET_BY_KEY=SHEETS)

print('== 1 dates of employment works: works counted per watershed, per village')
def works(dates, cat='Plantation'):
    sq = lambda **p: {'type': 'Feature', 'properties': p, 'geometry': box(0, 0, 1, 1).__geo_interface__}
    pts = [{'type': 'Feature', 'properties': {'creation_t': d, 'WorkCatego': cat}, 'geometry': Point(.5, .5).__geo_interface__} for d in dates]
    out = []
    with pd.ExcelWriter(tmp + 'w.xlsx') as w:
        pd.DataFrame().to_excel(w, sheet_name='empty')
        r = tried(stats['create_excel_for_nrega_assets'], {'features': pts}, {'features': [sq(uid='1_1')]}, None, w, 2005, 2025)
        v = tried(stats['create_excel_village_nrega_assets'], pd.DataFrame([{'creation_t': d, 'WorkCatego': cat, 'vill_ID': 1, 'vill_name': 'Asha'} for d in dates]),
                  None, w, pd.DataFrame([{'vill_ID': 1, 'vill_name': 'Asha'}]), 2005, 2025)
    b = pd.read_excel(tmp + 'w.xlsx', sheet_name=None)
    for s, r in (('nrega_annual', r), ('nrega_assets_village', v)):
        out.append(int(b[s].select_dtypes('number').filter(like='_count_').sum().sum()) if s in b else r or 'no sheet')
    return out
full = '2019-07-05 12:04:33.44'
for n, d in (('three with a full date', [full] * 3), ('one of three without a date', [full, None, full]), ('one of three with an empty text', [full, '', full]), ('three with a date and no time', ['2019-07-05'] * 3),
             ('05-Jul-19', ['05-Jul-19 12:04:33']), ('05-07-2019', ['05-07-2019 12:04:33']), ('13-07-19', ['13-07-19 12:04:33'])): print(f'{n:34}', *works(d))

print('== 2 seasons: a fortnight with a blank')
fort = lambda *v: {'properties': {'uid': '1_1', **{d: x if isinstance(x, str) else json.dumps({'Precipitation': x}) for d, x in v}}}
for n, v in (('10, 20', (10, 20)), ('10, null', (10, None)), ('10, NaN', (10, float('nan'))), ('10, text n/a', (10, 'n/a'))):
    r = tried(stats['process_feature'], fort(('2020-07-01', v[0]), ('2020-07-15', v[1]))); print(f'{n:14}', r if isinstance(r, str) else r['precipitation']['kharif'])
r = quiet(stats['process_feature'], fort(('2020-06-30', 140.0), ('2020-07-14', 14.0))); print('140 from 30 June, 14 from 14 July:', r['precipitation'])

teh = pull('dpr/gen_tehsil_report.py', ['get_socio_economic_caste_data', 'get_socio_economic_nrega_data', 'get_fishery_water_potential_data'], DATA_DIR_TEMP=tmp, pd=pd, mk=mk, read_sheet=read)
print('== 3 shares of groups in the tehsil report')
def caste(rows): book(social_economic_indicator=[dict(zip(('village_id', 'total_population_count', 'SC_percent', 'ST_percent'), r)) for r in rows]); return quiet(teh['get_socio_economic_caste_data'], 'S', 'D', 'b')
for n, rows in (('17 and 33 exactly', [(1, 1000, 17, 33)]), ('just above', [(1, 1000, 17.1, 33.1)]), ('SC in one, ST in another line', [(1, 1000, 40, 0), (1, 300, 0, 40)]),
                ('two lines with one number', [(1, 1000, 40, 40), (1, 1000, 40, 40)]), ('a blank population', [(1, None, 40, 40), (2, 500, 40, 40)])):
    r, pie = caste(rows); print(f'{n:32} villages {r["total_villages"]}, people {r["total_population"]}, groups {pie["values"]}, intensity {r["village_intensity"]}')

print('== 4 years of the works in the tehsil report')
def nrega(first, last, works, lists):
    book(nrega_annual=[{'mws_id': u, **{f'{c}_count_{y}': n if y == first and c == 'Plantations' else 0 for y in range(first, last) for c in ('Plantations', 'Community assets')}} for u, n in works],
         mws_intersect_villages=[{'MWS UID': u, 'Village IDs': str(l)} for u, l in lists], social_economic_indicator=[{'village_id': v} for v in (11, 12, 13)])
    return quiet(teh['get_socio_economic_nrega_data'], 'S', 'D', 'b')[0]
r = nrega(2017, 2023, [('1_1', 99), ('1_2', 100)], [('1_1', [11, 99]), ('1_2', [11, 12]), ('1_3', [13])])
print('sheet with 2017 to 2022:', r['year_range'], '| villages marked', r['total_villages'], 'of', r['total_all_villages'], r['village_pattern'])

print('== 5 fish')
def fish(total, rabi, zaid):
    y = range(2017, 2017 + len(total)); row = {'UID': '1_1'}
    for n, l in (('total', total), ('rabi', rabi), ('zaid', zaid)): row |= {f'{n}_area_in_ha_{a}': v for a, v in zip(y, l)}
    book(croppingIntensity_annual=[{'UID': '1_1', 'sum_area_in_ha': 1, 'cropping_intensity_2017': 1}], surfaceWaterBodies_annual=[row]); return quiet(teh['get_fishery_water_potential_data'], 'S', 'D', 'b')[0]
for n, a in (('30 percent exactly', ([100] * 5, [30] * 5, [30] * 5)), ('31 percent', ([100] * 5, [31] * 5, [31] * 5)), ('falling, 5 years', ([100, 80, 60, 40, 20], [50, 40, 30, 20, 10], [50, 40, 30, 20, 10])),
             ('falling, 4 years', ([100, 50, 10, 1], [50, 25, 5, .5], [50, 25, 5, .5])), ('blank but one year', ([None, None, None, None, 1], [None] * 4 + [1], [None] * 4 + [1]))):
    r = fish(*a); print(f'{n:20}', r['mws_intensity'], r['mws_pattern'])

vil = pull('dpr/gen_village_report.py', ['_cluster_to_color', '_cluster_label', '_safe_cluster', '_color_to_score', '_format_raw_param', '_build_raw_params', 'SECTION_RAW_PARAMS', 'get_education_institutions',
           'get_ecological_climate_resiliance', 'get_irrigation_Infra', 'get_all_villages_irrigation_infra', 'get_community_institutes'], pd=pd, np=np)
print('== 6 schools: essential km, higher km, colour, score')
def school(*v): return vil['get_education_institutions']('S', 'D', 'b', '1', df_facilities=pd.DataFrame([dict(zip(('village_id', 'school_primary_distance_in_km', 'school_upper_primary_distance_in_km', 'school_secondary_distance_in_km',
        'school_higher_secondary_distance_in_km', 'college_distance_in_km', 'universities_distance_in_km'), ('1', *v)))]))
N = None
for v in ((1, 1, 1.9, 7.9, 20, 30), (1, 1, 2, 7.9, 20, 30), (1, 1, 2, 8, 20, 30), (1, 1, 2.1, 8, 20, 30), (1, 1, 2.1, 8.1, 20, 30), (1, 1, 1, 9, 20, 30), (1, 1, N, 3, 20, 30), (1, 1, N, 9, 20, 30), (1, 1, 1, N, N, N)): print(f'{str(v):34}', [x if x is None or isinstance(x, str) else float(x) for x in school(*v)])
print('no line for the village:', vil['get_education_institutions']('S', 'D', 'b', '2', df_facilities=pd.DataFrame([{'village_id': '1'}])), '(0.33 is then used)')

print('== 7 classes')
for c in ('HIGH', ' high ', 'Medium', 'Very High', 'LOW', '', None, float('nan')): print(f'{str(c)!r:12}', vil['_cluster_to_color'](c), vil['_cluster_label'](c), vil['_color_to_score'](vil['_cluster_to_color'](c)))
def irrigation(cluster, value):
    d = pd.DataFrame([{'village_id': '1', 'agriculture_irrigation_watershed_cat_value': value, 'agriculture_irrigation_watershed_cat_cluster': cluster}])
    return tried(vil['get_irrigation_Infra'], 'S', 'D', 'b', '1', df=d).get('data'), tried(vil['get_all_villages_irrigation_infra'], 'S', 'D', 'b', df=d)['1']['irrigation_watershed_color']
for v in ((N, .32), (N, .33), (N, .66), (N, .67), (N, .664), ('HIGH', .1), ('', .9), (N, N)): print(v, irrigation(*v))
def works_score(*n): return quiet(vil['get_ecological_climate_resiliance'], 'S', 'D', 'b', '1', df=pd.DataFrame([{'village_id': '1', 'agriculture_organic_farming_cat_value': .5}]), df_nrega=pd.DataFrame([{'vill_id': '1', 'vill_name': 'Asha', **{f'Plantations_count_{2010 + i}': v for i, v in enumerate(n)}}]))
for v in ((99,), (100,), (299,), (300,), (150, 150), (400, N)): r = works_score(*v); print('works', v, r['data'][2:4], round(r['composite_score'], 4))

print('== 8 settlements, wells and their watershed')
gdf = gpd.GeoDataFrame({'uid': ['1_1', '1_2', '1_3']}, geometry=[box(0, 0, 1, 1), box(1, 0, 2, 1), box(2, 0, 3, 1)])
class Rows(list):
    def filter(s, **k): return s
    def exclude(s, **k): return s
wells = Rows(NS(longitude=x, latitude=y, beneficiary_settlement=s, households_benefitted=h) for x, y, s, h in ((1, .5, 'Asha', 5), (.5, .5, 'asha', 4), (2.5, .5, 'Asha', 3), (3, .5, 'NA', 2)))
to = lambda v: str(v)
dpr = pull('dpr/gen_dpr.py', ['get_mws_uid_for_settlement_gdf', 'get_all_wells_with_mws'], Point=Point, to_utf8=to, ODK_well=NS(objects=wells))
for x in (.5, 1, 0, 3, 3.1): print('settlement at', x, dpr['get_mws_uid_for_settlement_gdf'](gdf, .5, x))
got = dpr['get_all_wells_with_mws'](NS(id=1), ['1_1', '1_2'], gdf); print('wells', [(w.longitude, m) for w, m in got])
utils = pull('dpr/utils.py', ['sort_key', 'determine_caste_fields'])
data = pull('dpr/get_dpr_sectionwise_data.py', ['get_well_summary_data'], defaultdict=defaultdict, sort_key=utils['sort_key'])
print('tallies', [tuple(r.values()) for r in data['get_well_summary_data'](got)])
print('== 9 groups of a settlement')
for c in ((0, 0, 0, 0), (5, 0, 0, 0), (5, 1, 0, 0), (5, N, 0, 0), (N,) * 4, ('', '', '', ''), ('5', '0', '', ''), ('none', '', '', ''), (-1, 0, 0, 0)): print(c, utils['determine_caste_fields'](dict(zip(('count_sc', 'count_st', 'count_obc', 'count_general'), c)))[:3])

print('== 10 shares, stresses')
api = pull('dpr/tehsil_report.py', ['_build_mix', '_build_setting', '_percent', '_humanise', 'SYSTEMS', 'CONTEXT_DIMENSIONS', 'CONTEXT_CLASSES', 'MIN_UNCATEGORISED_SHARE', '_iter_patterns', 'build_pattern_maps'])
for s in ({'a': .3, 'b': .5, 'c': .15}, {'a': .5, 'b': .495}, {'a': .5, 'b': .494}, {'a': .6, 'b': .6}, {'a': .5, 'b': .5}, {}): print(s, [(c['label'], c['percent']) for c in api['_build_setting']({'aquifer': s})[0]['classes']])
print('mix of 0.3 and 0.5:', [(c['label'], c['percent']) for c in api['_build_mix']({'shares': {'a': .3, 'b': .5}})])
pat = lambda i, t, *m: {'id': i, 'type': t, 'label': i, 'mws': [{'id': u, 'intensity': 1} for u in m]}
print(api['build_pattern_maps']({'observed_stresses': [{'stresses': [{'pathways': [{'patterns': [pat('P', 'stress', '1_1', '1_2'), pat('Q', 'opportunity', '1_1')]}]}, {'pathways': [{'patterns': [pat('P', 'stress', '1_1', '1_3'), pat('R', 'stress', '1_1', '1_1')]}]}]}]})['mwsStresses'])

print('== 11 hectares to acres')
crops = [NS(data_crop=dict(total_area_cultivation_kharif=v), **{k: '' for k in ('crop_grid_id', 'beneficiary_settlement', 'irrigation_source', 'land_classification', 'cropping_patterns_kharif', 'cropping_patterns_rabi', 'cropping_patterns_zaid', 'agri_productivity')}) for v in (1, 5, 13, 32, 1000, '2.5', '1,5', 'nan', -1, 0)]
serv = pull('dpr/services.py', ['get_crops_data', '_status_totals', 'get_dpr_status_tracking', '_count_by_status'], ODK_crop=NS(objects=Rows(crops)), VALID_DEMAND_STATUSES=['PENDING', 'SUBMITTED', 'APPROVED', 'REVERTED', 'REJECTED'])
exact = lambda ha: ha * 390625000 / 158080329
for c, r in zip(crops, serv['get_crops_data'](1)):
    v = c.data_crop['total_area_cultivation_kharif']; print(v, r['kharif_acres'], round(exact(v), 4) if not isinstance(v, str) else '')
print('== 12 submitted: 3 submitted, 2 approved, 1 rejected')
class Q(list):
    def filter(s, **k): return Q(x for x in s if all(x.get(a) == b for a, b in k.items()))
    def exclude(s, **k): return Q(x for x in s if not all(x.get(a) == b for a, b in k.items()))
    def count(s): return len(s)
recs = Q({'plan_id': '1', 'st': t, 'is_deleted': False} for t in ['SUBMITTED'] * 3 + ['APPROVED'] * 2 + ['REJECTED']); m = {'well': (NS(objects=recs), 'id', 'st')}
serv.update(RESOURCE_TYPE_MAP=m, DEMAND_TYPE_MAP={}, ALL_TYPE_MAP=m)
print('tracking of all plans:', serv['_status_totals']({'SUBMITTED': 3, 'APPROVED': 2, 'REJECTED': 1}, {})['SUBMITTED']['resources'], '| page of the plan:', serv['get_dpr_status_tracking'](1)['statuses'][0]['sub_sections'][0]['count'])
