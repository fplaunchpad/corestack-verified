"""Figures of the reports that a proved program gives with other arguments: the programs in native/build on made-up tables,
beside CoRE Stack's own functions where these run here. usage: covered.py SCRATCH"""
import os, subprocess, sys
from collections import defaultdict
from types import SimpleNamespace as NS
import geopandas as gpd, numpy as np, pandas as pd
from shapely.geometry import Point, box
from pull import ROOT, pull
from rule import classes, fish, same, school, R, M
B = ROOT / 'native/build'; tmp = sys.argv[1]; os.makedirs(tmp, exist_ok=True); n = bad = 0
sys.path.insert(0, str(ROOT / 'native/places')); import ask
def eq(name, got, want):
    global n, bad; n += 1; bad += got != want; print(name, '|', got, '' if got == want else f'and not {want}')
def line(program, *q):
    i, o = tmp + '/in', tmp + '/out'; open(i, 'w').write(' '.join(map(str, q)) + '\n'); r = subprocess.run([B / program / program, i, o], capture_output=True, text=True, timeout=30)
    assert r.returncode == 0, r.stderr; return [int(x) for x in open(o).read().split()]
def places(*a, **k): return ask.ask(B / 'places/places', ask.question(*a, **k), tmp).split('\n')[:-1]

print('323 mean of a section: village_records, kind 6, one group, equal weight. rows, places, matched; animals; k; mean; k; classes')
def mean(l, gaps=1): return line('village_records', 6, 1, gaps, 0, 0, 1, len(l), *(x for i in range(len(l)) for x in (i + 1, 1)), 1, len(l), *(x for i, v in enumerate(l) for x in (i + 1, M, v, M, M)))[8:11]
vil = pull('dpr/gen_village_report.py', ['_cluster_to_color', '_cluster_label', '_format_raw_param', '_build_raw_params', 'SECTION_RAW_PARAMS', 'BASIC_INFRA_RAW_PARAMS', 'get_basic_infrastructure', 'get_community_institutes'], pd=pd)
row = dict(village_id='1', road_connectivity_cat_value=.5, energy_access_cat_value=.75, housing_quality_cat_value=.12); code = lambda **k: vil['get_basic_infrastructure']('S', 'D', 'b', '1', df=pd.DataFrame([row | k]))['composite_score']
eq('three values', mean([500_000, 750_000, 120_000]), [R(code() * 10 ** 6), 0, 3])
eq('one blank, skip', mean([500_000, M, 120_000]), [310_000, 0, 2]); eq('one blank, strict', mean([500_000, M, 120_000], 0), [M, 4, 2]); print('CoRE Stack with one blank:', code(energy_access_cat_value=np.nan), '; without the column:', vil['get_basic_infrastructure']('S', 'D', 'b', '1', df=pd.DataFrame([{k: v for k, v in row.items() if 'energy' not in k}]))['composite_score'])
eq('nature: index 0.5 and 299 works', mean([500_000, classes([(None, 299)], 'number', 100, 300)[0][2] * 10_000]), [580_000, 0, 2])

print('326 wells of a settlement: village_records, kind 6, each. group, wells; households; k')
W = [('Asha', 5), ('Upper', 4), ('Asha', 3), ('NA', 2), ('Asha', 0)]; g = same([(s, None) for s, _ in W])[0]
r = line('village_records', 6, 1, 1, 0, 0, 1, len(W), *(x for i, k in enumerate(g) for x in (i + 1, k)), 1, len(W), *(x for i, (_, h) in enumerate(W) for x in (i + 1, h, M, M, M)))[1:]
rows = [r[i:i + 14] for i in range(0, len(r), 14)]
utils = pull('dpr/utils.py', ['sort_key']); data = pull('dpr/get_dpr_sectionwise_data.py', ['get_well_summary_data'], defaultdict=defaultdict, sort_key=utils['sort_key'])
eq('wells and households', [(x[0], x[1], x[4], x[6]) for x in rows], [(i + 1, t['num_wells'], t['households'], t['num_wells']) for i, t in enumerate(data['get_well_summary_data']([(NS(beneficiary_settlement=s, households_benefitted=h), 0) for s, h in W]))])

print('319 any village of a watershed passes: village_indicators, section 3, largest of the groups. value, reason, k, n')
def anyone(villages, flags, gaps=1): return line('village_indicators', 3, 0, 1, gaps, 1, 1, 1, 1, 1, 1, len(villages), *villages, 0, 0, 1, len(flags), *(x for p in flags for x in p))[-4:]
eq('0 and 1', anyone([11, 12], [(11, 0), (12, 1)]), [1, 0, 2, 2]); eq('0 and 0', anyone([11, 12], [(11, 0), (12, 0)]), [0, 0, 2, 2]); eq('1 and blank, skip', anyone([11, 12], [(11, 1), (12, M)]), [1, 0, 1, 2]); eq('1 and blank, strict', anyone([11, 12], [(11, 1), (12, M)], 0), [M, 4, 1, 2])

print('325 settlement and well: places, section 4. state, number, share, others')
sheds = [(i + 1, [], ask.box(10 * i, 0, 10 * i + 10, 10)) for i in range(3)]; H = ask.HUN; pts = [(x * H, 5 * H) for x in (5, 10, 25, 30, 31)]
gdf = gpd.GeoDataFrame({'uid': [1, 2, 3]}, geometry=[box(10 * i, 0, 10 * i + 10, 10) for i in range(3)]); dpr = pull('dpr/gen_dpr.py', ['get_mws_uid_for_settlement_gdf'], Point=Point)
first = [int(l.split()[1]) for l in places(4, 1, one=sheds, two=[(None, [], p) for p in pts])[1:]]
eq('settlements, first', first, [int(dpr['get_mws_uid_for_settlement_gdf'](gdf, 5, x // H) or 0) for x, _ in pts])
eq('settlements, largest', [int(l.split()[1]) for l in places(4, 0, one=sheds, two=[(None, [], p) for p in pts])[1:]], [1, 2, 3, 0, 0])
eq('wells, only the watersheds 1 and 2 have a settlement', [int(l.split()[1]) for l in places(4, 0, one=sheds[:2], two=[(None, [], p) for p in pts])[1:]], [1, 2, 0, 0, 0])
def centre(*boxes):
    q = ['outlines', 1, 'watershed', 'stored', 'nearest', '-', len(boxes)]
    for w, s, e, t in boxes: q += [1, 4, w, s, e, s, e, t, w, t]
    open(tmp + '/z', 'w').write('\n'.join(map(str, q)) + '\n'); return subprocess.run([B / 'zones_proof/build/zones', tmp + '/z'], capture_output=True, text=True).stdout.split('\n')
two = [('78', '13', '78.1', '13.1'), ('78.1', '13', '78.2', '13.3')]; c = box(78, 13, 78.1, 13.1).union(box(78.1, 13, 78.2, 13.3)).centroid
z = [l for l in centre(*two) if l.startswith('centre')]; eq('centre of two watersheds: zones, outlines', z, [f'centre 0 {round(c.x * 1e9)} {round(c.y * 1e9)}'])

print('322 group of schools: places, section 9. distance, class, k, n; then section 9 of rule 2')
def group(take, gaps, *d): return places(9, take, gaps, len(d), one=[(x, [], None) for x in d], two=[(None, [list(range(1, len(d) + 1))], None)])[1]
eq('farthest of three', group(0, 0, 1000, 1500, 1900), '1900 3 3 3'); eq('one missing, strict', group(0, 0, 1000, None, 1900), 'M 0 2 3'); eq('nearest of three', group(1, 1, None, 9000, 7900), '7900 3 2 3'); eq('class', school(1900, 7900), (1, 0, 100))

print('320 trend of the yearly water: indicators, ground_trend with level 0; and the score')
def trend(l):
    y = len(l); q = [y, 0, 1, 0, 384145882, 0, 5, 0, 0, 0, 20, 0]
    for name in ('rain', 'kharif', 'runoff', 'storage', 'intensity', 'one', 'two', 'three'): q += [y, *(l if name == 'storage' else [0] * y)]
    q += [y, *[0] * y, y, *[0] * y, y, *[M] * y, 0, 0]; r = subprocess.run([B / 'indicators/run'], input=' '.join(map(str, q)), capture_output=True, text=True)
    return next((int(x.split()[1]) for x in r.stdout.split('\n') if x.startswith('ground_trend')), r.stdout + r.stderr)
import pymannkendall as mk
for l in ([100, 80, 60, 40, 20], [50, 50, 50, 50, 50, 50], [1, 2, 3, 8, 4, 5, 6, 7], [100, 50, 10, 1]):
    lib = {'decreasing': -1, 'no trend': 0, 'increasing': 1}[mk.original_test(l).trend]; eq(str(l), trend(l), lib if len(l) > 4 else M); print('   score', fish(500_000, 400_000, trend(l), 300_000))
print(n, 'comparisons,', bad, 'differ')
