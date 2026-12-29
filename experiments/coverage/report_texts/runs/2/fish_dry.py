"""CoRE Stack's own function for fish on a year without water. usage: fish_dry.py [LAYER], the published layer of water bodies of a tehsil as GeoJSON.
In the second part a water body counts in equal parts for its watersheds and areas are rounded to 0.01 ha, as in `create_excel_for_swb`."""
import collections, contextlib, io, json, sys
import pandas as pd, pymannkendall as mk
from pull import pull
SHEETS = {}
f = pull('dpr/gen_tehsil_report.py', ['get_fishery_water_potential_data'], DATA_DIR_TEMP='', pd=pd, mk=mk, read_sheet=lambda p, s: SHEETS[s])['get_fishery_water_potential_data']
def fish(rows):
    SHEETS['croppingIntensity_annual'] = pd.DataFrame([{'UID': r['UID'], 'sum_area_in_ha': 1, 'cropping_intensity_2017': 1} for r in rows]); SHEETS['surfaceWaterBodies_annual'] = pd.DataFrame(rows)
    with contextlib.redirect_stdout(io.StringIO()): return f('S', 'D', 'b')[0]
def row(uid, total, rabi, zaid, first=2017):
    r = {'UID': uid}
    for n, l in (('total', total), ('rabi', rabi), ('zaid', zaid)): r |= {f'{n}_area_in_ha_{first + i}': v for i, v in enumerate(l)}
    return r
def made(water): return row('1_1', water, [.6 * w for w in water], [.5 * w for w in water])
for name, water in (('water in each year', [5] * 9), ('none in 6 of 9 years', [5, 0, 0, 5, 0, 0, 0, 0, 5]), ('none in 8 of 9 years', [0, 0, 0, 0, 5, 0, 0, 0, 0])):
    r = fish([made(water)]); print(f'{name:22}', water, r['mws_intensity']['1_1'], r['mws_pattern']['1_1'])
if len(sys.argv) > 1:
    years = [f'{y}-{y + 1}' for y in range(17, 26)]; A = collections.defaultdict(lambda: [[0.0] * 9 for _ in range(3)])
    for b in (x['properties'] for x in json.load(open(sys.argv[1]))['features']):
        those = b['mws_uid_list'].split('|')
        for a in (A[u] for u in those):
            for i, y in enumerate(years): a[0][i] += b['area_' + y] / len(those); a[1][i] += b['area_ored'] * b['kr_' + y] / 100 / len(those); a[2][i] += b['area_ored'] * b['krz_' + y] / 100 / len(those)
    A = {u: [[round(v, 2) for v in l] for l in a] for u, a in A.items()}
    p = fish([row(u, *a) for u, a in A.items()])['mws_pattern']; good = [u for u in A if p[u]]; dry = {u: sum(t == 0 for t in A[u][0]) for u in good}
    zero = [u for u in good if all(sum(x / t for x, t in zip(A[u][k], A[u][0]) if t) / 9 > .3 for k in (1, 2))]
    print(len(A), 'watersheds,', len(good), 'good for fish; of these with a year without any water', sum(n > 0 for n in dry.values()), ', by number of such years', sorted(collections.Counter(dry.values()).items()), '; still good when such a year counts as 0', len(zero))
