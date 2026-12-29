"""The code's own get_terrain_data on the published terrain layers of Chintamani (114 watersheds).
usage: .tools/venv/bin/python chintamani.py SCRATCH"""
import contextlib, importlib, io, json, logging, os, sys, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
R = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../../../..'))
sys.path.insert(0, R + '/native/build/pipelines/B-scout')
import harness, pandas as pd
OUT = sys.argv[1].rstrip('/') + '/'
os.makedirs(OUT + 'S/D', exist_ok=True)
U, I, G = harness.load(OUT)
logging.disable(logging.CRITICAL)
rows = lambda n: [f['properties'] for f in json.load(open(f'{R}/native/build/terrain-scout/published/{n}.json'))['features']]
NAMES = ['Broad Sloppy and Hilly', 'Mostly Plains', 'Mostly Hills and Valleys', 'Broad Plains and Slopes']
terrain = [dict(UID=p['uid'], area_in_ha=p['area_in_ha'], plain_area_percent=p['plain_area'], ridge_area_percent=p['ridge_area'], slopy_area_percent=p['slopy_area'],
                valley_area_percent=p['valley_area'], hill_slope_area_percent=p['hill_slopes_area'], terrain_description=NAMES[p['terrainClusters']]) for p in rows('cluster')]
plain = [dict(UID=p['uid'], area_in_ha=p['area_in_ha'], forests_area_percent=p['forest'], shrub_scrubs_area_percent=p['shrubs_scrubs'], barren_area_percent=p['barren'], single_kharif_area_percent=p['sing_crop'],
              single_non_kharif_area_percent=p['sing_non_kharif_crop'], double_cropping_area_percent=p['double_crop'], triple_cropping_area_percent=p['triple_crop']) for p in rows('lulc_plain')]
slope = [dict(UID=p['uid'], area_in_ha=p['area_in_ha'], forests_area_percent=p['forests'], shrub_scrubs_area_percent=p['shrub_scrub'], barren_area_percent=p['barren'], single_kharif_area_percent=p['sing_kharif'],
              single_non_kharif_area_percent=p['sing_non_kharif'], double_cropping_area_percent=p['double'], triple_cropping_area_percent=p['triple']) for p in rows('lulc_slope')]
with pd.ExcelWriter(OUT + 'S/D/d_c.xlsx', engine='openpyxl') as w:
    for n, v in (('terrain', terrain), ('terrain_lulc_plain', plain), ('terrain_lulc_slope', slope)):
        pd.DataFrame(v).to_excel(w, sheet_name=n, index=False)
print('lines: terrain', len(terrain), 'plains', len(plain), 'slopes', len(slope))
with contextlib.redirect_stdout(io.StringIO()):
    r = {s['UID']: G.get_terrain_data('S', 'D', 'c', s['UID']) for s in slope}
one = r[slope[0]['UID']]
kinds = ['shrubs', 'barren', 'trees', 'farm']
print('slopes, tehsil by the code', dict(zip(kinds, (round(float(x), 2) for x in one[6]))))
for u, x in r.items():
    print('   watershed', u, dict(zip(kinds, (round(float(v), 2) for v in x[5]))))
a = sum(p['area_in_ha'] for p in slope)
print('slopes, weighted over the', len(slope), 'watersheds that have them: shrubs', round(sum(p['area_in_ha'] * p['shrub_scrubs_area_percent'] for p in slope) / a, 2),
      'trees', round(sum(p['area_in_ha'] * p['forests_area_percent'] for p in slope) / a, 2), ' their area is', round(100 * a / sum(p['area_in_ha'] for p in terrain), 2), '% of the tehsil')
# How much of a watershed is neither plain nor slope, and what a sum weighted by plains and slopes leaves out
rest = [100 - p['plain_area_percent'] - p['slopy_area_percent'] for p in terrain]
print('land that is neither plain nor slope: median', round(sorted(rest)[57], 1), '%, largest', round(max(rest), 1), '%')

# The sentence on cropping intensity: from the smallest to the largest year, and from the first to the last
crop = [f['properties'] for f in json.load(open(f'{R}/native/build/pipelines/B/crop_intensity.chik_ballapur_chintamani_intensity.json'))['features']]
Y = [str(y) for y in range(2017, 2026)]
drought = [f['properties'] for f in json.load(open(f'{R}/native/build/pipelines/B/drought.chik_ballapur_chintamani_drought.json'))['features']]
with pd.ExcelWriter(OUT + 'S/D/d_i.xlsx', engine='openpyxl') as w:
    pd.DataFrame([dict({'UID': p['uid'], 'sum_area_in_ha': 1}, **{f'cropping_intensity_unit_less_{y}': p[f'cropping_intensity_{y}'] for y in Y}) for p in crop]).to_excel(w, sheet_name='croppingIntensity_annual', index=False)
    pd.DataFrame([dict({'UID': p['uid']}, **{f'{k}_in_weeks_{y}': 0 for k in ('Moderate', 'Severe') for y in Y}) for p in drought]).to_excel(w, sheet_name='croppingDrought_kharif', index=False)
said = []
with contextlib.redirect_stdout(io.StringIO()):
    for p in crop:
        t = G.get_cropping_intensity('S', 'D', 'i', p['uid'])[0]
        v = [round(float(p[f'cropping_intensity_{y}']), 2) for y in Y]
        if 'has increased' in t or 'has reduced' in t: said.append((p['uid'], 'increased' if 'has increased' in t else 'reduced', v))
wrong = [(u, k, v) for u, k, v in said if (v[0], v[-1]) != ((min(v), max(v)) if k == 'increased' else (max(v), min(v)))]
print('cropping intensity: sentence of a change for', len(said), 'of', len(crop), 'watersheds; the two figures are not those of the first and last year in', len(wrong))
for x in wrong[:3]: print('  ', *x)
