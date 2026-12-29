"""297, type of rainfall, and 300, advice on land use: native/watershed_texts, sections 12 and 8, beside CoRE Stack.
usage: . .tools/kept/scripts/places_env.sh; $PY experiments/coverage/leftovers/run_watershed_texts.py SCRATCH"""
from base import *
import numpy as np, pandas as pd
from scipy.spatial.distance import jensenshannon

ABOVE, BELOW, AT_LEAST, NOT = 3, 4, 5, 2
isna = lambda v: v is None or (isinstance(v, float) and math.isnan(v))
def patterns(unknown, table, watersheds):
    """Section 12, all figures single. table: lists of conditions (figure from 1, op, limit). watersheds: lists of cells, a fraction or None for a blank. For each watershed the state of each pattern: 1, 0 or None."""
    f = len(watersheds[0]); q = [12, unknown, len(watersheds), f, len(table), *[0] * f]
    for conditions in table:
        q += [1, len(conditions)]
        for i, op, limit in conditions: q += [i, op, Q(limit).numerator, Q(limit).denominator]
    for w in watersheds:
        for v in w: q += ['M', 'M', 4] if v is None else [Q(v).numerator, Q(v).denominator, 0]
    a = lines('watershed_texts/watershed_texts', [q])[0]; assert a[0] == '0', a[:3]; a = a[1:]; n = 3 * len(table) + 2; assert len(a) == n * len(watersheds)
    return [[None if a[n * k + 3 * p] == 'M' else int(a[n * k + 3 * p]) for p in range(len(table))] for k in range(len(watersheds))]
G = pull('dpr/gen_mws_report.py', ['get_rainfall_type', 'get_terrain_data'], pd=pd, np=np, jensenshannon=jensenshannon, DATA_DIR_TEMP='', _get_excel_file=lambda p: now['book'], read_excel_sheet=lambda *a, **k: now['book'].read(*a, **k)); now = {}

print('297, type of rainfall: five patterns, one for each class, on one figure')
NAMES = ('Semi-arid', 'Arid', 'Moderate', 'High', 'Very high')
def table(l): return [[(1, BELOW, l[0])], *[[(1, AT_LEAST, a), (1, BELOW, b)] for a, b in zip(l, l[1:])], [(1, AT_LEAST, l[-1])]]
def compare_297(name, rain, limits=(740, 960, 1200, 1620)):
    t, m = Tally(f'   {name}'), Tally(f'   {name}: a blank, "Very high" in the code and no class known here')
    for v, s in zip(rain, patterns(0, table(limits), [[None if isna(v) else v] for v in rain])):
        code = G['get_rainfall_type'](nan if isna(v) else float(v))
        if isna(v): m.equal((s, code), ([None] * 5, 'Very high'), v); continue
        assert sum(s) == 1; t.equal(NAMES[s.index(1)], code, float(v))
    t.say(); m.say() if m.n else None
rng = random.Random(297)
rain = [nan if k % 25 == 0 else rng.choice((740, 960, 1200, 1620)) + Q(rng.choice((-1, 0, 1)), 100) if k % 3 == 0 else Q(rng.randint(0, 300_000), 100) for k in range(300)]
compare_297('300 made-up values, a third of them at a limit or 0.01 mm beside it', rain)
year = lambda p, y: Q(repr(json.loads(p[f'{y}_{y + 1}'])['Precipitation'])); sheds = [f['properties'] for f in layer('pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json')]
years = [y for y in range(2017, 2030) if all(p.get(f'{y}_{y + 1}') for p in sheds)]
mean = [sum(year(p, y) for y in years) / len(years) for p in sheds]                                # the mean is the input of this entry; the sum is done here
compare_297(f'the mean of {len(years)} years in the 114 watersheds of Chintamani', mean); compare_297('each year of each of them', [year(p, y) for p in sheds for y in years])
compare_297('control: the limit 960 changed to 900', mean + rain[1:60], (740, 900, 1200, 1620))
print('   the five patterns for exactly 960 mm:', patterns(0, table((740, 960, 1200, 1620)), [[960]])[0])

print('300, advice on land use: three patterns')
TEXTS = ('Forested areas in hills', 'sparsely vegetated areas on barren hills', 'Cropping areas on plains may benefit from checkdams')
FORMS = {'Broad Sloppy and Hilly': 0, 'Mostly Plains': 1, 'Mostly Hills and Valleys': 2, 'Broad Plains and Slopes': 3}
ADVICE = [[(1, ABOVE, 15)], [(2, ABOVE, 10)], [(3, ABOVE, 15), (4, NOT, 0), (4, NOT, 2)]]
CROPS = ('single_kharif', 'double_cropping', 'triple_cropping'); q2 = lambda v: None if isna(v) else Q(repr(float(v)))
def farmland(rows):
    """The three shares of crops added up by section 8, in ten-thousandths of a percent. None when one is blank."""
    c = lambda v: ('M', 4) if isna(v) else (whole(v, 10_000), 0); out = []
    for a in lines('watershed_texts/watershed_texts', [[8, 1, 0, 3, 1_000_000, 0, *(x for k in CROPS for x in c(r[f'{k}_area_percent']))] for r in rows]): assert a[0] == '0', a; out.append(None if a[1] == 'M' else Q(int(a[1]), 10_000))
    return out
def compare_300(name, sheets, advice=ADVICE, unknown=1):
    """A watershed without a line for slopes or plains has a missing figure, and `fails` gives no advice then, as the code does."""
    t = [Tally(f'   {name}: {x}') for x in ('trees on slopes', 'shrubs on slopes', 'farmland on plains')]; cells, code = [], []
    for b in sheets:
        now['book'] = Book(**b); slope = {r['UID']: r for r in b['terrain_lulc_slope'].to_dict('records')}; plain = b['terrain_lulc_plain'].to_dict('records'); farm = dict(zip([r['UID'] for r in plain], farmland(plain) if plain else []))
        for r in b['terrain'].to_dict('records'):
            s = slope.get(r['UID'], {}); cells.append([q2(s.get('forests_area_percent')), q2(s.get('shrub_scrubs_area_percent')), farm.get(r['UID']), FORMS.get(r['terrain_description'])])
            with np.errstate(all='ignore'): x = G['get_terrain_data']('s', 'd', 'b', r['UID'])
            assert len(x[5]) == 4, 'the code gave up'; code.append(([x_ in x[0] for x_ in TEXTS], r))
    got = patterns(unknown, advice, cells)
    for g, (c, r) in zip(got, code):
        for i in range(3): t[i].equal(g[i], int(c[i]), (r['UID'], r['terrain_description']))
    for x in t: x.say()
    return cells, code, got
def made(rng, k):
    n = rng.randint(1, 6); gap = k % 4 == 1; v = lambda *a: nan if gap and rng.random() < .06 else rng.choice((*a, round(rng.uniform(0, 30), 2)))
    ter = pd.DataFrame([dict({'UID': f'{k}_{i}', 'area_in_ha': round(rng.uniform(1, 4000), 2), 'terrain_description': rng.choice(list(FORMS))}, **{f'{f}_area_percent': 20.0 for f in ('slopy', 'plain', 'ridge', 'valley', 'hill_slope')}) for i in range(n)]); names = ('shrub_scrubs', 'barren', 'forests', 'single_kharif', 'single_non_kharif', 'double_cropping', 'triple_cropping')
    def sheet(p):
        r = [dict({'UID': u, 'area_in_ha': a}, **{f'{c}_area_percent': v(10.0, 9.99, 10.01) if c == 'shrub_scrubs' else v(15.0, 14.99, 15.01) if c == 'forests' else round(rng.uniform(0, 9), 2) if rng.random() < .97 else v(5.0) for c in names}) for u, a in zip(ter['UID'], ter['area_in_ha']) if rng.random() < p]; return pd.DataFrame(r, columns=['UID', 'area_in_ha', *(f'{c}_area_percent' for c in names)])
    return dict(terrain=ter, terrain_lulc_slope=sheet(.8), terrain_lulc_plain=sheet(.9))
rng = random.Random(300); sheets = [made(rng, k) for k in range(220)]; cells, code, got = compare_300('220 made-up tehsils', sheets); print('      watersheds', len(cells), ', with a missing figure', sum(None in c for c in cells), ', advice given', [sum(g[i] for g in got) for i in range(3)])
P = published(['terrain']); cells, code, got = compare_300('Chintamani, 114 watersheds', [P]); print('      advice given', [sum(g[i] for g in got) for i in range(3)])
compare_300('control: 15 percent of trees changed to 14', sheets, [[(1, ABOVE, 14)], *ADVICE[1:]])
one = lambda crops, area, form='Mostly Plains': dict(terrain=pd.DataFrame([dict({'UID': 'a', 'area_in_ha': area, 'terrain_description': form}, **{f'{f}_area_percent': 20.0 for f in ('slopy', 'plain', 'ridge', 'valley', 'hill_slope')})]), terrain_lulc_slope=pd.DataFrame(columns=['UID', 'area_in_ha', *(f'{c}_area_percent' for c in ('shrub_scrubs', 'barren', 'forests', 'single_kharif', 'single_non_kharif', 'double_cropping', 'triple_cropping'))]), terrain_lulc_plain=pd.DataFrame([dict(UID='a', area_in_ha=area, shrub_scrubs_area_percent=0.0, barren_area_percent=0.0, forests_area_percent=0.0, single_kharif_area_percent=crops[0], single_non_kharif_area_percent=0.0, double_cropping_area_percent=crops[1], triple_cropping_area_percent=crops[2])]))
sharp = []
for _ in range(400):
    a = rng.randint(0, 1500); b = rng.randint(0, 1500 - a); crops = (a / 100, b / 100, (1500 - a - b) / 100); sharp.append(one(crops, round(rng.uniform(1, 4000), 2)))
said = 0; own = farmland([b['terrain_lulc_plain'].iloc[0].to_dict() for b in sharp]); assert set(own) == {15}
for b in sharp: now['book'] = Book(**b); said += TEXTS[2] in G['get_terrain_data']('s', 'd', 'b', 'a')[0]
print('   farmland of exactly 15.00 percent in 400 watersheds: advice by the code', said, 'times, by the program', sum(p[2] for p in patterns(1, ADVICE, [[None, None, v, 1] for v in own])))
for crops, area in [((a, b, 0.0), h) for h in (1.0, 10.0, 50.0, 70.0, 100.0) for a, b in ((15.0, 0.0), (7.0, 8.0), (5.0, 10.0), (14.0, 1.0), (7.5, 7.5))]:
    now['book'] = Book(**one(crops, area))
    if TEXTS[2] in G['get_terrain_data']('s', 'd', 'b', 'a')[0]: print('   the smallest of these: single crop', crops[0], 'and double crop', crops[1], 'percent of', area, 'ha: the code gives the advice'); break
now['book'] = Book(**one((9.0, 9.0, 0.0), 100.0, None)); print('   a blank landform and 18 percent farmland: advice by the code', TEXTS[2] in G['get_terrain_data']('s', 'd', 'b', 'a')[0], '| program with `open`', patterns(0, ADVICE, [[None, None, 18, None]])[0][2], '| with `fails`', patterns(1, ADVICE, [[None, None, 18, None]])[0][2])
