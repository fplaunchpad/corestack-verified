"""299, 301, 317 and 323: native/village_records, section 6 of its rule, beside CoRE Stack. The mark of a drought year in 317 comes from
native/watershed_texts, section 9.
usage: . .tools/kept/scripts/places_env.sh; PYTHONPATH="$PYTHONPATH:FOLDER_OF_PYMANNKENDALL" $PY experiments/coverage/leftovers/run_village_records.py SCRATCH"""
from base import *
import numpy as np, pandas as pd, pymannkendall as mk
from scipy.spatial.distance import jensenshannon

M = -10 ** 12
isna = lambda v: v is None or (isinstance(v, float) and math.isnan(v))
def question(rows, weigh, gaps):
    """Rows of (group, a, x, p), each a place of its own. weigh: 0 equal, 1 by p. gaps: 0 strict, 1 skip."""
    n = len(rows); m = lambda v: M if v is None else v
    return ['6', 1, gaps, weigh, 0, 1, n, *(v for i, r in enumerate(rows) for v in (i + 1, m(r[0]))), 1, n, *(v for i, r in enumerate(rows) for v in (i + 1, m(r[1]), m(r[2]), m(r[3]), M))]
def answers(questions):
    """For each question its groups: sum of a, and mean of x, None where missing, with their reasons and k."""
    out = []
    for a in lines('village_records/village_records', questions):
        a = [int(v) for v in a]; assert a[0] == 0, a[:3]; a = a[1:]; g = {}
        for i in range(0, len(a), 14): r = a[i:i + 14]; g[None if r[0] == M else r[0]] = dict(n=r[2], sum=None if r[5] else r[4], why_sum=r[5], mean=None if r[8] else r[7], why=r[8], k=r[9])
        out.append(g)
    return out
def in_units(v, unit): return None if isna(v) else whole(v, unit)
def same(t, own, code, limit, what):
    """A missing figure here belongs to nan there; numbers within the limit."""
    if own is None or isna(code): t.equal(own is None, isna(code), what)
    else: t.close(own, code, limit, what)

current = {}
book = lambda *a, **k: current['book'].read(*a, **k)
G = pull('dpr/gen_mws_report.py', ['get_terrain_data', 'get_mws_barren_percent', 'get_terrain_and_lulc_data'], pd=pd, np=np, jensenshannon=jensenshannon, DATA_DIR_TEMP='', _get_excel_file=lambda p: current['book'], read_excel_sheet=book)
KINDS = ('shrub_scrubs', 'barren', 'forests', 'single_kharif', 'single_non_kharif', 'double_cropping', 'triple_cropping'); FARM = {'slope': KINDS[3:], 'plain': (KINDS[3], *KINDS[5:])}   # the code leaves single_non_kharif out on plains, #88
FORMS = ('slopy', 'plain', 'ridge', 'valley', 'hill_slope')

def tehsil(rng, k):
    """Made-up sheets of a tehsil with two decimals: some watersheds without slopes, some blanks, sometimes equal areas or an area of 0."""
    split = lambda n: [round((b - a) / 100, 2) for c in [sorted(rng.randint(0, 10_000) for _ in range(n - 1))] for a, b in zip([0] + c, c + [10_000])]
    n = rng.randint(1, 12); gap = k % 4 == 1; blank = lambda v: nan if gap and rng.random() < .04 else v
    ter = [dict({'UID': f'1_{i + 1}', 'area_in_ha': rng.choice((0.0, 500.0)) if k % 11 == 2 and i else round(rng.uniform(1, 4000), 2), 'terrain_description': 'Mostly Plains'}, **{f'{f}_area_percent': v for f, v in zip(FORMS, split(5))}) for i in range(n)]
    def sheet(share):
        r = [dict({'UID': t['UID'], 'area_in_ha': t['area_in_ha']}, **{f'{c}_area_percent': blank(v) for c, v in zip(KINDS, split(8))}) for t in ter if rng.random() < share]
        return pd.DataFrame(r, columns=['UID', 'area_in_ha', *(f'{c}_area_percent' for c in KINDS)])
    return dict(terrain=pd.DataFrame(ter), terrain_lulc_slope=sheet(.6), terrain_lulc_plain=sheet(.9))
HUNDRED = 10 ** 4                                                   # shares in ten-thousandths of a percent, areas in hundredths of a hectare
def farm_sums(sheets):
    """First question for farmland: the shares of the crops of each watershed added up, as the sum of `a` with a group for each watershed."""
    keys, qs = [], []
    for s, b in enumerate(sheets):
        for land in ('slope', 'plain'):
            d = b[f'terrain_lulc_{land}']
            if len(d): keys.append((s, land)); qs.append(question([(i + 1, in_units(r[f'{c}_area_percent'], HUNDRED), None, None) for i, r in enumerate(d.to_dict('records')) for c in FARM[land]], 0, 0))
    return {k: [a[i + 1]['sum'] for i in range(len(a))] for k, a in zip(keys, answers(qs))}
def block_means(sheets, fill=True, gaps=0):
    """Mean over the tehsil of shrubs, barren land, trees and farmland. fill: a watershed without a line counts with 0, as in the code."""
    farm = farm_sums(sheets); keys, qs = [], []
    for s, b in enumerate(sheets):
        area = {r['UID']: in_units(r['area_in_ha'], 100) for r in b['terrain'].to_dict('records')}
        for land in ('slope', 'plain'):
            d = b[f'terrain_lulc_{land}'].to_dict('records')
            for j, c in enumerate((*KINDS[:3], 'farm')):
                x = {r['UID']: farm[s, land][i] if c == 'farm' else in_units(r[f'{c}_area_percent'], HUNDRED) for i, r in enumerate(d)}
                rows = [(1, None, x.get(u, 0), a) for u, a in area.items() if fill or u in x]
                if rows: keys.append((s, land, j)); qs.append(question(rows, 1, gaps))
    return {k: a[1]['mean'] for k, a in zip(keys, answers(qs))}
def code_means(sheets):
    out = {}
    for s, b in enumerate(sheets):
        current['book'] = Book(**b)
        with np.errstate(all='ignore'): r = G['get_terrain_data']('s', 'd', 'b', b['terrain']['UID'].iloc[0])
        assert len(r[6]) == 4, 'the code gave up'
        for land, v in (('slope', r[6]), ('plain', r[8])):
            for j in range(4): out[s, land, j] = float(v[j])
    return out
def compare_299(name, sheets):
    own, code = block_means(sheets), code_means(sheets); t = Tally(f'   {name}, percent')
    for k in code: same(t, None if own[k] is None else own[k] / HUNDRED, code[k], 5.01e-5, k)
    t.say(); return own, code
print('299, mean land use of the slopes and plains of a tehsil: 4 classes on 2 kinds of land')
rng = random.Random(299); sheets = [tehsil(rng, k) for k in range(220)]
own, code = compare_299('220 made-up tehsils', sheets); print('      missing here and nan there:', sum(v is None for v in own.values()))
bad = Tally('   control: areas of the first two watersheds exchanged'); some = [i for i, b in enumerate(sheets) if len(b['terrain']) > 2][:60]
turned = []
for i in some: b = dict(sheets[i]); d = b['terrain'].copy(); d.loc[[0, 1], 'area_in_ha'] = d.loc[[1, 0], 'area_in_ha'].values; b['terrain'] = d; turned.append(b)
for (s, l, j), v in block_means(turned).items(): same(bad, None if v is None else v / HUNDRED, code[some[s], l, j], 5.01e-5, (s, l, j))
bad.say()
P = published(['terrain']); own, code = compare_299('Chintamani, 114 watersheds', [P])
only = block_means([P], fill=False)
print('   Chintamani: shrubs, barren, trees, farmland of the slopes: code', [round(code[0, 'slope', j], 2) for j in range(4)], '| only the watersheds that have slopes', [round(only[0, 'slope', j] / HUNDRED, 2) for j in range(4)])
k = next(i for i, b in enumerate(sheets) if len(b['terrain']) > 3 and b['terrain_lulc_plain'].isna().any().any()); a, b = block_means([sheets[k]], gaps=1), code_means([sheets[k]])
print('   one blank share: code', [round(b[0, 'plain', j], 2) for j in range(4)], '| strict', [block_means([sheets[k]])[0, 'plain', j] for j in range(4)], '| skip', [a[0, 'plain', j] / HUNDRED for j in range(4)])

print('301, barren share of a whole watershed: five places, one for each landform, weights their shares')
def barren(b, form=lambda f: f):
    look = {l: {r['UID']: r['barren_area_percent'] for r in b[f'terrain_lulc_{l}'].to_dict('records')} for l in ('slope', 'plain')}; rows, uids = [], []
    for i, r in enumerate(b['terrain'].to_dict('records')):
        uids.append(r['UID'])
        for f in FORMS: rows.append((i + 1, None, in_units(look[{'slopy': 'slope', 'plain': 'plain'}[f]].get(r['UID'], 0.0), HUNDRED) if f in ('slopy', 'plain') else 0, in_units(r[f'{form(f)}_area_percent'], HUNDRED)))
    a = answers([question(rows, 1, 0)])[0]; return {u: a[i + 1]['mean'] for i, u in enumerate(uids)}
def compare_301(name, sheets, limit, **k):
    t = Tally(f'   {name}, percent; the code gives two decimals')
    for s, b in enumerate(sheets):
        current['book'] = Book(**b)
        for u, v in barren(b, **k).items(): same(t, None if v is None else v / HUNDRED, G['get_mws_barren_percent']('s', 'd', 'b', u), limit, (s, u))
    t.say()
compare_301('220 made-up tehsils', sheets, .005051); compare_301('Chintamani, 114 watersheds', [P], .02)
off = [round(sum(r[f'{f}_area_percent'] for f in FORMS), 2) for r in P['terrain'].to_dict('records')]; print('      the five landforms of a watershed add up to', min(off), 'to', max(off), 'percent in the sheet')
compare_301('control: weights of slopes and plains exchanged', sheets[:60], .005051, form=lambda f: {'slopy': 'plain', 'plain': 'slopy'}.get(f, f))
CLASSES = dict(trees=('forests',), crops=KINDS[3:], shrubs=('shrub_scrubs',), barren=('barren',))
def compare_later(name, sheets):
    """The later summary of the code adds the shares of slopes and plains without weights: the sum of `a`, one group for each class of a watershed. A blank is left out, as in the code."""
    t, none, qs, where, top = Tally(f'   {name}: the later summary, a sum without weights, percent; the code gives two decimals'), 0, [], [], 0
    for b in sheets:
        current['book'] = Book(**b); look = {l: {r['UID']: r for r in b[f'terrain_lulc_{l}'].to_dict('records')} for l in ('slope', 'plain')}; rows, wanted = [], []
        for u in b['terrain']['UID']:
            w = G['get_terrain_and_lulc_data']('s', 'd', 'b', u); top = max(top, sum(w[f'tree_map_{c}'] for c in CLASSES))
            for c, ks in CLASSES.items(): wanted.append(w[f'tree_map_{c}']); rows += [(len(wanted), in_units(look[l][u][f'{k}_area_percent'], HUNDRED), None, None) if u in look[l] else (len(wanted), None, None, None) for l in ('slope', 'plain') for k in ks]
        qs.append(question(rows, 0, 1)); where.append(wanted)
    for a, wanted in zip(answers(qs), where):
        for i, w in enumerate(wanted):
            v = a[i + 1]['sum']; none += v is None; t.close((v or 0) / HUNDRED, w, .005051)
    t.say(); print('      nothing known, missing here and 0 in the code:', none, '; the four classes add up to at most', round(top, 2), 'percent')
compare_later('220 made-up tehsils', sheets); compare_later('Chintamani', [P])

print('317, area of the matched watersheds, and incidence of drought in each year')
D = pull('dpr/gen_tehsil_report.py', ['get_agri_water_drought_data', 'get_fishery_water_potential_data'], pd=pd, mk=mk, DATA_DIR_TEMP='', read_sheet=book)
def drought_marks(pairs):
    """1 for a year with more than 5 weeks of moderate and severe drought, 0 for another, None when a number is missing: section 9 of native/watershed_texts, one year in a question."""
    c = lambda v: ('M', 4) if isna(v) else (whole(v, 1), 0); out = []
    for a in lines('watershed_texts/watershed_texts', [[9, 5, 1, 1, 0, 0, 0, 1, *c(m), *c(s), 0, 0, 0, 0] for m, s in pairs]): assert a[0] == '0', a; out.append(None if a[1] == '1' else int(a[2]))
    return out
def made_317(rng, k):
    n, Y = rng.randint(1, 12) if k else 0, range(2017, 2017 + rng.randint(1, 8)); gap = k % 3 == 1; b = lambda v: nan if gap and rng.random() < .06 else v; uid = [f'1_{i}' for i in range(n)]
    a = pd.DataFrame([dict(UID=u, sum_area_in_ha=b(rng.choice((0.0, 100.0, round(rng.uniform(1, 3000), 2))))) for u in uid], columns=['UID', 'sum_area_in_ha'])
    names = [f'{p}_{y}' for p in ('Moderate_in_weeks', 'Severe_in_weeks', 'drysp_unit_4_weeks') for y in Y]
    return dict(croppingIntensity_annual=a, croppingDrought_kharif=pd.DataFrame([dict({'UID': u}, **{c: b(rng.choice((0, 1, 2, 3, 3, 4, 5, 6))) for c in names}) for u in uid if rng.random() < .95 or not k % 2], columns=['UID', *names]))
def compare_317(name, books, exact=whole):
    code, qs, where, marks = [], [], [], []
    for b in books: current['book'] = Book(**b); r, line = D['get_agri_water_drought_data']('s', 'd', 'b'); code.append((r, line)); d = b['croppingDrought_kharif'].to_dict('records'); marks += [(w[f'Moderate_in_weeks_{y}'], w[f'Severe_in_weeks_{y}']) for y in line for w in d]
    marks = iter(drought_marks(marks))
    for s, (b, (r, line)) in enumerate(zip(books, code)):
        flags, some = r['mws_pattern'], r['mws_intensity']; area = {w['UID']: in_units(w['sum_area_in_ha'], 100) for w in b['croppingIntensity_annual'].to_dict('records')}; d = b['croppingDrought_kharif'].to_dict('records')
        if area: where.append((s, 'area')); qs.append(question([(1 if flags[u] else 2, v, None, None) for u, v in area.items()], 0, 1)); where.append((s, 'share')); qs.append(question([(1, None, 10 ** 6 * flags[u], v) for u, v in area.items()], 1, 1))
        for y in line:
            rows = [(1 if some.get(w['UID'], 0) > 0 else None, None, None if m is None else 10 ** 6 * m, area.get(w['UID'])) for w in d for m in [next(marks)]]
            if rows: where.append((s, y)); qs.append(question(rows, 1, 1))
    A, I, none = Tally(f'   {name}: matched area, ha'), Tally(f'   {name}: incidence by year; the code gives four decimals'), 0
    for (s, what), a in zip(where, answers(qs)):
        r, line = code[s]
        if what == 'area': A.close((a.get(1, {}).get('sum') or 0) / 100, r['total_area'], 1e-6, s); A.close(sum(g['sum'] or 0 for g in a.values()) / 100, r['total_all_area'], 1e-6, s)
        elif what == 'share':
            if a[1]['mean'] is not None: A.close(a[1]['mean'] / 1e6, r['total_area'] / r['total_all_area'], 5.1e-7, s)
        else:
            v = a.get(1, {}).get('mean')
            if v is None: none += 1; I.equal(line[what], 0.0, (s, what))
            else: I.close(v / 1e6, line[what], 5.06e-5, (s, what))
    A.say(); I.say(); print('      years without an answer here, 0.0 in the code:', none); return qs, where, code
rng = random.Random(317); compare_317('220 made-up tehsils', [made_317(rng, k) for k in range(220)])
C = published(['crops']); C['croppingDrought_kharif'] = C['croppingDrought_kharif'].apply(lambda c: c if c.name == 'UID' else pd.to_numeric(c, errors='coerce'))
qs, where, code = compare_317('Chintamani, 114 watersheds', [C]); i = next(i for i, w in enumerate(where) if w[1] not in ('area', 'share') and 0 < code[0][1][w[1]] < 1); q = list(qs[i]); print('   control: one year of Chintamani by the program', answers([q])[0][1]['mean'], 'and with the weights left out', answers([[*q[:3], 0, *q[4:]]])[0][1]['mean'], 'by the code', code[0][1][where[i][1]])
F = Tally('   the second place in the code, good for fish: matched area in percent; the code gives two decimals')
def made_fish(rng, k):
    n, Y = rng.randint(1, 10), range(2017, 2025); uid = [f'1_{i}' for i in range(n)]; b = lambda v: nan if k % 3 == 1 and rng.random() < .05 else v
    return dict(croppingIntensity_annual=pd.DataFrame([dict(UID=u, sum_area_in_ha=b(round(rng.uniform(0, 3000), 2)), cropping_intensity_1=1) for u in uid]), surfaceWaterBodies_annual=pd.DataFrame([dict({'UID': u}, **{f'{p}_area_in_ha_{y}': b(round(rng.uniform(0, 5) if p == 'total' else rng.uniform(0, 3), 2)) for p in ('total', 'kharif', 'rabi', 'zaid') for y in Y}) for u in uid]))
fish = [made_fish(rng, k) for k in range(220)] + [C]; qs, code = [], []
for b in fish: current['book'] = Book(**b); r = D['get_fishery_water_potential_data']('s', 'd', 'b')[0]; code.append(r); qs.append(question([(1, None, 10 ** 6 * r['mws_pattern'][w['UID']], in_units(w['sum_area_in_ha'], 100)) for w in b['croppingIntensity_annual'].to_dict('records')], 1, 1))
for k, (a, r) in enumerate(zip(answers(qs), code)):
    if a[1]['mean'] is None: F.equal(r['total_area'], 0.0, k)
    else: F.close(a[1]['mean'] / 1e4, r['total_area'], .005051, k)
F.say()

print('323, scores of the sections of a village, and their mean over the villages')
W = pull('dpr/gen_village_report.py', None, pd=pd, DATA_DIR_TEMP='')
W.update(pull('dpr/gen_village_report.py', ['BASIC_INFRA_RAW_PARAMS', 'SECTION_RAW_PARAMS']))
SECTIONS = {'get_basic_infrastructure': ('road_connectivity', 'energy_access', 'housing_quality'), 'get_health_and_wash': ('maternal_child_health', 'water_sanitation'), 'get_education_institutions': None, 'get_financial_inclusion': ('financial_inclusion',), 'get_welfare_inclusion': ('social_protection',),
            'get_community_institutes': ('institutionalization', 'civic_infrastructure'), 'get_livelihood_diversification': tuple(f'livelihoods_{x}' for x in ('employment', 'forest_resources', 'alternative_farming', 'fisheries', 'cottage_traditional_industry')),
            'get_livestock_management': ('livestock_veterinary', 'livelihoods_common_resources'), 'get_agri_support_service': ('agriculture_land_cultivation', 'agriculture_irrigation_watershed', 'agriculture_support_services', 'agricultural_markets'), 'get_ecological_climate_resiliance': ('agriculture_organic_farming', None)}
used = {c[:-10] for c in __import__('re').findall(r'\w+_cat_value', source('dpr/gen_village_report.py'))}; print('   topics here that the code does not name:', {t for v in SECTIONS.values() if v for t in v if t} - used)
MILLION = 10 ** 6
def made_323(rng, k):
    """Villages with a score of two decimals for each topic; blanks in one of three tehsils; a topic that has no column in one of five."""
    n = rng.randint(1, 5) if k else 0; topics = [t for v in SECTIONS.values() if v for t in v if t]; gone = rng.choice(topics) if k % 5 == 1 else None; ids = [str(100 + i) for i in range(n)]
    v = lambda: nan if k % 3 == 1 and rng.random() < .03 else rng.choice((0.0, 0.33, 0.5, 0.66, 1.0, round(rng.random(), 2)))
    a = pd.DataFrame([dict({'village_id': i}, **{f'{t}_cat_value': v() for t in topics if t != gone}) for i in ids], columns=['village_id', *(f'{t}_cat_value' for t in topics if t != gone)])
    f = pd.DataFrame([dict({'village_id': i}, **{f'{c}_distance_in_km': rng.choice((0.5, 1.5, 2.5, 7.0, 9.0)) for c in ('school_primary', 'school_upper_primary', 'school_secondary', 'college')}) for i in ids if rng.random() < .9], columns=['village_id', *(f'{c}_distance_in_km' for c in ('school_primary', 'school_upper_primary', 'school_secondary', 'college'))])
    w = pd.DataFrame([dict(vill_id=i, roads_count_2020=rng.choice((0, 99, 100, 299, 300))) for i in ids if rng.random() < .8], columns=['vill_id', 'roads_count_2020'])
    return a, f, w
one, many, short, empty = Tally('   score of a section of a village'), Tally('   mean over the villages, from the scores of the first answer; the code gives four decimals'), Tally('   the same in one question from the topics, with `strict`'), Tally('   no village: 0.33 in the code, no group here')
def cells(t, a, i, score): return score if t is None else 0.0 if f'{t}_cat_value' not in a.columns else float(a.loc[a['village_id'] == i, f'{t}_cat_value'].iloc[0])   # a topic without a column is given as 0, as in the code
rng = random.Random(323); firsts, seconds, thirds, meta1, meta2, meta3, lost = [], [], [], [], [], [], 0
for k in range(220):
    a, f, w = made_323(rng, k); frames = lambda: dict(df=a.copy(), df_facilities=f.copy(), df_nrega=w.copy()); block = W['get_block_development_data']('s', 'd', 'b', **frames()); assert len(block) == 10
    if not len(a):
        for b in block: empty.equal(b, 0.33)
        continue
    for j, (fn, topics) in enumerate(SECTIONS.items()):
        rows, codes = [], []
        for g, i in enumerate(a['village_id']):
            arg = dict(df=a.copy()); arg.update(dict(df_facilities=f.copy()) if fn in ('get_health_and_wash', 'get_financial_inclusion', 'get_welfare_inclusion', 'get_livestock_management', 'get_agri_support_service') else {}); arg.update(dict(df_nrega=w.copy()) if 'ecolog' in fn else {})
            if topics is None: r = W[fn]('s', 'd', 'b', i, df_facilities=f.copy()); codes.append(r[3] if len(r) >= 4 else .33); rows.append((g + 1, None, in_units(codes[-1], MILLION), None)); continue
            r = W[fn]('s', 'd', 'b', i, **arg)
            if not r: assert 'financial' in fn and i not in set(f['village_id']); lost += 1; codes.append(0.0); rows.append((g + 1, None, 0, None)); continue    # no line of distances: the code gives 0 whatever the score is, #659
            codes.append(r['composite_score'])
            score = {'red': .33, 'yellow': .66, 'green': 1.0}[r['colors'][1]] if None in topics else None                 # the score of the works is taken from the code
            rows += [(g + 1, None, in_units(cells(t, a, i, score), MILLION), None) for t in topics]
        firsts.append(question(rows, 0, 0)); meta1.append((k, j, codes, block[j]))
        if len({sum(r[0] == g for r in rows) for g in {r[0] for r in rows}}) == 1: thirds.append(question([(1, *r[1:]) for r in rows], 0, 0)); meta3.append((k, j, block[j]))    # each village with as many topics
A = answers(firsts)
for (k, j, codes, b), g in zip(meta1, A):
    for i, c in enumerate(codes): same(one, None if g[i + 1]['mean'] is None else g[i + 1]['mean'] / MILLION, c, 5.1e-7, (k, j, i))
    seconds.append(question([(1, None, g[i + 1]['mean'], None) for i in range(len(codes))], 0, 0)); meta2.append((k, j, b))
for (k, j, b), g in zip(meta2, answers(seconds)): same(many, None if g[1]['mean'] is None else g[1]['mean'] / MILLION, b, 5.11e-5, (k, j))
for (k, j, b), g in zip(meta3, answers(thirds)): same(short, None if g[1]['mean'] is None else g[1]['mean'] / MILLION, b, 5.06e-5, (k, j))
for x in (one, many, short, empty): x.say()
print('      villages without a line of distances, whose finance score is 0 in the code (#659), given to the program as 0:', lost)
c = Tally('   control: the first topic of each question left out')
def without(q): q = list(q); n = q[6]; i = 7 + 2 * n + 2; q[i + 2] = M; q[2] = 1; return q
for (k, j, codes, b), g in zip(meta1, answers([without(q) for q in firsts])): same(c, None if g[1]['mean'] is None else g[1]['mean'] / MILLION, codes[0], 5.1e-7, (k, j))
c.say(); print('   topics 0.5, blank, 0.12: strict', answers([question([(1, None, x, None) for x in (500_000, None, 120_000)], 0, 0)])[0][1]['mean'], '| skip', answers([question([(1, None, x, None) for x in (500_000, None, 120_000)], 0, 1)])[0][1]['mean'], '| blank given as 0', answers([question([(1, None, x, None) for x in (500_000, 0, 120_000)], 0, 0)])[0][1]['mean'])
