"""Whole chains of rule_1.md in rule_1.py beside CoRE Stack's functions at 800ff992, on made-up sheets, and entry 317 on the published layers of Chintamani.
These are tests and no proofs. Run as faults.py."""
import contextlib, io, random
with contextlib.redirect_stdout(io.StringIO()): from faults import *
import rule_1 as R
Q = R.Q; rng = random.Random(1); blank = lambda v, p=.05: nan if rng.random() < p else v
cell = lambda v, unit=1: ('M', 4) if v is None or v != v else R.known(R.R(Q(repr(float(v))) * unit))
def close(x, code, unit, places): return (0 if x[1] == 5 else Q(x[0], unit)) == Q(code) or abs((0 if x[1] == 5 else Q(x[0], unit)) - Q(code)) <= Q(1, 2 * 10**places) + Q(1, unit)
bad = n = 0
for _ in range(400):
    W, Y = rng.randint(1, 8), rng.randint(1, 8); a = [blank(rng.choice((0.0, 100.0, round(rng.uniform(1, 3000), 2)))) for _ in range(W)]; d = [[tuple(blank(rng.choice((0, 1, 2, 3, 4, 5, 6))) for _ in range(3)) for _ in range(Y)] for _ in range(W)]
    area, _, t = drought(d, a); r = R.drought([cell(v, 10**8) for v in a], [[tuple(cell(v) for v in y) for y in w] for w in d], 'skip', 'fails', 5, 'at_least', 'above', 2, 2, 'one')
    n += 1 + Y; bad += not close(r['area'] if r['area'][0] != 'M' else (0, 0), area, 10**8, 6); bad += sum(not close(f if f[0] != 'M' else (0, 0), v, 10**6, 4) for f, v in zip(r['years'], t.values()))
print('317:', n, 'figures, differ', bad)
bad = n = 0
for _ in range(400):
    W, Y = rng.randint(1, 6), rng.randint(5, 9); a = [blank(round(rng.uniform(1, 3000), 2)) for _ in range(W)]; y = []
    for _ in range(W):
        s, z = rng.random() * .7, rng.random() * .7; y.append([(round(w * s, 2), round(w * z, 2), w) for w in (round(rng.choice((0, 1, 1, 1, 1)) * rng.uniform(1, 50), 2) for _ in range(Y))])
        if rng.random() < .3: b = rng.randrange(Y); y[-1][b] = tuple(blank(v, .5) if i < 2 else v for i, v in enumerate(y[-1][b]))
    book.update(croppingIntensity_annual=pd.DataFrame([dict(UID=i, sum_area_in_ha=v, cropping_intensity_2017=1) for i, v in enumerate(a)]), surfaceWaterBodies_annual=pd.DataFrame([dict(UID=i) | {f'{k}_area_in_ha_{2017 + j}': v for j, t in enumerate(w) for k, v in zip(('rabi', 'zaid', 'total', 'kharif'), (*t, 1))} for i, w in enumerate(y)]))
    c = teh['get_fishery_water_potential_data']('S', 'D', 'b')[0]; r = R.fish([cell(v, 10**8) for v in a], [[tuple(cell(v, 10**8) for v in t) for t in w] for w in y], 'skip', 'fails', R.CRIT, 30, 100, 'out')
    n += 1 + W; bad += not close(r['share'] if r['share'][0] != 'M' else (0, 0), c['total_area'], 10**4, 2)
    for i in range(W):
        few = r['trend'][i][1] == 5; bad += round(100 * c['mws_intensity'][i]) != r['score'][i][0] + 33 * few
print('320:', n, 'figures, differ', bad)
bad = n = 0
for _ in range(1500):
    e = [rng.choice((1.0, 1.99, 2.0, 2.01, round(rng.uniform(0, 12), 2))) for _ in range(3)]; h = [blank(rng.choice((3.0, 7.99, 8.0, 8.01, 20.0)), .3) for _ in range(3)]
    c = edu(pd.DataFrame([{'village_id': '1'} | {f'{k}_distance_in_km': v for k, v in zip(('school_primary', 'school_upper_primary', 'school_secondary', 'school_higher_secondary', 'college', 'universities'), e + h)}]))
    r = R.services([[cell(v, 10**6) for v in e + h] + [0] * 17], 'strict', 'skip')[0]; n += 1; bad += (dict(green=1, yellow=2, red=3)[c[0]] if any(v == v for v in h) else ('M')) != r['cls'][0]
print('322, class of schools:', n, 'villages, differ', bad)
bad = n = 0
for _ in range(1500):
    o = round(rng.random(), 2); v = [blank(rng.choice((0, 30, 50, 100, 150))) for _ in range(rng.randint(1, 5))]
    c = vil['get_ecological_climate_resiliance']('S', 'D', 'b', '1', df=pd.DataFrame([dict(village_id='1', agriculture_organic_farming_cat_value=o)]), df_nrega=pd.DataFrame([dict(vill_id='1', vill_name='V') | {f'Plantations_count_{2010 + i}': x for i, x in enumerate(v)}]))
    if any(x != x for x in v): continue
    r = R.works([(None, 0, cell(o, 10**6), v)], 'skip', 'zero')[0]; n += 1; bad += not close(r['composite'], c['composite_score'], 10**6, 9)
print('324, score:', n, 'villages without a blank, differ', bad)

B = Path(__file__).resolve().parents[4] / 'native/build/pipelines/B'; load = lambda f: [x['properties'] for x in json.load(open(B / f))['features']]
C = {p['uid']: next(v for k, v in p.items() if k.startswith('total_cropable_area_ever')) for p in load('crop_intensity.chik_ballapur_chintamani_intensity.json')}; L = load('drought.chik_ballapur_chintamani_drought.json'); ys = range(2017, 2026)
T = [[(p[f'number_of_weeks_in_moderate_drought_{y}'], p[f'number_of_weeks_in_severe_drought_{y}'], p[f'dryspell_length_{y}']) for y in ys] for p in L]; A = [R.R(Q(repr(C[p['uid']])) * 10**8) for p in L]
print('Chintamani,', len(L), 'watersheds,', len(ys), 'years; share of the cropped area in drought, percent')
for later, among in (('above', 'one'), ('at_least', 'one'), ('at_least', 'all'), ('above', 'all')):
    r = R.drought(A, T, 'skip', 'fails', 5, 'at_least', later, 2, 2, among); print(f'{later:9}{among:4}', *[('%.1f' % (v / 10**4)) if not e else 'no answer' for v, e in r['years']], '| matched', sum(f == (1, 0) for f in r['both']), 'at least one', sum(f == (1, 0) for f in r['one']))
