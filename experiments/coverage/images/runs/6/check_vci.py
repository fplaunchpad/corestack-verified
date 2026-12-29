"""Entry 62, local: the functions of local/vegetation.py on made-up images against rule 7, and what their two roundings on the way change; sizes and times of the exact fractions."""
import random, sys, time
sys.dont_write_bytecode = True
import numpy as np
import project6, rule as r
from rule import M, F
w = {'np': np, 'REFLECTANCE_NODATA': -28672, 'STATE_NODATA': 65535}
project6.functions('computing/drought/local/vegetation.py', ['clear_mask', 'normalized_difference', 'window_max', 'vci'], w); project6.functions('computing/drought/local/store.py', ['to_int16'], w | {'INT16_NODATA': -32768}); st = {'np': np, 'INT16_NODATA': -32768}; project6.functions('computing/drought/local/store.py', ['to_int16'], st)
rng = random.Random(62); Y, K, P = 24, 4, 1500; ok = far = step = levels = 0; worst = [0, 0]
def image(): return (rng.randint(100, 5000), rng.randint(100, 6000), rng.randint(100, 5000), rng.choice([0, 0, 8, 1, 2, 3, 4, 1024, 65535]))
for p in range(P):
    im = [[image() if rng.random() > .1 else (-28672,) * 3 + (65535,) for _ in range(K)] for _ in range(Y)]
    a = [[[np.array([i[c]]) for i in y] for y in im] for c in range(4)]
    best = [[w['window_max']([w['normalized_difference'](a[1][y][k], a[b][y][k]) for k in range(K)], [w['clear_mask'](a[3][y][k]) for k in range(K)])[0] for y in range(Y)] for b in (0, 2)]
    raw = [w['vci'](np.array(v[-1], float), np.array(v, float)) for v in best]; g = np.fmin(*raw)[0]
    r4 = [np.array([st['to_int16'](x, 10000) for x in v], float) for v in best]; r4 = [np.where(v == -32768, np.nan, v) for v in r4]; g4 = np.fmin(*[w['vci'](v[-1], v) for v in r4])[0]
    days = [40 * y + 8 * k for y in range(Y) for k in range(K)]
    e = r.green_score(days, [[i for y in im for i in y]], [1], [(40 * y, 40 * y + 32) for y in range(Y)], 4, 'swir', least=1, how='nearest', scale=(10**6, 1), limits=(0, 32767))[0]
    if e is M: ok += np.isnan(g); continue
    worst = [max(worst[0], abs(g - e / 1e6)), max(worst[1], abs(g4 - e / 1e6))]; step += st['to_int16'](np.array([g4]))[0] != r.nearest(F(e, 10**6))
print(f'{P} made-up pixels, {Y} years with {K} images: largest distance in percent {worst[0]:.1e} without rounding, {worst[1]:.3f} when the indices are first rounded to 1/10,000 as the code does; the whole percent is another one in {step}')
t = time.time(); days = [8 * k for k in range(1000)]; px = [[(rng.randint(1, 16000), rng.randint(1, 16000), rng.randint(1, 16000), 0) for _ in days] for _ in range(200)]
r.green_score(days, px, [rng.randint(1, 10**9) for _ in px], [(40 * y, 40 * y + 40) for y in range(200)], figure='mean', clouds='all'); print('200 pixels, 1000 images, means of 5 images, seconds', round(time.time() - t, 1))
t = time.time(); D = 86400000; r.fill(0, 399 * 16, 16, 16, 'whole', [(rng.randrange(400 * 16 * D), rng.randint(1, 10**15), rng.randint(1, 10**15)) for _ in range(1000)], [(16 * k * D, rng.randint(-10**9, 10**9), 0) for k in range(400)]); print('a series of 400 dates with the largest numbers, seconds', round(time.time() - t, 1))
import json
got = json.loads((project6.HERE / 'found.json').read_text()); import datetime
s = []
for k in got:
    if k.startswith('chirps'):
        by = {}
        for t_, v in got[k]['answer']: d = datetime.date(1970, 1, 1) + datetime.timedelta(int(t_) // D); by[d.year] = by.get(d.year, 0) + round(v * 1000) * (3 <= d.day <= 30 and d.month == 7)
        s.append(float(r.shape([v for y, v in by.items() if y < 2024 and v])[0]))
print('shapes of the six places, July:', [round(v, 2) for v in s])
