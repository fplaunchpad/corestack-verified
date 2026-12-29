"""Entries 82 and 228: Get_LS_16Day_NDVI_TimeSeries and Combine_LS_Modis of the three files on Earth Engine, on 60 made-up pixels, against rule 6. Rows of cells: a cell is a pixel."""
from made6 import *
import random
import rule as r
from rule import M
begin(); rng = random.Random(82); n = 60; START = 19174; END = START + 12 * 16 - 3          # 1 July 2022; 12 dates
times = sorted(rng.randrange(START * DAY, END * DAY) for _ in range(30)); mod = [(START - 13 + 16 * k) * DAY for k in range(14)]; mod.insert(5, mod[4] + 4 * DAY); mod.sort()
own = [[M if rng.random() < .55 else (rng.randint(500, 5000), rng.randint(200, 3000)) for _ in range(n)] for _ in times]
other = [[(M if rng.random() < .05 else rng.randint(1000, 9000), rng.choice([0, 0, 0, 1, 1, 2, 3, M])) for _ in range(n)] for _ in mod]
for i in range(len(times)):
    own[i][0] = M                                            # no value of its own at all
    if i != 7: own[i][1] = M                                 # one value of its own
    if i % 9: own[i][2] = M
own[7][1] = (3000, 1000)
for i in range(len(mod)):
    other[i][3] = (3000, 0); other[i][4] = (M, 0); other[i][5] = (M, M); q = other[i][1][1]; other[i][1] = (4000 + 50 * i, 0); other[i][0] = (4000 + 50 * i, i % 3)
ee_own = lambda: ee.ImageCollection([row([M if c is M else c[0] for c in v], 'NIR').addBands(row([M if c is M else c[1] for c in v], 'RED')).normalizedDifference(['NIR', 'RED']).rename('NDVI').float().set('system:time_start', t) for v, t in zip(own, times)])
table = lambda: {'MODIS/061/MOD13Q1': ee.ImageCollection([row([c[0] for c in v], 'NDVI', 'Int16').addBands(row([c[1] for c in v], 'SummaryQA', 'Int16')).set('system:time_start', t) for v, t in zip(other, mod)])}
roi = ee.Geometry.Rectangle([76.9, 13.4, 80, 13.6], None, False); text = lambda d: str(__import__('datetime').date(1970, 1, 1) + __import__('datetime').timedelta(d)); dates = 12
for f, extra in (('computing/misc/hls_interpolated_ndvi.py', [16]), ('computing/lulc/utils/cropping_frequency.py', []), ('computing/plantation/utils/harmonized_ndvi.py', [])):
    m = code(f, table()); names = [f'{a}{k}' for k in range(dates) for a in 'vw']
    def make():
        s = m.Get_LS_16Day_NDVI_TimeSeries(text(START), text(END), ee_own(), roi, *extra); g = m.Combine_LS_Modis(s, roi).toList(50)
        return ee.Image.cat([ee.Image(g.get(k)).toDouble().unmask(-9999).rename([f'v{k}', f'w{k}']) for k in range(dates)])
    got = ask_row('82, two of MODIS in a window ' + f.split('/')[-1], make, n, names)
    if isinstance(got, str): print(f, got); continue
    diff, holes, seen, worst = [], [], {}, 0
    for i in range(n):
        want, info = r.fill(START, END, 16, 16, 'whole', [(t, *(v[i] or (M, M))) for v, t in zip(own, times)], [(t, *v[i]) for v, t in zip(other, mod)])
        for k, w in enumerate(want):
            v, g = got[2 * k][i], got[2 * k + 1][i]; seen[(w[1], w[2])] = seen.get((w[1], w[2]), 0) + 1
            if w[0] is M: holes.append((w[1], v, round(g, 3)))
            else:
                worst = max(worst, abs(v * 1e6 - w[0]))
                if abs(v * 1e6 - w[0]) > 1 or abs(g * 10 - w[2]) > 1e-6: diff.append((i, k, v, g, w))
    print(f.split('/')[-1], f'{n} pixels, {n * dates} dates, by way and mark {seen}; different {len(diff)} {diff[:3]}; largest distance {worst:.2f} millionths; where the rule has no answer the code gives', {h: holes.count(h) for h in sorted(set(holes), key=str)})
print('requests', total())
