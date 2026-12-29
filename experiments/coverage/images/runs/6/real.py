"""What the figures of rule 6 and rule 7 say at single real pixels of six places in India. Counts dates, windows and seasons at one pixel of each place, and is no estimate for India. Asks nothing: real_get.py has the images."""
import json, pathlib, sys, datetime, statistics as st, math
sys.dont_write_bytecode = True
HERE = pathlib.Path(__file__).resolve().parent; import rule as r; from rule import M, F
got = json.loads((HERE / 'found.json').read_text()); old = json.loads((HERE.parent / '5/found.json').read_text()); PLACES = ['dry west', 'Chintamani', 'Western Ghats', 'Bundelkhand', 'Bastar', 'Punjab']
day = lambda y, m, d: (datetime.date(y, m, d) - datetime.date(1970, 1, 1)).days; f = lambda v, n=3: 'none' if v is M else f'{v:.{n}f}'
print('1. Filled NDVI, 1 July 2022 to 30 June 2023, 23 dates 16 days apart. `all`: every image, as the code. `clear`: only images whose Fmask is clear')
for k in PLACES:
    im = [(int(x[0]), round(x[2] * 10**4), round(x[1] * 10**4), int(x[3])) for x in old[f'hls l30, {k}']['answer'] if None not in x] + [(int(x[0]), round(x[2] * 10**4), round(x[1] * 10**4), int(x[4])) for x in old[f'hls s30, {k}']['answer'] if None not in x]
    mod = [(int(t), v if v is M else int(v), q if q is M else int(q)) for t, v, q in got[f'mod13, {k}']['answer']]
    for name, use in (('all', im), ('clear', [i for i in im if not i[3] & 14])):
        im_ = [i[:3] for i in use]; out, info = r.fill(day(2022, 7, 1), day(2023, 6, 30), 16, 16, 'whole', im_, mod); way = [o[1] for o in out]
        # leave one date out: what the line of the others gives for it
        err = []
        own = [(j, o[0]) for j, o in enumerate(out) if o[1] == 0]
        for j, v in own:
            d = day(2022, 7, 1) + 16 * j; o2, _ = r.fill(day(2022, 7, 1), day(2023, 6, 30), 16, 16, 'whole', [i for i in im_ if not d * 86400000 <= i[0] < (d + 16) * 86400000], mod)
            if o2[j][1] == 1: err.append(abs(o2[j][0] - v) / 1e6)
        print(f'   {k:14} {name:5} own {way.count(0):2}, filled {way.count(1):2}, none {way.count(2) + way.count(3)}; pairs {info[0]:2}, slope {info[2]}, R2 {f(info[3] and info[3] / 1e6, 2)}; a date left out: {len(err)} dates, middle distance {f(st.median(err) if err else M)}, largest {f(max(err) if err else M)}')

print('2. VCI of one pixel, windows from 25 June, 9 July and 23 July for 28 days, each season against 2000 up to itself, seasons 2010 to 2024: 45 at each place')
band = lambda x: tuple(M if v is None else int(v) for v in x[1:])
KEEP = dict(inside=4, limits=(0, 16000), least=1, how='nearest', scale=(1, 1))
runs = {'local': {}, 'mean': {'figure': 'mean'}, 'green': {'water': 'green'}, 'clouds': {'clouds': 'all'}, 'own clouds': {'past_clouds': 'leave'}, 'earth engine': dict(inside='start', figure='mean', water='green', clouds='all', zero='zero', flat='zero', one='none', gone='zero', limits=(0, 32767))}
level = lambda v: M if v is M else 0 if v < 40 else 1 if v < 60 else 2
print('   middle VCI, and in how many windows the level (below 40, below 60, above) is another one than with `local`')
sums = {n: [0, 0, 0] for n in runs}; grow = [0, 0, 0]
for k in PLACES:
    a = got[f'mod09, {k}']['answer']; days = [int(x[0]) // 86400000 for x in a]; px = [[(b[0], b[1], b[3], b[4]) for b in map(band, a)]]; gr = [[(b[0], b[1], b[2], b[4]) for b in map(band, a)]]; res = {n: [] for n in runs}; cloud = 0
    for start in ((6, 25), (7, 9), (7, 23)):
        for season in range(2010, 2025):
            y = [(day(s, *start), day(s, *start) + 28) for s in range(2000, season + 1)]
            for n, o in runs.items():
                q = {**KEEP, **o}; yy = [(a_, b_ + 1) for a_, b_ in y] if n == 'earth engine' else y
                v = r.green_score(days, gr if q.get('water') == 'green' else px, [1], yy, **q); res[n].append(v[0]); cloud += n == 'local' and v[3] > 0
            late = r.green_score(days, px, [1], [(day(s, *start), day(s, *start) + 28) for s in list(range(2000, season)) + list(range(season + 1, 2025)) + [season]], **KEEP)[0]
            e = res['local'][-1]; grow[0] += e is not M; grow[1] += e != late; grow[2] += level(e) != level(late)
    print(f'   {k:14} seasons without a clear image {cloud:2} of 45;', '; '.join(f'{n} {f(st.median([v for v in w if v is not M]) if any(v is not M for v in w) else M, 0)}' + ('' if n == 'local' else f' ({sum(level(x) != level(z) for x, z in zip(w, res["local"]))})') for n, w in res.items()))
    print('      windows without a VCI', {n: w.count(M) for n, w in res.items() if w.count(M)})
    for n in runs: sums[n][0] += sum(level(x) != level(z) for x, z in zip(res[n], res['local'])); sums[n][1] += sum(v is not M and v < 40 for v in res[n])
print('   all 270 windows: another level', {n: v[0] for n, v in sums.items()}, 'below 40', {n: v[1] for n, v in sums.items()})
print(f'   with the years up to 2024 in the range in place of those up to the season: of {grow[0]} windows {grow[1]} have another VCI in whole percent, {grow[2]} another level')

print('3. SPI of one cell of the rain, 3 to 30 July, seasons 2001 to 2024 against 1981 up to the year before')
tot = [0] * 6
for k in PLACES:
    a = got[f'chirps, {k}']['answer']; im = [(int(t) // 86400000, [M if v is None else round(v * 1000)]) for t, v in a]; rows = []
    have = {d for d, _ in im}; w = lambda y: (day(y, 7, 3), day(y, 7, 31)); by = dict((d, v[0]) for d, v in im)
    for s in range(2001, 2025):
        past = [w(y) for y in range(1981, s)]; g = r.rain_score(im, [1], w(s), past); z = r.rain_score(im, [1], w(s), past, 'deviation'); h = r.rain_score(im, [1], w(s), past[-20:]); rows.append((s, g[0], z[0], h[0], g[2]))
    low = lambda i: [x[0] for x in rows if x[i] is not M and x[i] < -150]; ok = [x for x in rows if M not in x[1:4]]
    print(f'   {k:14} below -1.5 with gamma {low(1)}, with deviation {low(2)}, gamma against the last 20 years only {low(3)}; largest distance gamma to deviation {max(abs(x[1] - x[2]) for x in ok) / 100}, to 20 years {max(abs(x[1] - x[3]) for x in ok) / 100}; least and most rain of a past window {min(sum(by[d] for d in range(*w(y))) for y in range(1981, 2024)) / 1000:.0f} and {max(sum(by[d] for d in range(*w(y))) for y in range(1981, 2024)) / 1000:.0f} mm')
