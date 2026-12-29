"""Made-up maps, images, rain and outlines through the whole way: test.py [CASES] [PROCESSES] [PROGRAM].

What has to come out is worked out by the second programs of the stages, one after the other: the cropland by native/cropland/second.py,
the pixels and rain cells by ../season/second.py, the ground areas by native/ground/test.py with 60 digits, the onset by native/onset/second.py,
the indices by native/indices/second.py, crops, classes, runoff and balance by native/join/second.py, and which
classes are certain by `sure` here. Half of the cases are spoilt, and have to be refused for the reason given. Two more have one record of images
and other maps.
Fails when an answer differs, or when an outcome or a reason does not occur."""
import collections, math, random, tempfile, time; from concurrent.futures import ProcessPoolExecutor; from fractions import Fraction as F
import numpy as np; from data import *
sys.path.insert(0, str(NATIVE / 'join'))
T = load('season_test', here.parent / 'season/test.py'); P = T.P; C = load('cropland_second', NATIVE / 'cropland/second.py')
cropland_data = load('cropland_data', NATIVE / 'cropland/data.py'); O = load('onset_second', NATIVE / 'onset/second.py')
ground = load('ground_test', NATIVE / 'ground/test.py'); B = load('whole_test', here.parent / 'whole/test.py'); BINS = B.BINS; UNIT = 10**15
def world(rnd, g):
    """A place of up to 5 km south of 49 degrees north. `g` is a source of random numbers of numpy."""
    dx, dy = F(rnd.randint(20, 60), 2**14), F(rnd.randint(20, 60), 2**14); w, h = rnd.randint(5, 20), rnd.randint(5, 20)
    if rnd.random() < .06: dx = dy = F(rnd.randint(75, 100), 2**14); w, h = rnd.randint(3, 6), rnd.randint(3, 6)      # some have more than 2 * 10^9 cm2
    west, north = F(rnd.randint(-179 * 2**14, 178 * 2**14), 2**14), F(rnd.randint(-60 * 2**14, 49 * 2**14), 2**14); n = rnd.choice([8, 9, 12, 16])
    if rnd.random() < .03: north = F(4977, 100) // F(1, 2**14) * F(1, 2**14)      # the 10 rows of rain that the boxes need are not there
    fine = rnd.choice([2, 8]); over = 1 if rnd.random() < .1 else 0
    def corner(): return west + F(rnd.randint(-over * fine, (w + over) * fine), fine) * dx, north - F(rnd.randint(-over * fine, (h + over) * fine), fine) * dy
    outline = [[[corner() for _ in range(rnd.randint(3, 7))] for _ in range(rnd.choice([1, 1, 2]))] for _ in range(rnd.choice([1, 1, 2]))]
    # Images of 300 m to 1 km, oblong in a third of the places, that hold the maps, with up to two pixels more on each side.
    half = rnd.randrange(150 * UNIT, 500 * UNIT); tall = rnd.choice([half, half, rnd.randrange(150 * UNIT, 500 * UNIT)]); flats = [P.flat(west + a * dx, north - b * dy) for a in (-1, w + 1) for b in (-1, h + 1)]
    row, col = rnd.randint(-900, 900), rnd.randint(-900, 900); xs, ys = [x for x, _ in flats], [y for _, y in flats]
    left, top = min(xs) - rnd.randrange(3 * half), max(ys) + rnd.randrange(3 * tall)
    down, across = ((top - min(ys)) // (2 * tall) + 1, (max(xs) - left) // (2 * half) + 1)
    grid = P.Grid(left - 2 * half * col, top + 2 * tall * row, half, row, col, down, across, tall); size = down * across
    # The land: kinds with other shares each year.
    kinds = rnd.sample([1, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13], rnd.randint(2, 5)); crop = rnd.choice([8, 10, 11])
    maps = [np.where(g.random((h, w)) < .4 * g.random(), crop, g.choice(kinds, (h, w))) for _ in range(n)]
    if rnd.random() < .2: maps = [np.where(g.random((h, w)) < .03, 0, m) for m in maps]
    # Rain of all days since 1981 in the cells and 10 more on each side: years that are wet or dry, and months of them.
    spots = [P.cell(*grid.centre(p)) for p in range(size)]; q0, k0 = min(q for q, _ in spots) - rnd.randint(0, 1), min(k for _, k in spots) - rnd.randint(0, 1)
    part = [q0, k0, max(q for q, _ in spots) - q0 + 1, max(k for _, k in spots) - k0 + rnd.randint(1, 2)]
    years = 36 + n; H, W = part[2] + 20, part[3] + 20; few = g.choice([.3, .6, .9], (years, 1)); amount = g.choice([0, 300, 1000, 1000, 6000], (years, 9))
    daily = np.repeat(amount, 13, 1) * g.integers(0, 40, (years, 117)) * (g.random((years, 117)) >= few)
    wide = (daily[..., None, None] * (1 + (g.random((years, 117, H, W)) < .2))).reshape(-1, H * W).astype(int)
    stations = np.where(g.random((years, 117, 12)) < g.choice([.4, .7], (years, 1, 1)), 15_000, 14_999); stations[:, 60:62] = 20_000
    # In some years there is no rain until late but in the last column, which only the boxes of the last cells have, on the day of the fallback.
    for y in range(years):
        ks = O.kerala(1981 + y, stations[y].tolist())
        if ks and rnd.random() < .35:
            a = wide[117 * y:117 * y + 117]; a[:rnd.choice([90, 117])] = 0; e = (ks - O.dt.date(1981 + y, 5, 7)).days + max(0, (1599 - 2 * q0 + 19) // 20)
            for i in range(max(e - 1, 0), min(e + rnd.choice([1, 9]), 117)): a[i, W - 1] = a[i, W * H - 1] = 441 * 500
    names = [1000 * y + i + O.dt.date(y, 5, 7).timetuple().tm_yday for y in range(1981, 1981 + years) for i in range(117)]
    days = dict(rain=list(wide), stations=list(stations.reshape(-1, 12)), rain_days=names, station_days=list(names))
    first = 1981; last = 2016 + n; cells = part[2] * part[3]; inner = wide.reshape(years, 117, H, W)[:, :, 10:-10, 10:-10].reshape(years, 117, -1)
    rain = []
    for y in range(first, last + 1):
        a = g.integers(0, 40_000, (366, cells)) * (g.random((366, 1)) < .4); k = O.dt.date(y, 5, 7).timetuple().tm_yday - 1; a[k:k + 117] = inner[y - 1981]
        rain += a.tolist()
    # From 27 August on the rain is not compared with the other record, and a day can be without any. Then weeks have no rain or no normal rain.
    if rnd.random() < .3: rain[366 * rnd.choice([rnd.randrange(last - first + 1), rnd.randint(2017, last) - first]) + rnd.randrange(240, 300)] = []
    gap = rnd.choice([0, .02, .1]); far = rnd.choice([3, 30, 9000])
    def series(count, f): return [[] if rnd.random() < gap else [f() for _ in range(size)] for _ in range(count)]
    a, b = 2000, 2017 - rnd.choice([0, 1]); v = lambda: -10**6 if rnd.random() < gap else rnd.randint(-far, far)
    water = lambda: -1 if rnd.random() < gap / 4 else rnd.choice([0, 7, 32700, rnd.randint(0, 500)])
    r = dict(grid=(grid.west, grid.north, half, tall), images=[row, col, down, across], rain_part=part, first_green=a, first_water=b, first_rain=first,
        **{k: series(23 * (last - a + 1), v) for k in ('ndvi', 'ndwi')}, clear=series(23 * (last - a + 1), lambda: rnd.choice([0, 0, 1, 2])),
        et=series(23 * (last - b + 1), water), pet=series(23 * (last - b + 1), water), rain=rain, cloudy_years=int(rnd.random() < .5),
            least=rnd.choice([1, 1, 3]))
    def sheet(values):
        s = F(rnd.randint(20, 90), 2**13); return dict(x=west - 3 * dx - s * 5, y=north + 3 * dy + s * 4, sx=s, sy=s, row=4, col=5, across=math.ceil((w + 6) * dx / s) + 1,
            down=math.ceil((h + 6) * dy / s) + 1)
    def table(s, values): s.update(row=s['row'] - 4, col=s['col'] - 5, x=s['x'] + 5 * s['sx'], y=s['y'] - 4 * s['sy']); s['cells'] = g.choice(values, (s['down'], s['across'])); return s
    soil, slope = table(sheet(0), [1, 2, 3, 14] if rnd.random() < .9 else [1, -1]), table(sheet(0), g.integers(0, 3000, 6))
    f = rnd.randint(0, 26 * n); D = 5 + 14 * f + rnd.randint(0, 12); et = np.where(g.random(f) < .01, -1, g.integers(0, 70000, f)).tolist()
    fall = np.where(g.random(D) < .004, -1, np.where(g.random(D) < .4, g.integers(0, 90000, D), 0)).tolist()
    return dict(grid=grid, r=r, days=days, outline=outline, frame=(west, north, dx, dy), w=w, h=h, maps=maps, years=list(range(2017, 2017 + n)), soil=soil,
        slope=slope, cm2=areas(north, dx, dy, h), first=-3, fall=fall, et=et, frames=[(west, north, dx, dy)] * n, fractions=False,
        name='made up', climate='made up', bins=BINS)
def areas(north, dx, dy, h):
    """The area of a pixel of each row from three before the maps to three after them, or None when it is not from 1 to 2 * 10^9 cm2."""
    all_ = [ground.nearest(ground.exact(north - r * dy, north - (r + 1) * dy, dx)) for r in range(-3, h + 3)]; return [a if 1 <= a <= 2 * 10**9 else None for a in all_]
def files(t):
    """The case as run.ml of ../whole reads it. Its weather and ground areas are not looked at: the weather is wrong, and there is no area."""
    n = lambda v: [float(x) for x in v]; part = lambda s: dict(frame=n((s['x'], s['y'], s['sx'], s['sy'])), row=s['row'], col=s['col'], across=s['across'], cells=s['cells'].tolist())
    covers = [dict(year=y, frame=n(f), across=m.shape[1], down=m.shape[0], bytes=m.ravel().tolist()) for y, f, m in zip(t['years'], t['frames'], t['maps'])]
    if t['fractions']: covers[rnd_place(t)]['frame'][0] = f'{t["frame"][0].numerator}/{t["frame"][0].denominator}'
    if t.get('byte'): covers[t['byte']]['bytes'].append(8)
    junk = {k: [7] * 3 for k in ('rain', 'normal', 'spi', 'spi_known', 'vci', 'mai', 'onset')}
    return dict(name=t['name'], outline=[[[n(c) for c in ring] for ring in p] for p in t['outline']], covers=covers, soil=part(t['soil']), slope=part(t['slope']),
        **t['bins'], ground=dict(frame=n(t['frame']), first=0, cm2=[]), climate=dict(name=t['climate'], rain=t['fall'], et=t['et'], weather=junk))
rnd_place = lambda t: t['w'] % 8
def spoil(rnd, t):
    """One mistake, and the reason that has to be given, or None for the first that the second programs find."""
    r, d = t['r'], t['days']; j = rnd.randrange(8); k = rnd.randrange(28); f = list(t['frame'])
    if k == 0: t['years'][j] += 1; return 'cropland: years'
    if k == 1: t.update(maps=t['maps'][:7], years=t['years'][:7], frames=t['frames'][:7]); return 'cropland: years'
    if k == 2: f[2] = 0; t['frames'] = [f] * len(t['maps']); return 'cropland: numbers'
    if k == 3: f[1] += F(1, 2**14); t['frames'][rnd.randint(1, 7)] = f; return 'cropland: frames'
    if k == 4: t['byte'] = max(j, 1); return 'cropland: bytes'
    if k == 5: f[rnd.choice([0, 1])] = 200; t['frames'] = [f] * len(t['maps']); return 'cropland: longitudes' if f[0] == 200 else 'cropland: poles'
    if k == 6: r['images'][2] = 0; return 'cropland: place'
    if k == 7: t['fractions'] = True; return 'cropland: fractions'
    if k == 8: r['first_water'] = 2018; return 'weather: years'
    if k == 9: r['rain_part'][2] = 0; return 'weather: place'
    if k == 10: x, y = t['outline'][0][0][0]; t['outline'][0][0][0] = x + 1, y; return 'weather: reach'
    if k == 11: rnd.choice([lambda q: q.pop(), lambda q: q.append([])])(r[rnd.choice(['ndvi', 'clear', 'et', 'rain'])]); return 'weather: records'
    if k == 12: r['least'] = 0; return 'weather: settings'
    if k == 13: t['outline'] = [[[t['outline'][0][0][0]] * 3]]; return 'weather: pixels'
    if k == 14: r['rain_part'][rnd.choice([0, 1])] += 4; return None
    if k == 15: t['maps'][j] = np.zeros_like(t['maps'][j]); return None
    if k == 16: a = t['maps'][j]; a[rnd.randrange(t['h']):] = 0; return None
    if k == 17: rnd.choice([lambda: d['rain'].pop(), lambda: d['stations'].append(d['stations'][0])])(); return 'onset: images'
    if k == 18: q = d[rnd.choice(['rain', 'stations'])]; q[9] = q[9].copy(); q[9][3] = rnd.choice([-1, 2_000_001]); return 'onset: values'
    if k == 19: n = rnd.choice(['rain_days', 'station_days']); d[n] = [v + 1 for v in d[n]]; return 'onset: dates'
    if k == 20: y = rnd.randrange(36 + len(t['maps'])); d['stations'][117 * y:117 * y + 117] = [np.zeros(12, int)] * 117; return 'onset: kerala'
    if k == 21:
        i = 117 * rnd.randint(r['first_rain'] - 1981, 35 + len(t['maps'])) + rnd.choice([0, 111, rnd.randrange(112)]); a = d['rain'][i].copy(); W = r['rain_part'][3] + 20
        a[W * 10 + 10] = 7 if a[W * 10 + 10] != 7 else 8; d['rain'][i] = a; return 'other rain'
    if k == 22: t[rnd.choice(['name', 'climate'])] = rnd.choice(['', 'made uq', 'made']); return 'names'
    if k == 23 and len(t['maps']) > 8: t['frames'] = [*t['frames'][:8], (f[0] + F(1, 2**14), *f[1:]), *t['frames'][9:]]; return 'frames'
    if k == 25 and len(t['maps']) > 8: t['years'][8] += 1; return 'years'
    if k in (23, 25): return None
    if k == 26: r[rnd.choice(['first_green', 'first_rain'])] += rnd.choice([-1, 1]); return 'other start'
    if k == 24: q = rnd.choice(['soil', 'slope']); t[q] = dict(t[q], across=t[q]['across'] + 1); return 'cells'
    t['bins'] = dict(BINS, starts=BINS['starts'][::-1]); return 'bins'
def wanted(t, why):
    grid, r, d = t['grid'], t['r'], t['days']
    if why and why.startswith(('cropland', 'other start')): return dict(refused=why), None
    flags, _ = C.cropland(t['maps'][:8], t['frame'], (grid.west, grid.north, grid.half, grid.tall), (grid.row, grid.col, grid.down, grid.across))
    if why and why.startswith('weather'): return dict(refused=why), None
    r = dict(r, cropland=[a for a, *_ in flags]); n = len(t['maps']); west, north, dx, dy = t['frame']; q0, k0, qh, kw = r['rain_part']
    places = P.pixels(grid, t['outline']); spots = [P.cell(*grid.centre(p)) for p in places]
    # The land of the outline for the crops of the classes, with -1 for a map pixel outside it.
    span = range(-2, t['h'] + 2), range(-2, t['w'] + 2)
    in_ = {(a, b): B.inside(t['outline'], west + (b + F(1, 2)) * dx, north - (a + F(1, 2)) * dy) for a in span[0] for b in span[1]}
    def land(m, a, b): v = int(m[a, b]) if 0 <= a < t['h'] and 0 <= b < t['w'] else 0; return v if 1 <= v <= 13 else 0
    maps = [[y, [land(m, a, b) if in_[a, b] else -1 for a in span[0] for b in span[1]]] for y, m in zip(t['years'], t['maps'])]
    if not places: return dict(refused='weather: pixels'), None
    if any(not (q0 <= q < q0 + qh and k0 <= k < k0 + kw) for q, k in spots): return dict(refused='weather: cells'), None
    gap = [p for p in places if flags[p][1] < 8]
    if gap: return dict(refused=f'not seen: {gap[0]}'), None
    if q0 < 10 or q0 > 2790 - qh or k0 < 10 or k0 > 7190 - kw: return dict(refused='onset: place'), None
    if why: return dict(refused=why), None
    # The window of native/outline: a row counts when a corner is north of its centre and one is south of it or level with it.
    ys = [(north - y) / dy for p in t['outline'] for ring in p for _, y in ring]
    lack = [a for a in range(-3, t['h'] + 3) if min(ys) < a + F(1, 2) <= max(ys) and t['cm2'][a + 3] is None]
    cells = [(q - q0) * kw + k - k0 for q, k in spots]
    onsets = O.watersheds(dict(d, part=(q0, k0, qh, kw), last=2016 + n, first_season=2017), [cells])[0]
    if onsets is None: return dict(refused='onset: kerala'), None
    if lack: return dict(refused='no area', rows=lack), None
    task = dict(name='', outline=t['outline'], width=len(span[1]), maps=maps, ground=[t['cm2'][a - t['first']] for a in span[0]], seasons=[(s['year'], s['week']) for s in onsets])
    w = T.wanted(grid, r, task, None)
    if 'refused' in w: return dict(refused='weather: ' + w['refused']), None
    w['onsets'] = [[s[k] for k in onset.FIELDS] for s in onsets]; w['least_known'] = min(flags[p][2] for p in places)
    weather = {k: np.array(w[q]).reshape(n, -1) for k, q in (('rain', 'week_rain'), ('normal', 'week_normal'), ('spi', 'spi'), ('spi_known', 'spi_known'),
        ('vci', 'vci'), ('mai', 'mai'))}; weather['onset'] = np.array(w['onset_week'])
    z, _ = B.wanted((west, north, dx, dy, t['w'], t['h'], t['outline'], t['maps'], t['soil'], t['slope'], t['first'], t['cm2'], weather, t['fall'], t['et'], n))
    w['certain'] = [sure(w, j, e) for j, e in enumerate(w['drought'])]; assert z['drought'] == [[e['onset'], e['spell'], *e['labels'], *e['windows']] for e in w['drought']], 'the second programs differ'
    assert z['compared'] == [[e['sown'], e['usual'], *a] for e, a in zip(w['drought'], w['compared'], strict=True)], 'the areas sown differ'
    return w, z
# Which classes would be the same whatever the missing indices were: tried with values for each level, as in the words of README.md.
def sure(w, j, e):
    onset, sown, usual = e['onset'], e['sown'], e['usual']; weeks = lambda k, bad: [bad if v < 0 else v for v in w[k][52 * j + 18:52 * j + 43]]; at = lambda k, m: w[k][22 * j + m]
    gone = [any(w[k][52 * j + 18 + m + i] < 0 for k in ('week_rain', 'week_normal') for i in range(4)) for m in range(22)]
    pair = [(weeks('week_rain', 0), weeks('week_normal', 10**9)), (weeks('week_rain', 10**9), weeks('week_normal', 0))]
    def classes(m, c, k):
        rain, normal = (v[m:m + 4] for v in pair[k]); known = k == 0 or not gone[m]
        wet = known and (all(2 * a < b for a, b in zip(rain, normal)) or 0 < sum(normal) and 5 * sum(rain) <= 2 * sum(normal)); out = set()
        for low in ([at('spi', m) < -15000] if at('spi_known', m) else [False, True]):
            for a in ([2 if at('vci', m) < 4000 else int(at('vci', m) < 6000)] if at('vci', m) >= 0 else range(3)):
                for b in ([2 if at('mai', m) <= 5000 else int(at('mai', m) <= 7500)] if at('mai', m) >= 0 else range(3)):
                    s = sorted((a, b, c)); out.add(0 if onset < 0 or m < onset or not (wet or low) else 3 if s[1] == 2 and s[0] else 2 if s[1] else 1)
        return out
    level = range(3) if sown < 0 or usual <= 0 else [2 if 4 * sown <= 3 * usual else int(20 * sown < 17 * usual)]
    def worst(v): best = {0}; [best := {max(a, b) for a in best for b in s} for s in v]; return best
    return [[int(all(classes(m, c, k) == {e['windows'][m]} for c in level for k in (0, 1))) for m in range(22)],
        [int(all(worst(classes(m, c, k) for m in range(max(q - 3, 0), min(q, 21) + 1)) == {e['labels'][q]} for c in level for k in (0, 1))) for q in range(25)]]
# The classes of the windows and weeks of a season, with a missing index as normal.
def classes(w, j, e):
    level = lambda v, severe, moderate: 0 if v < 0 else 2 if severe(v) else int(moderate(v)); out = []
    land = level(e['sown'] if e['usual'] > 0 else -1, lambda v: 4 * v <= 3 * e['usual'], lambda v: 20 * v < 17 * e['usual'])
    for m in range(22):
        at = 52 * j + 18 + m; k = 22 * j + m; rain, normal = w['week_rain'][at:at + 4], w['week_normal'][at:at + 4]; known = min(rain + normal) >= 0
        dry = known and (all(2 * a < b for a, b in zip(rain, normal)) or 0 < sum(normal) and 5 * sum(rain) <= 2 * sum(normal)) or w['spi_known'][k] and w['spi'][k] < -15000
        s = sorted((level(w['vci'][k], lambda v: v < 4000, lambda v: v < 6000), level(w['mai'][k], lambda v: v <= 5000, lambda v: v <= 7500), land))
        out.append(0 if e['onset'] < 0 or m < e['onset'] or not dry else 3 if s[1] == 2 and s[0] else 2 if s[1] else 1)
    return out, [max(out[max(q - 3, 0):min(q, 21) + 1]) for q in range(25)]
# The bounds of native/gamma may leave a window open, which is given as -1,000,000 and read as missing. That is allowed for past years that
# are almost alike, with a shape over 49,900. The second program then leaves the same window open, and all that follows is compared.
OPEN = set(); exact = T.S.gamma; T.S.gamma = lambda wet, x: None if (wet, x) in OPEN else exact(wet, x)
def left_open(t, w, o):
    r = t['r']; new = 0
    for k, (a, b) in enumerate(zip(o['spi'], w['spi'])):
        if a == -10**6 != b:
            j, m = divmod(k, 22); total = lambda y: T.S.fallen(r, w['cells'], y, 19 + m, 4); wet = tuple(v for v in map(total, range(r['first_rain'], 2017 + j)) if v)
            mean = sum(wet) / len(wet); u = math.log(mean) - sum(map(math.log, wet)) / len(wet)
            if (1 + math.sqrt(1 + 4 * u / 3)) / (4 * u) > 49_900: OPEN.add((wet, total(2017 + j))); new += 1
    return new
def twins(rnd, g, program):
    """Two watersheds with one record whose maps differ, as for a list of watersheds. The second must not get the cropland of the first."""
    while True:
        t = world(rnd, g); swap = np.arange(14); swap[[6, 8]] = 8, 6; u = dict(t, maps=[swap[m] for m in t['maps']]); a, b = (wanted(q, None)[0] for q in (t, u))
        if 'refused' not in a and 'refused' not in b and a['crop'] != b['crop']: break
    with tempfile.TemporaryDirectory(dir=OUT) as f: return cases([files(t), files(u)], [record(t['r'], t['days'])], Path(f), program), [(t, None), (u, None)]
def one(job):
    seed, program = job; rnd = random.Random(seed); g = np.random.default_rng(seed); seen = collections.Counter(); wrong = []; made = []
    for _ in range(4):
        t = world(rnd, g); made.append((t, spoil(rnd, t) if rnd.random() < .5 else None))
    if seed == 0:           # chance may leave these days out in a short run
        t = world(rnd, g); d = t['days']; d['station_days'] = [v + 1 for v in d['station_days']]; made.append((t, 'onset: dates'))
    with tempfile.TemporaryDirectory(dir=OUT) as f: got = cases([files(t) for t, _ in made], [record(t['r'], t['days']) for t, _ in made], Path(f), program)
    if seed == 0: more = twins(rnd, g, program); got += more[0]; made += more[1]
    assert len(got) == len(made)
    for o, (t, why) in zip(got, made):
        w, z = wanted(t, why)
        if 'spi' in w and 'spi' in o and (new := left_open(t, w, o)): seen['windows left open'] += new; w, z = wanted(t, why)
        if o.get('refused', '').startswith('no area, size: '):            # any row without an area may be named
            row = int(o['refused'].split(': ')[1]); o = dict(refused='no area', rows=w['rows'] if row in w.get('rows', []) else row)
        if 'refused' in w or 'refused' in o:
            reason = str(w.get('refused')); seen['refused, ' + ('not seen' if reason.startswith('not seen') else reason)] += 1
            wrong += [(seed, 'refused', o.get('refused'), w.get('refused'))] * (o != w); continue
        seen['answered'] += 1; seen['pixels'] += len(w['cells']); seen['cropland pixels'] += len(w['crop'])
        for k in ('crop', 'cells', 'week_rain', 'week_normal', 'spi', 'spi_known', 'vci', 'mai', 'onset_week', 'onsets', 'least_known', 'certain'):
            wrong += [(seed, k)] * (o[k] != w[k]); seen['numbers'] += len(w[k]) if isinstance(w[k], list) else 1
        def same(a, b, what): wrong.extend([(seed, what)] * (a != b)); seen['numbers'] += len(b)
        same(sum(o['crops'], []), z['crops'], 'crops'); same(sum(o['years'], []), sum(z['years'], []), 'years')
        same(o['compared'], z['compared'], 'area sown'); seen['seasons with less common land than land'] += sum(0 < c < a for *_, c, a in z['compared'])
        same([[a['onset'], a['spell'], *a['labels'], *a['windows']] for a in o['drought']], z['drought'], 'drought')
        for k in 'on', 'off':
            seen['runoff' if k in z else 'no runoff'] += 1; same([o[k]['ok']], [k in z], k)
            if k in z and o[k]['ok']: same(o[k]['daily'], z[k]['daily'], k); same(sum(o[k]['balance'], []), z[k]['balance'], k); same(o[k]['no_data'], z['no_data'], k)
        seen.update(f'week with class {c}, ' + ('certain' if y else 'not certain') for d, (_, l) in zip(w['drought'], w['certain']) for c, y in zip(d['labels'], l))
        seen.update(f'mark {s[4]}' for s in w['onsets']); seen.update(f'week with class {c}' for a in w['drought'] for c in a['labels'])
    return seen, wrong
NEED = ['answered', 'seasons with less common land than land', 'no runoff', 'mark 1', 'mark 2', 'mark 3', *(f'week with class {c}' for c in range(4)), *(f'week with class {c}, {s}' for c in range(4) for s in ('certain', 'not certain') if (c, s) != (3, 'not certain')), *('refused, ' + s for s in (
    *('cropland: ' + c for c in ('fractions', 'years', 'numbers', 'frames', 'bytes', 'poles', 'longitudes', 'place')),
    *('weather: ' + c for c in ('years', 'place', 'reach', 'records', 'settings', 'pixels', 'cells')), 'not seen', 'other start',
    *('onset: ' + c for c in ('place', 'images', 'values', 'dates', 'kerala')), 'other rain', 'no area', 'names', 'years', 'frames', 'cells', 'bins'))]
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 800; k = int(sys.argv[2]) if len(sys.argv) > 2 else 2; t0 = time.time()
    program = sys.argv[3] if len(sys.argv) > 3 else str(OUT / 'run'); seen = collections.Counter(); wrong = []
    with ProcessPoolExecutor(k) as pool:
        for s, w in pool.map(one, [(i, program) for i in range(n // 4)]): seen += s; wrong += w
    print(', '.join(f'{q}: {v}' for q, v in sorted(seen.items())), f'; {time.time() - t0:.0f} s')
    missing = [q for q in NEED if not seen[q]] if n >= 800 else []
    print('never occurred:', missing or 'none', '; differ:', wrong[:8] or 'none', len(wrong)); sys.exit(bool(wrong or missing))
