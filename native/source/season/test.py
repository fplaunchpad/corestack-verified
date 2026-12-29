"""Made-up places, images, rain and maps against second programs: test.py [CASES] [PROCESSES] [PROGRAM].
Which pixels and cells: second.py here. The indices and classes: native/indices/second.py. Crops: native/join/second.py.
The area sown: native/whole/area_sown.py.
Outlines have holes, several parts and rings that cross themselves. Some cases are spoilt, and have to be refused for the reason given."""
import collections, importlib.util, math, random, sys, tempfile, time; from concurrent.futures import ProcessPoolExecutor
sys.dont_write_bytecode = True
from data import *
import second as P
def load(name, path):
    s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
    return m
A = load('area_sown', NATIVE / 'whole/area_sown.py')
S = load('indices_second', NATIVE / 'indices/second.py'); J = load('join_second', NATIVE / 'join/second.py')
U = 10**15; K = P.RADIUS_DEGREE / U
def world(rnd):
    """A place anywhere on the sphere south of 50 degrees north, pixels of 0.4 to 9 km, and images and rain for it."""
    half = rnd.randrange(200 * U, 4500 * U); down, across = rnd.randint(1, 5), rnd.randint(1, 5)
    row, col = rnd.randint(-900, 900), rnd.randint(-900, 900)
    lat, lon = rnd.uniform(-60, 49.5), rnd.uniform(-179, 179); y, x = lat * K, lon * K * math.cos(math.radians(lat))
    north = int(y * U) + (2 * row + 1) * half; west = int(x * U) - (2 * col + 1) * half
    g = P.Grid(west, north, half, row, col, down, across)
    def corner():
        a, b = rnd.uniform(-.45, across + .45), rnd.uniform(-.45, down + .45)
        if rnd.random() < .1: a, b = round(a * 2) / 2, round(b * 2) / 2
        if rnd.random() < .003: a += across + 1
        v = (north - (row + b) * 2 * half) / U / K; return (west + (col + a) * 2 * half) / U / K / math.cos(math.radians(v)), v
    out = [[[corner() for _ in range(rnd.randint(3, 6))] for _ in range(rnd.choice([1, 1, 2]))] for _ in range(rnd.choice([1, 1,
        2]))]
    spots = [P.cell(*g.centre(p)) for p in range(down * across)]
    r0, k0 = min(r for r, _ in spots) - rnd.randint(0, 2), min(k for _, k in spots) - rnd.randint(0, 2)
    rain = [r0, k0, max(r for r, _ in spots) - r0 + rnd.randint(1, 2), max(k for _, k in spots) - k0 + rnd.randint(1, 2)]
    if rnd.random() < .08: rain[rnd.choice([0, 1])] += rnd.choice([-3, 3])
    n = rnd.choice([8, 9, 12, 16]); first = rnd.choice([1997, 2017, 2017, 2101 - n]); last = first + n - 1
    size, cells = down * across, rain[2] * rain[3]
    a, b, c = first - rnd.choice([0, 1, 3]), first - rnd.choice([0, 1]), first - rnd.choice([1, 3, 4])
    gap = rnd.choice([0, 0, .02, .1]); wide = rnd.choice([3, 30, 9000])
    def series(count, f): return [[] if rnd.random() < gap else [f() for _ in range(size)] for _ in range(count)]
    v = lambda: -10**6 if rnd.random() < gap else rnd.randint(-wide,
        wide); w = lambda: -1 if rnd.random() < gap / 4 else rnd.choice([0, 7, 32700, rnd.randint(0, 500)])
    far = rnd.random() < .03; wet = [[0 if rnd.random() < .2 else rnd.choice([1 if far else 300, 400, 1000, 1000]) for _ in range(13)] for _ in range(last - c + 1)]
    few = rnd.choice([.3, .8])
    rainy = [[] if rnd.random() < gap / 200 else [0 if rnd.random() < few else wet[y][d // 30] * rnd.randint(0, 40)
        for _ in range(cells)] for y in range(last - c + 1) for d in range(366)]
    r = dict(grid=(west, north, half, half), images=(row, col, down, across), rain_part=tuple(rain),
        cropland=[int(rnd.random() < .6) for _ in range(size)], first_green=a, first_water=b, first_rain=c,
        **{k: series(23 * (last - a + 1), v) for k in ('ndvi', 'ndwi')}, clear=series(23 * (last - a + 1), lambda: rnd.choice([0,
            0, 1, 1, 2])),
        et=series(23 * (last - b + 1), w), pet=series(23 * (last - b + 1), w), rain=rainy, cloudy_years=int(rnd.random() < .5),
            least=rnd.choice([1, 1, 3]))
    seasons = []
    for y in range(first, last + 1):
                seasons.append([y, rnd.choice([-1, 1, 18, 19, 20, 24, 30, 43, 44, 53])])
    W, H = rnd.randint(1, 4), rnd.randint(1, 3); inside = [rnd.random() < .8 for _ in range(W * H)]; bare = rnd.random() < .2
    # In some cases pixels have no data in one year alone, which can be one of the first eight or a later one.
    poor = rnd.randrange(n) if rnd.random() < .4 else -1; gaps = lambda j: .3 if j == poor else .02 if bare else 0
    maps = [[y, [(rnd.choice([0, 14]) if rnd.random() < gaps(j) else rnd.choice([1, 6, 8, 8, 9, 10, 11, 12, 13])) if q else -1 for q in inside]]
        for j, (y, *_) in enumerate(seasons)]
    return g, r, dict(name='made up', outline=out, seasons=seasons, maps=maps, width=W, ground=[rnd.choice([1, rnd.randint(1, 10**6), 2 * 10**9])
        for _ in range(H)]), None
def spoil(rnd, g, r, t):
    """One mistake in the input, and the reason that has to be given."""
    k = rnd.randrange(15); s = t['seasons']; j = rnd.randrange(len(s))
    if k == 0: s.pop(); s[:] = s[:7]; t['maps'] = t['maps'][:7]; return 'years'
    if k == 1: s[j][0] += 1; return 'years'
    if k == 2: r[rnd.choice(['first_green', 'first_water', 'first_rain'])] = s[0][0] + 1; return 'years'
    if k == 3:
        q = r[rnd.choice(['ndvi', 'ndwi', 'clear', 'et', 'pet', 'rain'])]
        rnd.choice([lambda: q.pop(), lambda: q.append([]), lambda: q[rnd.randrange(len(q))].append(0)])(); return 'records'
    if k == 4:
        r['cropland'] = rnd.choice([r['cropland'][1:], r['cropland'][1:] + [2], r['cropland'] + [0], [-1] + r['cropland'][1:]])
        return 'land'
    if k == 5: s[j][1] = rnd.choice([-2, 54]); return 'settings'
    if k == 6: r['least'] = 0; return 'settings'
    if k == 7: t['maps'][j][0] += 1; return 'other years'
    if k == 8: t['maps'].pop(); return 'other years'
    if k == 9: t['ground'][0] = 0; return 'sizes'
    if k == 10: t['maps'][j][1].append(3); return 'sizes'
    if k == 11: r['images'] = (*r['images'][:2], 0, r['images'][3]); return 'place'
    if k == 12: t['map_name'] = rnd.choice(['', 'made uq', 'made', 'made up ']); return 'other name'
    if k == 13 and rnd.random() < .5:
        # 40,000 pixels of 2,000,000,000 cm2 in a row are 8,000 km2, so only years with more than 50,000 pixels are too large.
        t['width'] = 40000; t['ground'] = [2 * 10**9] * 2; n = [rnd.choice([0, 50000]) for _ in s]; n[j] = 50001
        t['maps'] = [[y, [8] * v + [-1] * (80000 - v)] for (y, _), v in zip(t['maps'], n)]; return 'large'
    t['outline'] = []; return 'pixels'
FIRST = ['other name', 'years', 'place', 'reach', 'records', 'land', 'settings', 'pixels', 'cells', 'other years', 'sizes', 'large']
def wanted(g, r, t, why):
    flat = [P.flat(*c) for p in t['outline'] for ring in p for c in ring]; h = g.half; v = g.tall
    x0, y0 = g.west + (2 * g.col - 1) * h, g.north - (2 * g.row - 1) * v
    found = {why} if why else set()
    if not all(x0 < x <= x0 + 2 * (g.across + 1) * h and y0 - 2 * (g.down + 1) * v < y <= y0 for x, y in flat): found.add('reach')
    places = P.pixels(g, t['outline']); q0, k0, qh, kw = r['rain_part']; cells = []
    for p in places:
        q, k = P.cell(*g.centre(p)); cells.append((q - q0) * kw + k - k0 if 0 <= q - q0 < qh and 0 <= k - k0 < kw else -1)
    if not places: found.add('pixels')
    if -1 in cells: found.add('cells')
    if found: return dict(refused=min(found, key=FIRST.index))
    crop = [p for p in places if r['cropland'][p] == 1]; o = collections.defaultdict(list); o.update(crop=crop, cells=cells)
    size = g.down * g.across
    areas = []
    for _, v in t['maps']:
        a = [0] * 14
        for i, k in enumerate(v):
            if k >= 0: a[(k or 14) - 1] += t['ground'][i // t['width']]
        areas.append(a)
    land = A.seasons([{p: k for p, k in enumerate(v) if k >= 0} for _, v in t['maps']], lambda p: t['ground'][p // t['width']])
    o['compared'] = [s[2:] for s in land]; c = J.crops(areas)
    o['crops'] = [c[k:k + 6] for k in range(0, len(c), 6)]
    for j, (year, onset) in enumerate(t['seasons']):
        cut = dict(r, green_pixels=size, water_pixels=size, rain_cells=kw * qh, **{k: r[k][:n * (year - r[f] + 1)] for k, n, f in
            (('ndvi', 23, 'first_green'), ('ndwi', 23, 'first_green'), ('clear', 23, 'first_green'), ('et', 23, 'first_water'),
                ('pet', 23, 'first_water'), ('rain', 366, 'first_rain'))})
        week = -1 if onset < 0 or onset > 43 else max(0, onset - 19); sown, usual = land[j][:2]
        s = S.season(cut, dict(year=year, crop=crop, cells=cells,  cloudy_years=r['cloudy_years'],
            least=r['least'], onset=week, sown=sown, usual=usual))
        o['week_rain'] += [-1] * 18 + s['rain'] + [-1] * 9; o['week_normal'] += [-1] * 18 + s['normal'] + [-1] * 9
        o['vci'] += s['vci']; o['mai'] += s['mai']; o['onset_week'].append(onset)
        o['spi'] += [{-1501: -15010, -1500: -15000, -10**6: 0, -2 * 10**6: -10**6}[v] for v in s['spi']]
        o['spi_known'] += [int(v > -10**6) for v in s['spi']]
        W = [{j: o[k][j * n:]} for k, n in (('week_rain', 52), ('week_normal', 52), ('spi', 22), ('spi_known', 22), ('vci', 22),
            ('mai', 22), ('onset_week', 1))]
        (week2,), (spell,), labels, windows = J.drought(areas, j, W, (sown, usual))
        assert week2 == week and labels == s['labels'], 'the second programs differ'
        o['drought'].append(dict(onset=week, labels=labels, windows=windows, spell=spell, sown=sown, usual=usual))
    return o
def one(job):
    seed, program = job; rnd = random.Random(seed); seen = collections.Counter(); wrong = []; cases = []
    for _ in range(4):
        g, r, t, why = world(rnd)
        if rnd.random() < .5: why = spoil(rnd, g, r, t)
        cases.append((g, r, t, why))
    with tempfile.NamedTemporaryFile(dir=OUT, suffix='.cases') as f:
        for g, r, t, _ in cases: f.write(record(r)); f.write(task(t))
        f.flush(); got = answers(f.name, program)
    assert len(got) == len(cases)
    for o, (g, r, t, why) in zip(got, cases):
        w = wanted(g, r, t, why)
        if 'refused' in w or 'refused' in o:
            seen['refused, ' + str(w.get('refused'))] += 1
            wrong += [(seed, 'refused', o.get('refused'), w.get('refused'))] * (o != w); continue
        seen['answered'] += 1; seen['pixels'] += len(w['cells']); seen['holes'] += sum(len(p) - 1 for p in t['outline'])
        seen['parts'] += len(t['outline'])
        for k in w:
            a, b = o[k], w[k]
            wrong += [(seed, k)] * (a != b); seen['numbers'] += len(b)
        seen['not decided'] += w['spi'].count(-10**6)
        seen['missing'] += sum(w[k].count(-1) for k in ('vci', 'mai')) + w['spi'].count(0)
        seen['seasons with less common land than land'] += sum(0 < a < b for a, b in w['compared'])
        for d in w['drought']: seen.update(f'class {c}' for c in d['labels']); seen['dry spells'] += d['spell'] > 0
    return seen, wrong
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 800; workers = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    program = sys.argv[3] if len(sys.argv) > 3 else str(OUT / 'run'); t0 = time.time()
    with ProcessPoolExecutor(workers) as pool: parts = list(pool.map(one, [(s, program) for s in range(n // 4)]))
    seen = sum((p[0] for p in parts), collections.Counter()); wrong = [w for p in parts for w in p[1]]
    print(', '.join(f'{k}: {v}' for k, v in sorted(seen.items())), f'; {time.time() - t0:.0f} s')
    print('differ:', wrong[:12] if wrong else 'none')
    if n >= 200 and not all(seen['refused, ' + k] for k in FIRST): print('a reason does not occur'); wrong.append(0)
    sys.exit(len(wrong) > 0)
