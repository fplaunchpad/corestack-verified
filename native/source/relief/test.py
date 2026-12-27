"""Compares the joined program from heights to the labels with a second one on made-up input, and with the finished parts and the
published labels on the watersheds of Chintamani.

usage: test.py made BUILD [COUNT] [SEED] | test.py real BUILD      BUILD is native/build, or for `made` a runner.
`made` needs numpy, and `real` rasterio too. Exit status 1 when anything differs that must not."""
import csv, math, pathlib, random, struct, subprocess, sys, tempfile
from collections import Counter
from fractions import Fraction as F
import numpy as np
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]
what, where, *rest = sys.argv[1:]; where = pathlib.Path(where).resolve(); run = where if where.is_file() else where / 'source-relief/run'
centres = root / 'native/build/terrain-vox/zone8.txt'; bad = 0
sys.path[:0] = [str(here.parent), str(root / 'native/landforms')]
import second as forms_second                                           # native/landforms/second.py
del sys.modules['second']; sys.path[1] = str(root / 'reference/terrain')
from shared_made_up import *
def report(text, wrong, of): global bad; bad += bool(wrong) or not of; print(f'{text}: {wrong} of {of} differ', flush=True)
NONE = forms_second.NONE

slow = Grid.pixels; known = {}
def pixels(g, region):
    """Grid.pixels, once for each grid and outline."""
    k = g.x, g.y, g.dx, g.dy, str(region)
    if k not in known: known[k] = slow(g, region)
    return known[k]
Grid.pixels = pixels

def label_program():
    """The function `labels` of native/source/terrain/test.py, which is a second program for the labels from any landforms."""
    text = (here.parent / 'terrain/test.py').read_text(); space = {'__file__': str(here.parent / 'terrain/test.py'), '__name__': 'labels'}
    old = sys.argv; sys.argv = ['test.py', 'none', str(where)]
    try: exec(compile(text[:text.index("\nif what == 'made'")], 'terrain/test.py', 'exec'), space)
    finally: sys.argv = old
    return space['labels']

class Heights:
    def __init__(s, g, values): s.g, s.values = g, values
    def at(s, r, c):
        v = s.values[r * s.g.across + c] if 0 <= r < s.g.down and 0 <= c < s.g.across else NONE
        return v if -100_000 <= v <= 1_000_000 else NONE
    def words(s, g=None): return f'{(g or s.g).words()} {s.g.across} {s.g.down} ' + ' '.join(map(str, s.values))

class Side(Ground):
    def __init__(s, rng, rows): Ground.__init__(s, rng, rows); s.cells = [rng.choice([1, 40, 900, 30_000]) if rng.random() < .3 else rng.randint(1, 9000) for _ in s.cells]

def zone(region, g, own):
    """The pixels with their centre in the outline, and those that hold the centre of a pixel of the land cover that is in it."""
    return sorted({*own.pixels(region), *(own.holder(*g.centre(r, c)) for r, c in g.pixels(region))})

def landforms(region, g, own, heights, slopes, rings, clip, limit):
    """The landform of each pixel of the zone, by native/landforms/second.py on a map that is cut out here with room for the
    rings and the neighbours. Heights are taken pixel by pixel from under the centre."""
    pixels = zone(region, g, own)
    if not pixels: return {}, (forms_second.relief_limit((0, 0, 0)) if limit is None else limit, [0] * 9)
    k = max(1, 0 if clip else max(rings)); r0, c0 = (min(p[i] for p in pixels) - k for i in (0, 1)); r1, c1 = (max(p[i] for p in pixels) + k + 1 for i in (0, 1))
    h = np.array([[heights.at(*heights.g.holder(*own.centre(r, c))) for c in range(c0, c1)] for r in range(r0, r1)], dtype=np.int64)
    there = np.zeros(h.shape, bool)
    for r, c in pixels: there[r - r0, c - c0] = True
    if isinstance(slopes, File): level = np.array([[v if (v := slopes.at(r, c)) <= 4 else 255 for c in range(c0, c1)] for r in range(r0, r1)]); widths = None
    else:
        level = None; size = lambda g, r: g.cells[r - g.first] if 0 <= r - g.first < len(g.cells) else 1
        widths = [(size(slopes[0], r), size(slopes[1], r)) for r in range(r0, r1)]
    x = forms_second.landforms(h, there, widths, rings, clip, limit, level)
    return {(r, c): int(x['classes'][r - r0, c - c0]) for r, c in pixels}, (x['limit'], x['sums'])

def made(count, seed):
    labels = label_program(); rng = random.Random(seed); lines, want = [], []; seen = Counter()
    def one():
        g = grid(rng, *rng.choice([(None, None), (16, 16)])); year = rng.randint(1990, 2020); shift = lambda: rng.choice([F(0), F(0), F(1, 2), F(-1, 2), F(1, 8), F(-1)])
        def beside(g, qs, room):
            """Another grid, which begins [room] pixels to the north-west."""
            q = rng.choice(qs); dx, dy = g.dx * q, g.dy * q
            return Grid(g.x + (shift() - room) * dx, g.y - (shift() - room) * dy, dx, dy, *(max(1, math.ceil(n / q) + room + rng.randint(0, 3)) for n in (g.across, g.down)))
        region = outline(rng, g) if rng.random() < .97 else []
        if region and rng.random() < .6: w, h = (rng.randint(6, 14) for _ in 'wh'); x, y = g.x + rng.randint(-2, 4) * g.dx, g.y - rng.randint(-2, 4) * g.dy; region.append([[(x, y), (x + w * g.dx, y), (x + w * g.dx, y - h * g.dy), (x, y - h * g.dy)]])
        own = beside(g, [F(3), F(1), F(1), F(1, 2), F(5, 4)], 0)
        # The grid of the landforms begins far enough away for the watershed to be in it.
        own.x -= 20 * own.dx * math.ceil(g.dx * 4 / own.dx); own.y += 20 * own.dy * math.ceil(g.dy * 4 / own.dy)
        few = rng.choice([list(range(14)) + [15, 77, 254, 255], [7, 10, 12, 8, 6], [255, 6, 7], [1, 5]])
        files = [File(year + k, g, [rng.choice(few) for _ in range(g.across * g.down)]) for k in (0, 1, 2 + rng.randint(0, 2))]
        up = beside(g, [F(1), F(1), F(1, 2), F(3, 2), F(2)], rng.randint(0, 4)); up.across += 9; up.down += 9; rough = rng.choice([3, 200, 3000, 0]); base = rng.choice([0, 50_000, 999_000, -99_900])
        v, values, gone = 0, [], rng.choice([0, 0, .05, .4])
        for _ in range(up.across * up.down):
            v = (v * 3) // 4 + rng.randint(-rough, rough); values.append(rng.choice([-3_276_800, 1_000_001, -100_001, 2**31 - 1]) if rng.random() < gone else min(1_000_000, max(-100_000, base + v)))
        a, b = rng.randint(0, 2), rng.randint(1, 2); c, d = rng.randint(0, 3), rng.randint(1, 4); rings = a, a + b, c, c + d
        rows = own.rows(region); z = [r for r, _ in zone(region, g, own)] + list(rows); reach = range(min(z), max(z) + 1) if z else range(0)
        if rng.random() < .5:
            t = Grid(own.x, own.y, own.dx, own.dy, rng.randint(1, 60), rng.randint(1, 60)); slopes = File(0, t, [rng.choice([0, 1, 2, 3, 4, 255, 9]) for _ in range(t.across * t.down)])
        else: slopes = Side(rng, reach), Side(rng, reach)
        o = dict(tie=rng.randrange(3), own_side=rng.random() < .5, empty=rng.random() < .5, least=0, number=rng.random() < .3)
        clip = rng.random() < .6; limit = rng.choice([None, None, rng.randint(300, 3000)])
        return g, own, region, files, Heights(up, values), slopes, (rings, clip, limit), Ground(rng, g.rows(region)), Ground(rng, rows), o
    def words(g, own, region, files, heights, slopes, how, ground, own_ground, o, grids=(None,) * 3, mine=None, up=None, tilt=None):
        rings, clip, limit = how
        s = '0 ' + slopes.words(tilt) if isinstance(slopes, File) else f'1 {slopes[0].words()} {slopes[1].words()}'
        return ' '.join([*map(str, rings), f"{int(clip)} {limit or 0} {o['tie']} {int(o['own_side'])} {int(o['empty'])} {o['least']} {int(o['number'])}", region_words(region),
            *(f.words(h) for f, h in zip(files, grids)), heights.words(up), (mine or own).words(), s, ground.words(), own_ground.words()])
    def answer(g, own, region, files, heights, slopes, how, ground, own_ground, o):
        f, (limit, sums) = landforms(region, g, own, heights, slopes, *how); landform = lambda r, c: f[r, c]
        size = labels(region, files, own, landform, ground, own_ground, **o)[1]
        if not o['least']: o['least'] = rng.choice([0, 0, max(0, size - 1), size, size + 1])
        text, size, label = labels(region, files, own, landform, ground, own_ground, **o)
        three = [';'.join(map(str, sums[i:i+3])) for i in (0, 3, 6)]; return ','.join([text, str(limit), *three]), f, label
    def beyond(i):
        """A watershed whose zone begins a row (or column) before that of the outline's own window."""
        while True:
            c = list(one()); g, own, region = c[:3]; ps = zone(region, g, own)
            if not ps or not own.pixels(region) or min(min(p) for p in ps) < 0: continue
            corners = [p for part in region for ring in part for p in ring]; west = math.ceil((min(x for x, _ in corners) - own.x) / own.dx - F(1, 2))
            if (own.rows(region)[0], west)[i] > min(p[i] for p in ps): return c
    done = 0
    while done < count:
        c = one(); g, own, region = c[:3]; ps = zone(region, g, own)
        if ps and min(min(p) for p in ps) < 0: continue
        done += 1
        if ps and not own.pixels(region): seen['refused: unseen'] += 1; want.append('refused unseen'); lines.append(words(*c)); continue
        text, f, label = answer(*c); want.append(text); lines.append(words(*c)); q = text.split(',')
        for v in f.values(): seen[v] += 1
        seen['zone beyond the centres'] += len(ps) > len(own.pixels(region)); seen['holes'] += any(len(p) > 1 for p in region); seen['parts'] += len(region) > 1; seen['nothing'] += not f; seen['terrain label'] += label >= 0
        seen['plains label'] += q[8] != '-1'; seen['slopes label'] += q[16] != '-1'; seen['rings see beyond'] += not c[6][1]; seen['slopes from the heights'] += not isinstance(c[5], File)
    # Input with one fault each. Outlines without a pixel, or before the grid of the landforms, are left out.
    faults = Counter()
    for _ in range(max(1, count // 25)):
        for fault in range(26):
            c = beyond(fault - 19) if fault in (19, 20) else list(one()); g, own, region, files, heights, slopes, how, ground, own_ground, o = c; ps = zone(region, g, own); mid = own.pixels(region); corner = region[0][0][0] if region else None
            if not ps or not mid or min(min(p) for p in ps) < 0 or not len(g.rows(region)): continue
            def other(g, **v): h = Grid(g.x, g.y, g.dx, g.dy, g.across, g.down); [setattr(h, *i) for i in v.items()]; return h
            more = {}
            if fault == 0: files[1].year = files[2].year; name = 'years'
            elif fault == 1: more['grids'] = (None, other(g, x=g.x + g.dx / 1024), None); name = 'grids'
            elif fault == 2: files[rng.randrange(3)].extra = rng.choice([1, -1]); name = 'bytes'
            elif fault == 3: more['mine'] = other(own, dx=F(0)); name = 'numbers' if not isinstance(slopes, File) else 'slope grid'
            elif fault == 4: region[0][0][0] = (corner[0], '3/-101'); name = 'numbers'
            elif fault in (5, 6, 7): more['up'] = other(heights.g, **[dict(dx=F(0)), dict(dy=-heights.g.dy), dict(x='1/-101')][fault - 5]); name = 'elevation'
            elif fault in (8, 9, 10, 11):
                if not isinstance(slopes, File): continue
                more['tilt'] = other(own, **[dict(x=own.x + own.dx / 1024), dict(y=own.y - own.dy), dict(dx=own.dx * 2), dict(dy=own.dy / 2)][fault - 8]); name = 'slope grid'
            elif fault == 12:
                if not isinstance(slopes, File): continue
                slopes.extra = rng.choice([1, -1]); name = 'slope bytes'
            elif fault == 13:
                if isinstance(slopes, File): continue
                r = rng.choice(ps)[0]; s = rng.choice(slopes); s.cells[r - s.first] = 0; name = 'unsized'
            elif fault == 14:
                if isinstance(slopes, File): continue
                s = rng.choice(slopes); s.cells = s.cells[:max(p[0] for p in ps) - s.first]; name = 'unsized'
            elif fault == 15:
                k = min(p[0] for p in mid) + 1; own.y -= k * own.dy; name = 'before'
                if not isinstance(slopes, File): s = [setattr(s, 'first', s.first - k) for s in slopes]
                else: slopes.g.y = own.y
                own_ground.first -= k
            elif fault in (19, 20):
                # The first pixel of the zone comes before the grid, and the outline's own window does not.
                i = fault - 19; k = min(p[i] for p in ps) + 1; name = 'nowhere'
                if i: own.x += k * own.dx
                else:
                    own.y -= k * own.dy; own_ground.first -= k
                    if not isinstance(slopes, File): [setattr(s, 'first', s.first - k) for s in slopes]
                if isinstance(slopes, File): slopes.g.x, slopes.g.y = own.x, own.y
            elif fault == 22: move = rng.choice([-1 - files[0].year, 10_000 - files[2].year]); [setattr(f, 'year', f.year + move) for f in files]; name = 'years'
            elif fault == 23: e, h, name = rng.choice([(ground, g, 'ground'), (own_ground, own, 'own ground')]); e.cells[rng.choice(h.rows(region)) - e.first] = 0
            elif fault in (24, 25):
                # 500 rows and 500 columns of 0.2 km2 on one of the two grids, counted by area or by number.
                if faults['large'] > 5 or not isinstance(slopes, File): continue
                x, y = own.x, own.y; region[:] = [[[(x, y), (x + 500 * g.dx, y), (x + 500 * g.dx, y - 500 * g.dy), (x, y - 500 * g.dy)]]]; own.dx, own.dy = 500 * g.dx, 500 * g.dy; slopes.g.dx, slopes.g.dy = own.dx, own.dy
                if fault == 25: own.dx, own.dy = g.dx, g.dy; slopes.g.dx, slopes.g.dy = g.dx, g.dy
                c[7], c[8] = ground, own_ground = Ground(rng, g.rows(region)), Ground(rng, own.rows(region)); big = ground if fault == 24 else own_ground; big.cells = [2 * 10**9] * len(big.cells); name = 'large'
            elif fault == 16: ground.first += 1 + max(0, g.rows(region)[0] - ground.first); name = 'ground'
            elif fault == 17: own_ground.first += 1 + max(0, own.rows(region)[0] - own_ground.first); name = 'own ground'
            elif fault == 18: region[0][0].append((own.x + 50_000 * own.dx, corner[1])); name = 'own too wide'
            else:
                # 39,995 columns fit alone, and not with a margin on both sides.
                if how[1] or not isinstance(slopes, File) or faults['wide'] or own.dx > g.dx: continue
                x = own.x + 2 * own.dx; region[:] = [[[(x, own.y - own.dy), (x + 39_995 * own.dx, own.y - own.dy), (x + 39_995 * own.dx, own.y - 2 * own.dy), (x, own.y - 2 * own.dy)]]]; name = 'wide'
                how = (0, 1, 1, 9), False, how[2]; c[6] = how
            c[3:6] = files, heights, slopes; faults[name] += 1; lines.append(words(*c, **more)); want.append('refused ' + name)
    got = subprocess.run([str(run), 'cases', str(centres), '8'], input='\n'.join(lines) + '\n', capture_output=True, text=True)
    if got.returncode: print(got.stderr)
    got = got.stdout.split('\n')[:-1]; wrong = [i for i, (a, b) in enumerate(zip(got, want)) if a != b]
    print(f'{count} made-up watersheds, seed {seed}: ' + ', '.join(f'{k} {seen[k]}' for k in sorted(seen, key=str)))
    report('  all figures, limits and sums', sum(i < count for i in wrong) + (len(got) != len(want)), count)
    print('  reasons:', dict(faults)); report('  input that has to be refused, with its reason', sum(i >= count for i in wrong), sum(faults.values()))
    for i in wrong[:3]: print('   ', lines[i][:300], '\n    got ', got[i], '\n    want', want[i])

def through_files(seed):
    """The runner on files, with the sizes of the pixels and the ground areas that it works out."""
    labels = label_program(); rng = random.Random(seed); g, own, regions = world(rng); years = 2023, 2024, 2025; hectares = 25; rings = 1, 3, 2, 5
    own = Grid(own.x - 2 * own.dx, own.y + 2 * own.dy, own.dx, own.dy, 20, 19); up = Grid(F(float(own.x - 5 * own.dx)), F(float(own.y + 5 * own.dy)), own.dx, own.dy, 32, 31)
    regions = {u: o for u, o in regions.items() if own.pixels(o) and min(min(p) for p in zone(o, g, own)) >= 0}
    values = {y: [rng.choice([0, 1, 2, 6, 7, 8, 9, 10, 11, 12]) for _ in range(g.across * g.down)] for y in years}; files = [File(y, g, [v or 255 for v in values[y]]) for y in years]
    v, high = 0, []
    for _ in range(up.across * up.down): v = v * 3 // 4 + rng.randint(-9000, 9000); high.append(50_000 + v if rng.random() > .02 else -3_276_800)
    heights = Heights(up, high); level = [rng.choice([0, 1, 2, 3, 4]) for _ in range(own.across * own.down)]; metre = math.radians(1) * 6_371_010_000; wrong = n = below = 0
    rows = range(-40, 60); east, south = Side(rng, rows), Side(rng, rows); east.first = south.first = -40
    east.cells = [round(metre * float(own.dx) * math.cos(math.radians(float(own.centre(r, 0)[1])))) for r in rows]; south.cells = [round(metre * float(own.dy)) for _ in rows]
    head = lambda h: ' '.join([*(float(v).hex() for v in (h.x, h.y, h.dx, h.dy)), str(h.across), str(h.down)]).encode() + b'\n'
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); boundaries(t, regions); [tif(t / f'{y}.tif', g, v) for y, v in values.items()]; tif(t / 'grid.tif', own, [1] * (own.across * own.down))
        (t / 'heights').write_bytes(head(up) + struct.pack(f'<{len(high)}i', *high)); (t / 'levels').write_bytes(head(own) + bytes(level))
        for slopes, weight in (('-', 'area'), (str(t / 'levels'), 'number')):
            r = subprocess.run([str(run), 'labels', *map(str, (t, t / 'watersheds.json', t / 'layer.zip', t / 'grid.tif', t / 'heights')), slopes, ','.join(map(str, rings)), 'zone', 'relief',
                ','.join(map(str, years)), str(centres), '8', 'lowest', 'both', 'count', str(hectares), weight, str(t / 'out.csv')], capture_output=True, text=True)
            print(r.stderr[:300], end=''); got = {r['uid']: r for r in csv.DictReader(open(t / 'out.csv'))} if r.returncode == 0 else {}
            for u, o in regions.items():
                f, (limit, sums) = landforms(o, g, own, heights, (east, south) if slopes == '-' else File(0, own, level), rings, True, None)
                text, size, _ = labels(o, files, own, lambda r, c: f[r, c], Real_ground(g), Real_ground(own), 0, False, True, hectares * 10**8, weight == 'number'); n += 1; below += size <= hectares * 10**8
                want = text.split(','); have = list(got.get(u, {}).values())[1:]; near = len(g.pixels(o)) + len(own.pixels(o))
                ok = len(have) == 28 and have[24:] == [str(limit), *(';'.join(map(str, sums[i:i+3])) for i in (0, 3, 6))] and all(have[k] == want[k]
                    and all(abs(int(x) - int(y)) <= near for i in (4, 5, 6) for x, y in zip(have[k + i].split(';'), want[k + i].split(';'), strict=True)) for k in (0, 8, 16)); wrong += not ok
    report(f'  watersheds from files, slopes from heights and from levels, {below} of them below the least area', wrong, n if 0 < below < n else 0)

if what == 'made': count, seed = (int(v) for v in rest + ['3000', '1'][len(rest):]); made(count, seed); through_files(seed)
else:
    import real; real.main(where, run, centres, report)
print('no fault' if not bad else f'{bad} checks failed'); sys.exit(bad > 0)
