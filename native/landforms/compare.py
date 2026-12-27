"""Compares the proved program with second.py on made-up maps, on SRTM and on FABDEM heights of Chintamani, with Earth
Engine's slopes of SRTM, and with the published landforms, which come from FABDEM. Ends with an error when the two
programs differ anywhere, or when the published map agrees less than README.md says.
usage: compare.py [made NUMBER | watersheds | tehsil | centre | touched]   (with rasterio; needs build.sh and the maps in
native/build). Without a part it runs all five, three at a time."""
import json, pathlib, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
import second
from second import landforms, NONE
here = pathlib.Path(__file__).resolve().parent; B = here.parent / 'build'; W = B / 'landforms/data'; W.mkdir(exist_ok=True)
RUN = B / 'landforms/run'; WHERE = ''        # WHERE: the start of the names of the files of this part
RADIUS = 6_371_010.0        # of Earth Engine's slopes, in metres: see README

def run(name, h, zones, widths, slopes=None, windows=None, rings=(5, 10, 62, 67), clip='zone', limit='relief', wrong=None):
    p = str(W / (WHERE + name)); np.asarray(h, '<i4').tofile(p + '.h'); np.asarray(zones, '<i4').tofile(p + '.z')
    open(p + '.w', 'w').writelines(f'{a} {b}\n' for a, b in widths)
    if slopes is not None: np.asarray(slopes, np.uint8).tofile(p + '.s')
    if windows is not None: open(p + '.l', 'w').writelines(' '.join(map(str, w)) + '\n' for w in windows)
    t = time.time()
    r = subprocess.run([RUN, *map(str, h.shape), p + '.h', p + '.z', p + '.w', '-' if slopes is None else p + '.s',
        '-' if windows is None else p + '.l', ','.join(map(str, rings)), clip, str(limit), p], capture_output=True, text=True)
    if wrong is not None:
        if r.returncode == 0 or wrong not in r.stderr: sys.exit(f'{name}: no error "{wrong}": {r.stderr}')
        return
    if r.returncode: sys.exit(f'{name}: {r.stderr}')
    t = time.time() - t; get = lambda e, d: np.fromfile(p + e, d).reshape(h.shape)
    lines = {int(a[0]): list(map(int, a[1:])) for a in (l.split() for l in r.stdout.splitlines())}
    return dict(classes=get('.classes', np.uint8), slopes=get('.slopes', np.uint8), small=get('.small', '<i8'), large=get('.large', '<i8'), lines=lines, time=t)

def agree(name, got, want, z, box, inside):
    y, x, m, n = box; cut = lambda k: got[k][y:y+m, x:x+n]
    for k in ('classes', 'small', 'large', 'slopes'):
        d = (cut(k) != want[k]) & inside
        if d.any(): sys.exit(f'{name}: {k} differ at {int(d.sum())} places, first {np.argwhere(d)[0]}: {cut(k)[d][0]} and {want[k][d][0]}')
    line = [int(inside.sum()), want['limit'], *want['sums']]
    if got['lines'][z] != line: sys.exit(f'{name}: sums or limit differ: {got["lines"][z]} and {line}')

def made(number):
    rng = np.random.default_rng(20261227); seen = set()
    for i in range(number):
        m, n = rng.integers(1, 40, 2); kind = i % 4
        h = rng.integers(-300, 300, (m, n)) * [1, 100, 3000, 0][kind] + [0, 50_000, 0, 700][kind]
        if i % 3 == 0: h = np.cumsum(h // 10, 1)
        h = np.clip(h, -100_000, 1_000_000); h[rng.random((m, n)) < [0, .05, .5][i % 3]] = [-32768 * 100, 1_000_001, -100_001][i % 3]
        if i % 7 == 0: h.flat[0] = 1_000_000; h.flat[-1] = -100_000
        zones = (rng.random((m, n)) < [1, .8, .4][i // 3 % 3]).astype(int)
        a, b, c, d = int(rng.integers(0, 4)), int(rng.integers(1, 4)), int(rng.integers(0, 12)), int(rng.integers(1, 9))
        rings = (a, a + b, c, c + d); clip = i % 2 == 0; limit = None if i % 5 else int(rng.integers(300, 3001))
        widths = [tuple(map(int, rng.integers(1, 60_000, 2))) for _ in range(m)]; name = 'made'
        level = None if i % 6 else rng.choice([0, 1, 2, 3, 4, 255], (m, n))
        got = run(name, h, zones, widths, level, None, rings, 'zone' if clip else 'all', 'relief' if limit is None else limit)
        want = landforms(h, zones == 1, widths, rings, clip, limit, level)
        agree(f'made-up map {i}', got, want, -1, (0, 0, m, n), zones == 1); seen |= set(np.unique(want['classes']).tolist())
    print(f'{number} made-up maps: no difference; classes seen {sorted(seen)}')

def windows(number):
    """Several zones on one map, each through its window. The slopes come from the map, and each row has its own widths."""
    rng = np.random.default_rng(8)
    for i in range(number):
        m, n = 24, 20; h = np.cumsum(rng.integers(-900, 900, (m, n)), 1); zones = np.zeros((m, n), int); lines = []
        for z, (y, x) in enumerate([(1, 1), (0, 11), (13, 0), (12, 12)], 1):
            a, b = rng.integers(3, 9, 2); zones[y:y+a, x:x+b] = np.where(rng.random((a, b)) < .8, z, 0); zones[y, x] = z; lines.append((z, y, x, a, b))
        widths = [(2000 * (y + 1), 1500 * (y + 1)) for y in range(m)]; clip = i % 2 == 0; rings = (0, 1, 1, 3)
        got = run('windows', h, zones, widths, None, lines, rings, 'zone' if clip else 'all')
        for z, y, x, a, b in lines:
            want = landforms(h, zones == z, widths, rings, clip); box = np.s_[y:y+a, x:x+b]
            agree(f'zones {i}, number {z}', got, {k: v[box] if isinstance(v, np.ndarray) else v for k, v in want.items()}, z, (y, x, a, b), (zones == z)[box])
    z, y, x, a, b = lines[-1]; last = np.argwhere(zones == z)[:, 0].max() - y
    run('windows', h, zones, widths, None, lines[:-1] + [(z, y, x, last, b)], rings, wrong='its window does not hold all of it')
    run('windows', h, zones, widths, None, lines[:-1], rings, wrong='it has no window')
    run('windows', h, zones, widths, np.full((m, n), 5), lines, rings, wrong='a level is from 0 to 4, or 255')
    print(f'{number} maps with four zones: no difference; a window that cuts its zone, a zone without a window and a level 5 are errors')

def chintamani():
    import rasterio
    E = B / 'pipelines/E'; d = rasterio.open(E / 'elevation.tif'); h = d.read(1).astype(np.int64) * 100; T = d.transform
    slope = rasterio.open(E / 'slope.tif').read(1); c = json.load(open(B / 'terrain/coarse.json')); raw = np.fromfile(B / 'terrain/coarse.bin', np.uint8)
    y0, x0 = round((T.f - c['y']) / c['dy']), round((c['x'] - T.c) / c['dx'])
    zones = np.zeros(h.shape, int); published = np.zeros(h.shape, np.uint8); windows = []
    for i, w in enumerate(c['windows'], 1):
        m, n = len(w['ground']), w['width']; v = raw[w['at']:w['at'] + m*n].reshape(m, n); y, x = y0 + w['row'], x0 + w['col']
        new = (v != 254) & (zones[y:y+m, x:x+n] == 0); zones[y:y+m, x:x+n][new] = i; published[y:y+m, x:x+n][new] = v[new]; windows.append((i, y, x, m, n))
    # The heights come from a grid of one second of arc, whose rows and columns are there once or twice.
    lat, lon = T.f + T.e * (np.arange(h.shape[0]) + .5), T.c + T.a * (np.arange(h.shape[1]) + .5)
    I, J = np.rint(-lat * 3600).astype(int), np.rint(lon * 3600).astype(int); north, I, J = I[0], I - I[0], J - J[0]
    fine, steep = np.full((I[-1]+1, J[-1]+1), NONE), np.zeros((I[-1]+1, J[-1]+1)); fine[np.ix_(I, J)] = h; steep[np.ix_(I, J)] = slope
    assert (fine != NONE).all() and (fine[np.ix_(I, J)] == h).all() and (steep[np.ix_(I, J)] == slope).all()
    second = np.radians(1 / 3600) * RADIUS * 1000
    fw = [(round(second * np.cos(np.radians((north + i) / 3600))), round(second)) for i in range(len(fine))]
    f = T.a * 3600; widths = [(round(second * f * np.cos(np.radians(a))), round(second * f)) for a in lat]
    return h, zones, published, windows, fine, fw, steep, I, J, widths

def moved_slopes(fine, fw, steep, I, J, tell):
    """The proved slopes on the grid of the heights, then on that of the map."""
    got = run('fine', np.where(fine == NONE, -10**9, fine), np.ones(fine.shape, int), fw, rings=(0, 1, 0, 2), limit=1000)
    level = (steep >= 5).astype(int) + (steep >= 6) + (steep >= 20); mine = got['slopes']; inner = np.zeros(fine.shape, bool); inner[1:-1, 1:-1] = True
    odd = (mine != level) & inner; far = max([min(abs(s - 5), abs(s - 6), abs(s - 20)) for s in steep[odd]], default=0)
    if tell: print(f"slopes on the grid of the heights: {int(inner.sum())} pixels, {int((mine[inner] == 4).sum())} undecided, {int(odd.sum())} with another level than Earth Engine's; "
          f"all of these within {far:.6f} degrees of a limit; {got['time']:.1f} s")
    if odd.sum() > 92 or far > .0001: sys.exit("the slopes agree less with Earth Engine's than before")
    return mine[np.ix_(I, J)]

def watersheds():
    h, zones, published, lines, fine, fw, steep, I, J, widths = chintamani(); moved = moved_slopes(fine, fw, steep, I, J, True)
    got = run('all', h, zones, widths, moved, lines)
    for z, y, x, m, n in lines:
        box = np.s_[y:y+m, x:x+n]; inside = zones[box] == z
        agree(f'watershed {z}', got, landforms(h[box], inside, widths[y:y+m], level=moved[box].astype(int)), z, (y, x, m, n), inside)
    k = [l[1] for l in got['lines'].values()]; ok = (published >= 1) & (published <= 11) & (zones > 0)
    print(f"114 watersheds, {int((zones > 0).sum())} pixels, each clipped alone: no difference from second.py; limit {min(k)} to {max(k)}; {int(((got['classes'] == 14)).sum())} without a landform; {got['time']:.1f} s")
    print(f"side note, SRTM against the published map of FABDEM: same landform {100*(got['classes'] == published)[ok].mean():.1f}%")

def tehsil():
    h, zones, published, lines, fine, fw, steep, I, J, widths = chintamani(); moved = moved_slopes(fine, fw, steep, I, J, False)
    y, x = np.argwhere(zones > 0).min(0) - 70; Y, X = np.argwhere(zones > 0).max(0) + 71; box = np.s_[y:Y, x:X]; inside = zones[box] > 0; got = {}
    for clip in ('zone', 'all'):
        t = got[clip] = run(clip, h[box], zones[box], widths[y:Y], moved[box], clip=clip)
        agree('tehsil, ' + clip, t, landforms(h[box], inside, widths[y:Y], clip=clip == 'zone', level=moved[box].astype(int)), -1, (0, 0, *inside.shape), inside)
        print(f"the tehsil as one zone, rings see {clip}: no difference from second.py; limit {t['lines'][-1][1]}; {t['time']:.1f} s")
    own = run('own', h[box], zones[box], widths[y:Y])
    level = second.slope_levels(np.where((h[box] >= -100_000) & (h[box] <= 1_000_000), h[box], NONE), widths[y:Y])
    k = own['lines'][-1][1]; t = got['zone']; small, large = (np.where(inside, t[n], NONE) for n in ('small', 'large'))
    want = second.classes(inside, second.places(small, second.sums(small), k), second.places(large, second.sums(large), k), small, large, level)
    if own['lines'] != t['lines'] or (own['classes'] != want)[inside].any(): sys.exit('from elevation alone: a class, a sum or the limit differs')
    if (own['slopes'] != level)[inside].any() or any((own[k] != got['zone'][k])[inside].any() for k in ('small', 'large')): sys.exit('from elevation alone: a difference')
    print(f"slopes from the same map, in one call: no difference from second.py; {own['time']:.1f} s")
    alone = run('alone', h, zones, widths, moved, lines)['classes'][box]; ok = (published[box] >= 1) & (published[box] <= 11) & inside
    a, b = got['zone']['classes'], got['all']['classes']
    print(f"side note, SRTM against the published map of FABDEM: same landform {100*(a == published[box])[ok].mean():.1f}%")
    print(f"the area changes classes: {100*(a != alone)[inside].mean():.2f}% of the pixels differ from the watersheds alone; rings that see beyond the tehsil change {100*(a != b)[inside].mean():.2f}%")

MERCATOR = 6_378_137.0
def published(touched):
    """The grids are fixed beforehand: that of the published map, and pixels of 30 m in EPSG:3857 counted from its origin."""
    import rasterio
    from rasterio.features import rasterize
    from rasterio.warp import transform_geom
    d = rasterio.open(B / 'pipelines/E/fabdem.tif'); metres = d.read(1).astype(float); H = np.rint(metres * 100).astype(int); T = d.transform
    print(f'FABDEM: every height is within {np.abs(metres * 100 - H).max():.4f} cm of a whole centimetre')
    c = json.load(open(B / 'terrain/coarse.json')); raw = np.fromfile(B / 'terrain/coarse.bin', np.uint8); pad = 100
    P = np.zeros((c['h'] + 2*pad, c['w'] + 2*pad), np.uint8); own = np.zeros(P.shape, int); number = {}
    for i, w in enumerate(c['windows'], 1):
        m, n = len(w['ground']), w['width']; v = raw[w['at']:w['at'] + m*n].reshape(m, n); b = np.s_[pad+w['row']:pad+w['row']+m, pad+w['col']:pad+w['col']+n]
        new = (v != 254) & (own[b] == 0); own[b][new] = i; P[b][new] = v[new]; number[w['uid']] = i
    lat, lon = c['y'] - c['dy'] * (np.arange(-pad, c['h']+pad) + .5), c['x'] + c['dx'] * (np.arange(-pad, c['w']+pad) + .5)
    sample = lambda a, o: H[np.ix_(np.floor((T.f - a) * 3600 + 1e-7).astype(int), np.floor((o - T.c) * 3600 + 1e-7).astype(int))]
    down = lambda a: -MERCATOR * np.log(np.tan(np.pi/4 + np.radians(a)/2)) / 30
    I, J = np.floor(down(lat)).astype(int), np.floor(MERCATOR * np.radians(lon) / 30).astype(int)
    y, x = np.arange(I[0]-2, I[-1]+3), np.arange(J[0]-2, J[-1]+3)
    mlat, mlon = np.degrees(2 * np.arctan(np.exp(-(y+.5)*30/MERCATOR)) - np.pi/2), np.degrees((x+.5)*30/MERCATOR)
    h, hm = sample(lat, lon), sample(mlat, mlon); side = 30_000 * RADIUS / MERCATOR
    degree = np.radians(1) * RADIUS * 1000
    ways = {'the published grid': (h, [(round(degree*c['dx']*np.cos(np.radians(a))), round(degree*c['dy'])) for a in lat], None),
            'the 30 m grid of EPSG:3857, on the ground': (hm, [(round(side*np.cos(np.radians(a))),)*2 for a in mlat], 1),
            'the 30 m grid of EPSG:3857, as if 30 m': (hm, [(30_000, 30_000)]*len(mlat), 1)}
    level = {}
    for name, (heights, widths, moved) in ways.items():
        s = run('slope', heights, np.ones(heights.shape, int), widths, rings=(0, 1, 0, 2), limit=1000)['slopes']; assert (s != 4).all()
        level[name] = s if moved is None else s[np.ix_(I - y[0], J - x[0])]
    outlines = json.load(open(B / 'india/watersheds.json'))['features']
    place = lambda dx, west, dy, north: rasterio.Affine(dx, 0, west, 0, -dy, north)
    tr = place(c['dx'], lon[0]-c['dx']/2, c['dy'], lat[0]+c['dy']/2); trm = place(30, x[0]*30, 30, -y[0]*30)
    ok = (P >= 1) & (P <= 11); theirs = P == 255; ground = [(30_000, 30_000)] * len(lat)
    drawn = lambda shape, like, t: rasterize([(shape, 1)], like.shape, transform=t, all_touched=touched) == 1
    def tell(what, out):
        right = out == P; gap = out == 14
        print(f"  {what}: same landform {100*right[ok].mean():.2f}%, where the published one is not 5 {100*right[ok & (P != 5)].mean():.2f}%; "
              f"without a landform {int(gap.sum())} here, {int(theirs.sum())} published, {int((gap & theirs).sum())} both", flush=True)
        return right[ok].mean()
    def whole(slope, metric=False):
        """Each watershed alone. A pixel in several of them has the class of the one that has it in the published map cut up by
        watershed, or of the last one in the file. With [metric] also the classes when mean, deviation and limit come from EPSG:3857."""
        out, last, other = (np.zeros(P.shape, np.uint8) for _ in range(3)); many = np.zeros(P.shape, int); least, most = np.full(P.shape, 99), np.zeros(P.shape, int)
        for f in outlines:
            i = number[f['properties']['uid']]; inside = drawn(f['geometry'], P, tr)
            a = np.argwhere(inside | (own == i)); (y0, x0), (y1, x1) = a.min(0), a.max(0) + 1; b = np.s_[y0:y1, x0:x1]; q = inside[b]
            got = run('one', h[b], q, ground[y0:y1], level[slope][b]); mine = own[b] == i
            want = landforms(h[b], q, None, level=level[slope][b].astype(int)); agree(f'FABDEM, watershed {i}', got, want, -1, (0, 0, y1-y0, x1-x0), q)
            out[b][mine] = got['classes'][mine]; last[b][q] = got['classes'][q]; many[b] += q
            least[b][q] = np.minimum(least[b], got['classes'])[q]; most[b][q] = np.maximum(most[b], got['classes'])[q]
            if metric:
                im = drawn(transform_geom('EPSG:4326', 'EPSG:3857', f['geometry']), hm, trm); a = np.argwhere(im); (v0, u0), (v1, u1) = a.min(0), a.max(0) + 1
                g = np.where(im, hm, NONE)[v0:v1, u0:u1]; k = second.relief_limit(second.sums(g)); s, l = (second.sums(second.positions(g, *r)) for r in ((5, 10), (62, 67)))
                z = second.classes(q, second.places(want['small'], s, k), second.places(want['large'], l, k), want['small'], want['large'], level[slope][b].astype(int)); other[b][q] = z[q]
        return out, last, other, many, least, most
    print(f'published landforms, {int(ok.sum())} pixels, each watershed alone, with {"every pixel the outline touches" if touched else "the pixels whose centre is inside"}; no difference between the two programs on:')
    if not touched:
        for slope in ways: tell(f'slope on {slope}', whole(slope)[0])
        return
    slope = list(ways)[1]; out, last, other, many, least, most = whole(slope, True)
    print(f'  {int((many > 1).sum())} pixels are touched by more than one outline')
    tell('a pixel that several outlines touch belongs to the watershed that has it in the published map', out)
    best = tell('it belongs to the last one in india/watersheds.json', last)
    tell('the same, with mean, deviation and limit from 30 m of EPSG:3857 (second.py alone)', other)
    got = run('tehsil', h, own > 0, ground, level[slope]); tell('the tehsil as one zone', got['classes'])
    for name, z in (('the last one', last), ('with EPSG:3857', other)):
        C = np.zeros((16, 12), int); np.add.at(C, (z[ok], P[ok]), 1); print(f'  {name}, rows: landforms 1 to 11 here, columns: published'); print(C[1:12, 1:])
    nine = P == 9; far = ok & (most > least + 1) & (most < 12); between = far & (P > least) & (P < most)
    print(f'  published class 9: {int(nine.sum())} pixels, {int((nine & (many > 1)).sum())} of them touched by several outlines, {int((nine & between).sum())} with a class below 9 in one '
          f'watershed and above 9 in another; {int((nine & ((least == 9) | (most == 9))).sum())} with 9 in one of them')
    print(f'  of {int(far.sum())} pixels whose classes in two watersheds are more than one apart, {int(between.sum())} have a published number strictly between the two')
    if not ((out == 14) == theirs).all(): sys.exit('other pixels are without a landform than in the published map')
    if best < .9935: sys.exit('the published map agrees less than before')

if __name__ == '__main__':
    PARTS = {'made': lambda: (made(int(sys.argv[2]) if len(sys.argv) > 2 else 600), windows(20)), 'watersheds': watersheds, 'tehsil': tehsil,
             'centre': lambda: published(False), 'touched': lambda: published(True)}
    if len(sys.argv) == 1:
        def part(name): t = time.time(); r = subprocess.run([sys.executable, __file__, name], capture_output=True, text=True); return name, r, time.time() - t
        with ThreadPoolExecutor(3) as pool:
            bad = 0
            for name, r, t in pool.map(part, ('touched', 'centre', 'tehsil', 'watersheds', 'made')): print(f'== {name}, {t:.0f} s\n{r.stdout}{r.stderr}', flush=True); bad += r.returncode != 0
        sys.exit(bad > 0)
    WHERE = sys.argv[1] + '-'
    if len(sys.argv) > 3: RUN = pathlib.Path(sys.argv[3]); WHERE = RUN.parent.name + '-'      # for breaks.py
    PARTS[sys.argv[1]]()
