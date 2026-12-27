"""Compares the proved program with second.py on made-up maps, on SRTM and on FABDEM heights of Chintamani, with Earth
Engine's slopes of SRTM, and with the published landforms, which come from FABDEM. Ends with an error when the two
programs differ anywhere, or when the published map agrees less than README.md says.
usage: compare.py [made NUMBER | real | published]   (with rasterio; needs build.sh and the maps in native/build)"""
import json, pathlib, subprocess, sys, time
import numpy as np
from second import landforms, ring, NONE
here = pathlib.Path(__file__).resolve().parent; B = here.parent / 'build'; W = B / 'landforms/data'; W.mkdir(exist_ok=True)
RUN = B / 'landforms/run'; MADE = 'made'
RADIUS = 6_371_010.0        # of Earth Engine's slopes, in metres: see README

def run(name, h, zones, widths, slopes=None, windows=None, rings=(5, 10, 62, 67), clip='zone', limit='relief'):
    p = str(W / name); np.asarray(h, '<i4').tofile(p + '.h'); np.asarray(zones, '<i4').tofile(p + '.z')
    open(p + '.w', 'w').writelines(f'{a} {b}\n' for a, b in widths)
    if slopes is not None: np.asarray(slopes, np.uint8).tofile(p + '.s')
    if windows is not None: open(p + '.l', 'w').writelines(' '.join(map(str, w)) + '\n' for w in windows)
    t = time.time()
    r = subprocess.run([RUN, *map(str, h.shape), p + '.h', p + '.z', p + '.w', '-' if slopes is None else p + '.s',
        '-' if windows is None else p + '.l', ','.join(map(str, rings)), clip, str(limit), p], capture_output=True, text=True)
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
        widths = [tuple(map(int, rng.integers(1, 60_000, 2))) for _ in range(m)]; name = MADE
        level = None if i % 6 else rng.choice([0, 1, 2, 3, 4, 255], (m, n))
        got = run(name, h, zones, widths, level, None, rings, 'zone' if clip else 'all', 'relief' if limit is None else limit)
        want = landforms(h, zones == 1, widths, rings, clip, limit, level)
        agree(f'made-up map {i}', got, want, -1, (0, 0, m, n), zones == 1); seen |= set(np.unique(want['classes']).tolist())
    print(f'{number} made-up maps: no difference; classes seen {sorted(seen)}')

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

def real():
    h, zones, published, windows, fine, fw, steep, I, J, widths = chintamani()
    ones = np.ones(fine.shape, int)
    got = run('fine', np.where(fine == NONE, -10**9, fine), ones, fw, rings=(0, 1, 0, 2), limit=1000)
    level = (steep >= 5).astype(int) + (steep >= 6) + (steep >= 20); mine = got['slopes']; inner = np.zeros(fine.shape, bool); inner[1:-1, 1:-1] = True
    odd = (mine != level) & inner
    print(f"slopes on the grid of the heights: {int(inner.sum())} pixels, {int((mine[inner] == 4).sum())} undecided, {int(odd.sum())} with another level than Earth Engine's; "
          f"all of these within {max([min(abs(s - 5), abs(s - 6), abs(s - 20)) for s in steep[odd]], default=0):.6f} degrees of a limit; {got['time']:.1f} s")
    moved = mine[np.ix_(I, J)]
    got = run('watersheds', h, zones, widths, moved, windows)
    for z, y, x, m, n in windows:
        box = np.s_[y:y+m, x:x+n]; inside = zones[box] == z
        agree(f'watershed {z}', got, landforms(h[box], inside, widths[y:y+m], level=moved[box].astype(int)), z, (y, x, m, n), inside)
    k = [l[1] for l in got['lines'].values()]
    print(f"114 watersheds, {int((zones > 0).sum())} pixels, each clipped alone: no difference from second.py; limit {min(k)} to {max(k)}; {int(((got['classes'] == 14)).sum())} without a landform; {got['time']:.1f} s")
    np.save(W / 'watersheds.npy', got['classes'])
    y, x = np.argwhere(zones > 0).min(0) - 70; Y, X = np.argwhere(zones > 0).max(0) + 71; box = np.s_[y:Y, x:X]
    for clip in ('zone', 'all'):
        t = run('tehsil', h[box], zones[box], widths[y:Y], moved[box], clip=clip); inside = zones[box] > 0
        agree('tehsil, ' + clip, t, landforms(h[box], inside, widths[y:Y], clip=clip == 'zone', level=moved[box].astype(int)), -1, (0, 0, *inside.shape), inside)
        print(f"the tehsil as one zone, rings see {clip}: no difference from second.py; limit {t['lines'][-1][1]}; {t['time']:.1f} s")
        full = np.zeros(h.shape, np.uint8); full[box] = t['classes']; np.save(W / f'tehsil_{clip}.npy', full)
    own = run('own', h[box], zones[box], widths[y:Y]); inside = zones[box] > 0
    agree('from elevation alone', own, landforms(h[box], inside, widths[y:Y]), -1, (0, 0, *inside.shape), inside)
    print(f"slopes from the same map, in one call: no difference from second.py; {own['time']:.1f} s")
    a, b, c = (np.load(W / f'{n}.npy') for n in ('watersheds', 'tehsil_zone', 'tehsil_all')); ok = (published >= 1) & (published <= 11) & (zones > 0)
    print(f"side note, SRTM against the published map of FABDEM: same landform {100*(a == published)[ok].mean():.1f}% for watersheds alone, {100*(b == published)[ok].mean():.1f}% for the tehsil as one")
    print(f"the area changes classes: {100*(a != b)[zones > 0].mean():.1f}% of the pixels differ between the two; rings that see beyond the tehsil change {100*(b != c)[zones > 0].mean():.2f}%")

MERCATOR = 6_378_137.0
def published():
    """The grids are fixed beforehand: that of the published map, and pixels of 30 m in EPSG:3857 counted from its origin."""
    import rasterio
    from rasterio.features import rasterize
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
    tr = rasterio.Affine(c['dx'], 0, lon[0]-c['dx']/2, 0, -c['dy'], lat[0]+c['dy']/2); ok = (P >= 1) & (P <= 11); results = {}
    ground = [(30_000, 30_000)] * len(lat)
    def whole(touched, slope):
        out = np.zeros(P.shape, np.uint8); differ = 0
        for f in outlines:
            i = number[f['properties']['uid']]; inside = rasterize([(f['geometry'], 1)], P.shape, transform=tr, all_touched=touched) == 1
            a = np.argwhere(inside | (own == i)); (y0, x0), (y1, x1) = a.min(0), a.max(0) + 1; b = np.s_[y0:y1, x0:x1]
            got = run('one', h[b], inside[b], ground[y0:y1], level[slope][b]); mine = own[b] == i
            agree(f'FABDEM, watershed {i}', got, landforms(h[b], inside[b], None, level=level[slope][b].astype(int)), -1, (0, 0, y1-y0, x1-x0), inside[b])
            out[b][mine] = got['classes'][mine]; differ += int(((own[b] != i) & inside[b]).sum())
        gap, theirs = out == 14, P == 255; right = (out == P)
        print(f"  clip to {'every pixel the outline touches' if touched else 'pixels with their centre inside'} ({differ} pixels more than published), slope on {slope}: "
              f"same landform {100*right[ok].mean():.2f}%, where the published one is not 5 {100*right[ok & (P != 5)].mean():.2f}%; "
              f"without a landform {int(gap.sum())} here, {int(theirs.sum())} published, {int((gap & theirs).sum())} both")
        return out
    a, b, s30 = ways
    print(f'published landforms, {int(ok.sum())} pixels, each watershed alone; no difference between the two programs on:')
    whole(False, a); whole(False, s30); whole(False, b); best = whole(True, b)
    any_ = own > 0; got = run('tehsil', h, any_, ground, level[b]); print(f"  the tehsil as one zone: same landform {100*(got['classes'] == P)[ok].mean():.2f}%, without a landform {int((got['classes'] == 14).sum())}")
    C = np.zeros((16, 12), int); np.add.at(C, (best[ok], P[ok]), 1); print('  rows: landforms 1 to 11 here, columns: published'); print(C[1:12, 1:])
    if not ((best == 14) == (P == 255)).all(): sys.exit('other pixels are without a landform than in the published map')
    if (best == P)[ok].mean() < .991: sys.exit('the published map agrees less than before')

if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if len(sys.argv) > 3: RUN = pathlib.Path(sys.argv[3]); MADE = 'made' + RUN.parent.name      # for breaks.py
    if what in ('made', 'all'): made(int(sys.argv[2]) if len(sys.argv) > 2 else 600)
    if what in ('real', 'all'): real()
    if what in ('published', 'all'): published()
