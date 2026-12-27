"""Compares the proved program with a second one, with real maps, and with GDAL as CoRE Stack calls it.
usage: compare.py BUILD [random]     BUILD is native/build. With `random`, only made-up grids.
Needs numpy, and rasterio for the real maps. Exit status 1 when anything differs that must not."""
import json, pathlib, random, subprocess, sys, tempfile, time
from fractions import Fraction as F
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here))
import second
N = pathlib.Path(sys.argv[1]).resolve(); RUN = pathlib.Path(sys.argv[3]) if len(sys.argv) > 3 else N / 'regrid/run'
T = pathlib.Path(tempfile.mkdtemp()); bad = 0
def report(what, wrong, of): global bad; bad += bool(wrong); print(f'{what}: {wrong} of {of} differ', flush=True)
def run(*a): return subprocess.run([str(RUN), *map(str, a)], capture_output=True, text=True)
def sure(*a):
    r = run(*a)
    if r.returncode: raise SystemExit(f'{a}: {r.stderr}')
    return r.stdout
def token(v):
    """A number as the decimal one that a file's binary number is written as, where it is one, or as a fraction."""
    return repr(float(v)) if v == F(float(v)) and v.denominator > 1 else str(v)
def grid(rows, cols): return ','.join(token(F(v)) for v in (cols[0], -rows[0], cols[1], rows[1], cols[2], rows[2]))

# {1 Made-up grids}
def made_up(rng):
    """A source and a target direction. Many have centres on lines, touch at the ends, or miss each other."""
    step = rng.choice([F(1), F(3), F(1, 3), F(rng.randint(1, 50), rng.randint(1, 50)), F(rng.uniform(1e-5, .3))])
    s = (rng.choice([F(0), F(rng.randint(-60, 60), 7), F(rng.uniform(-180, 180))]), step, rng.randint(0, 9))
    ratio = rng.choice([F(1), F(1, 3), F(3), F(1, 2), F(2), F(5, 2), F(rng.randint(1, 20), rng.randint(1, 20))])
    size = rng.randint(0, 9); shift = rng.choice([F(0), F(1, 2), F(1), F(-1, 2), F(-2), F(rng.randint(-30, 30), 12), F(40), F(1, 10**20)])
    return s, (s[0] + shift * step, step * ratio, size)
def small(rng, h, w, few): return [[rng.choice(few) for _ in range(w)] for _ in range(h)]
def write(name, z): (T / name).write_bytes(bytes(v for r in z for v in r)); return T / name
rng = random.Random(5); wrong = dict.fromkeys(('sources', 'members', 'moved', 'most'), 0); lined = 0; count = 700
for n in range(count):
    (sr, tr), (sc, tc) = made_up(rng), made_up(rng); e = rng.choice(['first', 'last']); s, t = (sr, sc), (tr, tc)
    got = [[int(v) for v in l.split()] for l in sure('lists', e, grid(*s), grid(*t)).split('\n')]
    for k, (a, b) in enumerate(((sr, tr), (sc, tc))):
        wrong['sources'] += got[2 * k] != second.sources(e, a, b)
        cuts = got[2 * k + 1]; wrong['members'] += [list(range(p, q)) for p, q in zip(cuts, cuts[1:])] != second.members(e, a, b)
        lined += bool(set(second.lines(a)) & set(second.middles(b)))
    few = rng.choice([[3, 5], [1, 2, 3, 255], [1, 13, 254, 255], list(range(1, 14)) + [254, 255]])
    z, o = small(rng, sr[2], sc[2], few), small(rng, tr[2], tc[2], [1, 1, 255, 254])
    a, b = write('z', z), write('o', o); order = rng.sample(range(1, 15), rng.randint(1, 14))
    sure('move', e, a, grid(*s), b, grid(*t), T / 'm'); wrong['moved'] += (T / 'm').read_bytes() != bytes(v for r in second.move(e, z, s, o, t) for v in r)
    sure('most', e, ','.join(map(str, order)), a, grid(*s), b, grid(*t), T / 'm')
    wrong['most'] += (T / 'm').read_bytes() != bytes(v for r in second.most(e, order, z, s, o, t) for v in r)
print(f'{count} pairs of grids; in {lined} of {2 * count} directions a centre is on a line')
for k, v in wrong.items(): report(f'made-up grids, {k}', v, 2 * count if k in ('sources', 'members') else count)

# {1 Windows and other values}  Two years with different outlines, of which the first counts. Sources that begin north or
# south of the windows, and values above 65,535 and below 0.
wrong = dict.fromkeys(('windows', 'sheet'), 0); count = 120; seen = dict(south=0, large=0, outlines=0)
for n in range(count):
    whole = [(F(rng.choice([0, .1, -7.25, 13.717723546147155])), F(rng.choice([1, .25, 8.983152841195215e-05])), 12) for _ in 'rc']; e = rng.choice(['first', 'last'])
    s = tuple((a[0] + rng.choice([F(-2), F(0), F(5, 2), F(rng.randint(-9, 9), 4)]) * a[1], a[1] * rng.choice([F(1), F(3), F(5, 2)]), rng.randint(1, 6)) for a in whole)
    index = []; cover = b''; want = []; other = []
    z = small(rng, s[0][2], s[1][2], [1, 5, 13, 254, 255]); big = small(rng, s[0][2], s[1][2], [70_000, 65_536, 2**31 - 1, -1, -2**31, 3])
    for k in range(3):
        h, w = rng.randint(1, 5), rng.randint(1, 5); r, c = rng.randint(0, 12 - h), rng.randint(0, 12 - w)
        t = (whole[0][0] + r * whole[0][1], whole[0][1], h), (whole[1][0] + c * whole[1][1], whole[1][1], w)
        index.append(dict(uid=f'w{k}', row=r, col=c, width=w, at=len(cover), ground=[1] * h)); outlines = [small(rng, h, w, [3, 255, 254]) for _ in range(2)]
        cover += bytes(v for o in outlines for l in o for v in l); seen['outlines'] += [[v == 254 for v in l] for l in outlines[0]] != [[v == 254 for v in l] for l in outlines[1]]
        want += [v for l in second.move(e, z, s, outlines[0], t) for v in l]
        ys, xs = (second.sources(e, a, b) for a, b in zip(s, t)); other += [big[y][x] if y >= 0 and x >= 0 else -1 for y in ys for x in xs]; seen['south'] += s[0][0] > t[0][0]
    seen['large'] += max(other) > 65_535; (T / 'i.bin').write_bytes(cover)
    (T / 'i.json').write_text(json.dumps(dict(x=float(whole[1][0]), y=-float(whole[0][0]), dx=float(whole[1][1]), dy=float(whole[0][1]), w=12, h=12, years=[1, 2], windows=index)))
    sure('windows', e, write('z', z), grid(*s), T / 'i.json', T / 'i.bin', T / 'm'); wrong['windows'] += (T / 'm').read_bytes() != bytes(want)
    (T / 'b').write_bytes(b''.join(v.to_bytes(4, 'little', signed=True) for l in big for v in l))
    sure('sheet', e, T / 'b', grid(*s), T / 'i.json', T / 'm'); wrong['sheet'] += (T / 'm').read_bytes() != b''.join(v.to_bytes(4, 'little', signed=True) for v in other)
print(f"{3 * count} windows: for {seen['south']} the source begins south of the window, for {seen['outlines']} the outline changes by year; {seen['large']} of {count} sheets give a value above 65,535")
for k, v in wrong.items(): report(f'made-up windows, {k}', v, count)

ok = write('z', [[1, 2], [3, 4]]); one = '0,0,1,1,2,2'
refused = {'a grid from south to north': ('move', 'first', ok, '0,0,1,-1,2,2', '-', one), 'a step of 0': ('move', 'first', ok, '0,0,0,1,2,2', '-', one),
           'a map of another size': ('move', 'first', ok, '0,0,1,1,2,3', '-', one), 'an outline of another size': ('move', 'first', ok, one, ok, '0,0,1,1,3,3'),
           'a target from south to north': ('move', 'first', ok, one, '-', '0,0,1,-1,2,2'), 'code 0 in the list': ('most', 'first', '0,1', ok, one, '-', one),
           'code 15 in the list': ('most', 'first', '15', ok, one, '-', one), 'a code that is none': ('move', 'first', write('q', [[1, 77], [3, 4]]), one, '-', one),
           'a number that is none': ('move', 'first', ok, 'nan,0,1,1,2,2', '-', one)}
missed = [k for k, a in refused.items() if run(*a, T / 'no').returncode == 0 or (T / 'no').exists()]
if run('lists', 'first', '0,0,1,1,3,1000000000001', one).returncode == 0: missed.append('lists for 10^12 + 1 rows')
report('input that has to be refused', len(missed), len(refused) + 1); [print('  accepted:', k) for k in missed]

if 'random' in sys.argv: print('no fault' if not bad else f'{bad} checks failed'); sys.exit(bad > 0)

# {1 Real maps}
import math, numpy as np, rasterio
from rasterio.warp import reproject, Resampling
clock = time.time()
def took(): global clock; t = time.time() - clock; clock = time.time(); return f'{t:.1f} s'
with rasterio.open(N / 'terrain-scout/published/landforms.tif') as r: form, ft, crs = r.read(1), r.transform, r.crs
fh, fw = form.shape; clean = np.where((form >= 1) & (form <= 11), form, 255).astype('u1'); clean.tofile(T / 'form')
exact = lambda t, h, w: ((-F(t.f), -F(t.e), h), (F(t.c), F(t.a), w))
FORM = exact(ft, fh, fw); PIX = N / 'whole/data/pixels'
sure('windows', 'first', T / 'form', grid(*FORM), f'{PIX}.json', f'{PIX}.bin', T / 'fine'); s = took()
a, b = (np.fromfile(p, 'u1') for p in (T / 'fine', N / 'terrain/landform.bin')); report(f'landform of each 10 m pixel of the 114 watersheds ({s})', int((a != b).sum()) if a.size == b.size else a.size, b.size)
sure('windows', 'first', T / 'form', grid(*FORM), N / 'terrain/coarse.json', N / 'terrain/coarse.bin', T / 'own')
a, b = (np.fromfile(p, 'u1') for p in (T / 'own', N / 'terrain/coarse.bin')); report('landform of each 30 m pixel of the 114 watersheds', int((a != b).sum()) if a.size == b.size else a.size, b.size)
sure('windows', 'last', T / 'form', grid(*FORM), f'{PIX}.json', f'{PIX}.bin', T / 'last'); w_ = np.fromfile(T / 'last', 'u1') != np.fromfile(T / 'fine', 'u1'); report('`last` and `first` for landforms', int(w_.sum()), w_.size)
took()

# The labels, straight from the landforms of 30 m, against those that native/terrain gives from maps made elsewhere.
C = N / 'terrain/coarse'; V = N / 'terrain-vox'; choices = '2023,2024,2025', V / 'zone8.txt', '8', 'lowest', 'both', 'count', '400'
labels = lambda own, *a: ('labels', 'first', T / 'form', grid(*FORM), own, PIX, *a)
for weight in ('area', 'number'):
    took(); sure(*labels(C, *choices, weight, T / 'l')); s = took()
    subprocess.run([str(V / 'run'), 'maps', *map(str, (PIX, N / 'terrain/landform.bin', C, *choices, weight, T / 'k'))], check=True)
    a, b = ((T / k).read_text().split('\n')[1:-1] for k in 'lk'); report(f'labels and figures of the 114 watersheds, weight {weight}, against native/terrain ({s})', sum(p != q for p, q in zip(a, b)) + abs(len(a) - 114) + abs(len(b) - 114), 114)
published = {'terrain': ('cluster.json', 'terrainClusters'), 'plains': ('lulc_plain.json', 'LxP_cluster'), 'slopes': ('lulc_slope.json', 'LxS_cluster')}
import csv; rows = list(csv.DictReader(open(T / 'l')))
for k, (file, key) in published.items():
    p = {f['properties']['uid']: f['properties'] for f in json.loads((N / 'terrain-scout/published' / file).read_text())['features']}
    report(f'published {k} labels', sum(int(p.get(r['uid'], {}).get(key, -1)) != int(r[f'{k}_label']) for r in rows), len(rows))
moved = json.loads(pathlib.Path(f'{C}.json').read_text()); q = moved['windows'][0]; q['row'] += 3; (T / 'c.json').write_text(json.dumps(moved)); (T / 'c.bin').write_bytes(pathlib.Path(f'{C}.bin').read_bytes())
report('own window three rows further south, which has to be refused', int(run(*labels(T / 'c', *choices, 'area', T / 'no')).returncode == 0), 1); took()

# Soil and slope for the runoff.
px = json.loads(pathlib.Path(f'{PIX}.json').read_text()); ws = px['windows']
def tiles(name, x, y, dx, dy):
    """The tiles that are kept for this layer, as one map with its own exact grid."""
    got = {tuple(int(v) for v in p.stem.split('-')[1:]): np.array(next(iter(json.loads(p.read_text()).values())), 'i4') for p in (N / 'inputs/raw').glob(f'{name}-*.json')}
    r0, c0 = (min(k[i] for k in got) for i in (0, 1)); h, w = (max(k[i] + v.shape[i] for k, v in got.items()) - o for i, o in ((0, r0), (1, c0)))
    out = np.full((h, w), -1, '<i4')
    for (r, c), v in got.items(): out[r - r0:r - r0 + v.shape[0], c - c0:c - c0 + v.shape[1]] = v
    out.tofile(T / name); return grid((-y + r0 * dy, dy, h), (x + c0 * dx, dx, w))
SOIL = [F(v) for v in (-180.002170844, 90.002208316, .002245788210303053, .002245788210300429)]
SRTM = [F(-1296001, 7200), F(432001, 7200), F(1, 3600), F(1, 3600)]
given = np.fromfile(N / 'whole/data/layers.bin', 'u1'); layer = {}
for name, g in ('soil', SOIL), ('slope', SRTM):
    at = tiles(name, *g); sure('sheet', 'first', T / name, at, f'{PIX}.json', T / f'{name}.out'); layer[name] = np.fromfile(T / f'{name}.out', '<i4')
sizes = {w['uid']: w['width'] * len(w['ground']) for w in ws}; start = {}; n = 0
for w in ws: start[w['uid']] = n; n += sizes[w['uid']]
order = np.concatenate([np.arange(start[u], start[u] + sizes[u]) for u in sorted(sizes)]); place = np.cumsum([0] + [2 * sizes[u] for u in sorted(sizes)])
halves = [np.concatenate([given[p + k * sizes[u]:p + (k + 1) * sizes[u]] for p, u in zip(place, sorted(sizes))]) for k in (0, 1)]
bins = np.minimum(((1 - np.exp(-13.86 * np.tan(np.radians(layer['slope'] / 100)))) * 50).astype(int), 49)
report('soil code of each 10 m pixel', int((layer['soil'][order] != halves[0]).sum()), n); report(f'slope bin of each 10 m pixel (both {took()})', int((bins[order] != halves[1]).sum()), n)

# Whole maps, and GDAL as the local code calls it.
with rasterio.open(N / 'india/2023.tif') as r: cover, ct = r.read(1), r.transform
ch, cw = cover.shape; COVER = exact(ct, ch, cw); land = np.where((cover >= 1) & (cover <= 13), cover, 255).astype('u1'); land.tofile(T / 'land')
back = lambda p, h, w: np.fromfile(p, 'u1').reshape(h, w)
sure('move', 'first', T / 'form', grid(*FORM), '-', grid(*COVER), T / 'm'); s = took(); moved = back(T / 'm', ch, cw)
def gdal(z, a, b, shape, how, **k):
    out = np.full(shape, 255, 'u1'); reproject(z, out, src_transform=a, src_crs=crs, src_nodata=255, dst_transform=b, dst_crs=crs, dst_nodata=255, resampling=how, **k); return out
report(f'whole map of landforms against GDAL nearest ({s} for {ch * cw} pixels)', int((moved != gdal(clean, ft, ct, (ch, cw), Resampling.nearest)).sum()), ch * cw)
took(); codes = ','.join(map(str, range(1, 14))); sure('most', 'first', codes, T / 'land', grid(*COVER), '-', grid(*FORM), T / 'm'); s = took(); mode = back(T / 'm', fh, fw)
other = gdal(land, ct, ft, (fh, fw), Resampling.mode); inner = np.s_[2:-2, 2:-2]
y, x = (np.array(second.sources('first', b, a)) for a, b in zip(COVER, FORM))
def ways(r, i):
    v = np.bincount(land[np.ix_(np.flatnonzero(y == r), np.flatnonzero(x == i))].ravel(), minlength=256); v[255] = 0
    return (v == v.max()).sum() > 1
d = np.argwhere(mode[inner] != other[inner]) + 2; tied = sum(ways(r, i) for r, i in d)
report(f'most frequent class, 10 m to 30 m, against GDAL mode where no two classes have equally many ({s})', len(d) - tied, mode[inner].size); print(f'  {tied} pixels with a tie have another class: slivers of the neighbouring pixels decide there')
# On steps that fit exactly there are no slivers, and GDAL can be asked for the lowest code in a tie.
u = 2. ** -14; A_ = rasterio.transform.Affine; fit = np.full((fh, fw), 255, 'u1')
reproject(land, fit, src_transform=A_(u, 0, 0, 0, -u, 0), src_crs=crs, src_nodata=255, dst_transform=A_(3 * u, 0, -u, 0, -3 * u, u), dst_crs=crs, dst_nodata=255, resampling=Resampling.mode, MODE_TIES='MIN')
report('the same with ties, on steps that fit exactly and with MODE_TIES=MIN', int((mode[inner] != fit[inner]).sum()), mode[inner].size)

# There and back, and areas by class, on the 30 m pixels that are wholly in the 10 m map.
top, left = (next(k for k in range(9) if (v == k).sum() == 3) for v in (y, x)); h, w = (int(sum((v == k).sum() == 3 for k in range(v.max() + 1))) for v in (y, x))
inside = clean[top:top + h, left:left + w]; inside.tofile(T / 'inside'); FI = tuple((a[0] + o * a[1], a[1], n) for a, o, n in zip(FORM, (top, left), (h, w)))
fy, fx = int(np.flatnonzero(y == top)[0]), int(np.flatnonzero(x == left)[0]); CI = tuple((a[0] + o * a[1], a[1], 3 * n) for a, o, n in zip(COVER, (fy, fx), (h, w)))
sure('move', 'first', T / 'inside', grid(*FI), '-', grid(*CI), T / 'm'); fine = back(T / 'm', 3 * h, 3 * w)
report('each 30 m pixel in its nine 10 m pixels', int((fine != inside.repeat(3, 0).repeat(3, 1)).sum()), fine.size)
sure('most', 'first', codes, T / 'm', grid(*CI), '-', grid(*FI), T / 'n'); report('back to 30 m by the most frequent code', int((back(T / 'n', h, w) != inside).sum()), inside.size)
def ellipsoid(a, dx):
    s = np.sin(np.radians(-float(a[0]) - float(a[1]) * np.arange(a[2] + 1))); e = .0818191908426215; q = 6356752.314245179 ** 2 / 2 * (s / (1 - (e * s) ** 2) + np.arctanh(e * s) / e)
    return np.rint(np.radians(float(dx)) * (q[:-1] - q[1:]) * 1e4).astype('i8')
A, B = ellipsoid(FI[0], FI[1][1]), ellipsoid(CI[0], CI[1][1]); off = np.abs(A - 3 * B.reshape(-1, 3).sum(1)); worst = 0
for g in range(1, 14):
    p, q = int(((inside == g).sum(1) * A).sum()), int(((fine == g).sum(1) * B).sum()); limit = int(((inside == g).sum(1) * off).sum()); worst = max(worst, abs(p - q) / p if p else 0)
    if abs(p - q) > limit or 9 * (inside == g).sum() != (fine == g).sum(): report(f'area of landform {g}', 1, 1)
print(f'  areas by landform: at most {worst:.1e} of the area apart, within the law; a 30 m pixel and its nine parts differ by up to {off.max()} cm2')

# {1 Rain with the wrong edge}  Cells of 0.1 degree from -180 and 90, and the same moved as in issue 946.
centres = lambda a: a
true = ((F(-90), F(1, 10), 1800), (F(-180), F(1, 10), 3600)); said = ((true[0][0] + F(37, 1000), *true[0][1:]), (true[1][0] - F(14, 1000), *true[1][1:]))
def lists(s): l = sure('lists', 'first', grid(*s), grid(*COVER)).split('\n'); return np.array(l[0].split(), int), np.array(l[2].split(), int)
(r, c), (r_, c_) = lists(true), lists(said); python = [np.array(second.sources('first', a, b)) for a, b in zip(true, COVER)]
report('cells of rain for the rows and columns of the 10 m map, against second.py', int((python[0] != r).sum() + (python[1] != c).sum()), ch + cw)
p, q = (r != r_).mean(), (c != c_).mean(); print(f'  with the edges moved by 0.014 W and 0.037 S, {100 * p:.1f}% of the rows and {100 * q:.1f}% of the columns get another cell: {100 * (1 - (1 - p) * (1 - q)):.1f}% of the pixels')

# {1 A grid in metres}  EPSG:6933 as GEE_Manager.resample_raster calls GDAL, against exact places by pyproj.
try:
    from pyproj import Transformer
    from rasterio.warp import calculate_default_transform
    b = rasterio.transform.array_bounds(fh, fw, ft); t, w, h = calculate_default_transform(crs, 'EPSG:6933', fw, fh, *b, resolution=(25, 25))
    out = {}
    for tolerance in (.125, 0):
        out[tolerance] = np.zeros((h, w), 'u1'); reproject(clean, out[tolerance], src_transform=ft, src_crs=crs, dst_transform=t, dst_crs='EPSG:6933', resampling=Resampling.nearest, tolerance=tolerance)
    back_ = Transformer.from_crs('EPSG:6933', 'EPSG:4326', always_xy=True); mx, my = t.c + (np.arange(w) + .5) * t.a, t.f + (np.arange(h) + .5) * t.e
    lon, lat = back_.transform(mx, np.full(w, my[0]))[0], back_.transform(np.full(h, mx[0]), my)[1]
    i, j = np.floor((lon - ft.c) / ft.a).astype(int), np.floor((lat - ft.f) / ft.e).astype(int); good = ((j >= 0) & (j < fh))[:, None] & ((i >= 0) & (i < fw))[None]
    want = np.where(good, clean[j.clip(0, fh - 1)[:, None], i.clip(0, fw - 1)[None]], 0)
    for k, v in out.items(): print(f'  30 m to 25 m in EPSG:6933, GDAL with tolerance {k} against row and column by themselves: {int((v != want).sum())} of {want.size} differ')
    print(f'  {int((~good).sum())} target pixels without a source get 0')
except ImportError: print('  pyproj is not here: the grid in metres is not tried')
print('no fault' if not bad else f'{bad} checks failed'); sys.exit(bad > 0)
