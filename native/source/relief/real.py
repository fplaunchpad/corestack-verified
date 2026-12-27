"""The watersheds of Chintamani with the heights of FABDEM. Prepares the files for the joined program, and landforms of each
watershed by the finished runner of native/landforms for native/source/terrain. Used by test.py; needs rasterio and geopandas."""
import csv, json, math, pathlib, subprocess, sys
from collections import Counter
from fractions import Fraction as F
import numpy as np
RINGS = '5,10,62,67'; MERCATOR = 6_378_137.0; RADIUS = 6_371_010.0
PAD = 6      # pixels around the grid of the landforms: its own first and last ones need neighbours for the slope

def under(first, step, n, points):
    """The pixels of a line of n pixels that have the points, without rounding. Rows go with the numbers."""
    first, step = F(first), F(step); k = np.array([math.floor((F(p) - first) / step) for p in points]); assert (0 <= k).all() and (k < n).all(); return k

def inside(shape, x, y):
    """Even-odd in each part. The rows are lines from west to east, the columns are counted by the crossings to the east."""
    out = np.zeros((len(y), len(x)), bool)
    for part in getattr(shape, 'geoms', [shape]):
        odd = np.zeros(out.shape, bool)
        for ring in (part.exterior, *part.interiors):
            c = np.array(ring.coords)[:, :2]
            for (ax, ay), (bx, by) in zip(c, c[1:]):
                rows = np.flatnonzero((ay > y) != (by > y))
                if len(rows): odd[rows] ^= (ax + (y[rows] - ay) * (bx - ax) / (by - ay))[:, None] > x
        out |= odd
    return out

def main(where, run, centres, report):
    import geopandas, rasterio
    from rasterio.features import rasterize
    from rasterio.transform import from_origin
    out = where / 'source-relief'; data = out / 'data'; data.mkdir(exist_ok=True); T = where / 'terrain-scout/published'; P = str(data) + '/'
    d = rasterio.open(where / 'pipelines/E/fabdem.tif'); H = np.rint(d.read(1).astype(float) * 100).astype('<i4'); t = d.transform
    g = rasterio.open(T / 'landforms.tif'); m, n = g.shape; q = g.transform
    top = lambda t, a, b: ' '.join([*(float(v).hex() for v in (t.c, t.f, t.a, -t.e)), str(b), str(a)]).encode() + b'\n'
    (data / 'heights').write_bytes(top(t, *H.shape) + H.tobytes())
    x, y = (np.array([float(F(o) + F(2 * i + 1, 2) * F(s)) for i in range(-PAD, k + PAD)]) for o, s, k in ((q.c, q.a, n), (q.f, q.e, m)))
    heights = lambda lat, lon: H[np.ix_(under(-t.f, -t.e, H.shape[0], -np.asarray(lat)), under(t.c, t.a, H.shape[1], lon))]
    h = heights(y, x)
    def landforms(name, h, zone, widths, slopes, rings=RINGS, limit='relief'):
        p = P + name; h.astype('<i4').tofile(p + '.h'); zone.astype('<i4').tofile(p + '.z'); pathlib.Path(p + '.w').write_text(''.join(f'{a} {b}\n' for a, b in widths))
        if slopes is not None: slopes.astype(np.uint8).tofile(p + '.s')
        subprocess.run([where / 'landforms/run', *map(str, h.shape), p + '.h', p + '.z', p + '.w', '-' if slopes is None else p + '.s', '-', rings, 'zone', limit, p], check=True, stdout=subprocess.DEVNULL)
        return tuple(np.fromfile(p + e, np.uint8).reshape(h.shape) for e in ('.classes', '.slopes'))
    # Slopes on pixels of 30 m in EPSG:3857, counted from its origin, as Earth Engine has them for the published map.
    I = np.floor(-MERCATOR * np.log(np.tan(np.pi / 4 + np.radians(y) / 2)) / 30).astype(int); J = np.floor(MERCATOR * np.radians(x) / 30).astype(int)
    a, b = np.arange(I[0] - 1, I[-1] + 2), np.arange(J[0] - 1, J[-1] + 2)
    lat, lon = np.degrees(2 * np.arctan(np.exp(-(a + .5) * 30 / MERCATOR)) - np.pi / 2), np.degrees((b + .5) * 30 / MERCATOR); side = 30_000 * RADIUS / MERCATOR
    fine = heights(lat, lon); steep = landforms('slopes', fine, np.ones(fine.shape), [(round(side * math.cos(math.radians(v))),) * 2 for v in lat], None, '0,1,0,2', '1000')[1]
    level = steep[np.ix_(I - a[0], J - b[0])]; (data / 'levels').write_bytes(top(q, m, n) + level[PAD:-PAD, PAD:-PAD].tobytes())
    degree = math.radians(1) * RADIUS * 1000; widths = [(round(degree * q.a * math.cos(math.radians(v))), round(-degree * q.e)) for v in y]
    # Slopes on the grid of FABDEM itself, moved to that of the landforms.
    lat = [float(F(t.f) + F(2 * i + 1, 2) * F(t.e)) for i in range(H.shape[0])]
    steep = landforms('own', H, np.ones(H.shape), [(round(degree * t.a * math.cos(math.radians(v))), round(-degree * t.e)) for v in lat], None, '0,1,0,2', '1000')[1]
    moved = steep[np.ix_(under(-t.f, -t.e, H.shape[0], -y), under(t.c, t.a, H.shape[1], x))]
    for name, at, n_ in (('columns', under(t.c, t.a, H.shape[1], x), n), ('rows', under(-t.f, -t.e, H.shape[0], -y), m)):
        print(f'  {name} of the landforms: {n_}, {int((at[PAD + 1:PAD + 1 + n_] - at[PAD - 1:PAD - 1 + n_] == 1).sum())} of them with the same height on one side as below')
    shapes = geopandas.read_file(where / 'india/layer.zip'); gaps = {}; tally = Counter()
    # The land cover's own grid. Its pixels with their centre in the outline, and the pixels of the landforms that hold those centres.
    k = rasterio.open(where / 'india/2023.tif'); fine_t = k.transform; near = lambda o, step, i: float(F(o) + F(2 * i + 1, 2) * F(step))
    def below(shape, zone, r0, c0):
        """Adds the pixels under the land cover to the zone, whose first pixel is ([r0], [c0]) of the grid with [PAD]."""
        w, s, e, u = shape.bounds; a0, a1 = (int((fine_t.f - v) / -fine_t.e) for v in (u, s)); b0, b1 = (int((v - fine_t.c) / fine_t.a) for v in (w, e))
        a, b = range(a0 - 2, a1 + 3), range(b0 - 2, b1 + 3); fy, fx = (np.array([near(o, d, i) for i in l]) for o, d, l in ((fine_t.f, fine_t.e, a), (fine_t.c, fine_t.a, b)))
        i, j = np.nonzero(inside(shape, fx, fy)); rows = np.array([math.floor((F(v) - F(q.f)) / F(q.e)) for v in fy]); cols = np.array([math.floor((F(v) - F(q.c)) / F(q.a)) for v in fx])
        out = zone.copy(); out[rows[i] + PAD - r0, cols[j] + PAD - c0] = True; return out
    # The zone of the joined program, and for the levels two others: `centre` has the pixels with their centre in the outline, and
    # `touched` all that the outline touches. A pixel that is asked for and is not in the zone has no landform there.
    pixels = dict.fromkeys(('joined', 'centre', 'touched'), 0)
    for way in ('levels', 'heights'):
        gaps[way] = 0; kinds = ('joined', 'centre', 'touched') if way == 'levels' else ('joined',)
        for kind in (*kinds, 'apart'): (data / f'{way}-{kind}').mkdir(exist_ok=True)
        for uid, shape in zip(shapes['uid'], shapes.geometry):
            w, s, e, u = shape.bounds; r0, r1 = (int((q.f - v) / -q.e) for v in (u, s)); c0, c1 = (int((v - q.c) / q.a) for v in (w, e)); r0 += PAD - 3; c0 += PAD - 3; r1 += PAD + 4; c1 += PAD + 4
            assert r0 >= 0 and c0 >= 0 and r1 <= len(y) and c1 <= len(x); k = np.s_[r0:r1, c0:c1]; centre = inside(shape, x[c0:c1], y[r0:r1]); wide = below(shape, centre, r0, c0)
            touched = rasterize([shape], out_shape=centre.shape, transform=from_origin(q.c + (c0 - PAD) * q.a, q.f + (r0 - PAD) * q.e, q.a, -q.e), all_touched=True).astype(bool)
            for kind in (*kinds, *(['apart'] if way == 'heights' else [])):
                zone = dict(joined=wide, apart=wide, centre=centre, touched=touched | wide)[kind]; asked = zone | wide
                f = landforms('one', h[k], zone, widths[r0:r1], level[k] if way == 'levels' else moved[k] if kind == 'joined' else None)[0]; f = np.where(zone, f, np.where(asked, 14, 0))
                # `apart` has slopes from the heights one pixel of the landforms away, which are on another grid than the landforms.
                if way == 'heights':
                    if kind == 'joined': mine = f; published = landforms('one', h[k], zone, widths[r0:r1], level[k])[0]; tally['pixels'] += int(zone.sum()); tally['slopes'] += int((level[k] != moved[k])[zone].sum()); tally['landforms'] += int((published != f)[zone].sum())
                    else: tally['apart'] += int((mine != f)[zone].sum())
                if kind == 'joined': gaps[way] += int(((f == 14) & centre).sum())
                if way == 'levels': pixels[kind] += int(zone.sum())
                z = np.argwhere(asked); (i, j), (a1, b1) = z.min(0), z.max(0) + 1; f = f[i:a1, j:b1]; assert r0 + i >= PAD and c0 + j >= PAD
                (data / f'{way}-{kind}/{uid}.map').write_bytes(f'{r0 + i - PAD} {c0 + j - PAD} {a1 - i} {b1 - j}\n'.encode() + np.where(f == 0, 15, f).astype(np.uint8).tobytes())
    read = lambda name: {r['uid']: r for r in csv.DictReader(open(out / f'{name}.csv'))}
    first = where / 'india', where / 'india/watersheds.json', where / 'india/layer.zip', T / 'landforms.tif'; choices = '2023,2024,2025', centres, '8', 'lowest', 'both', 'count', '400'
    for way in ('levels', 'heights'):
        slopes = data / 'levels' if way == 'levels' else '-'
        for weight in ('area', 'number'):
            jobs = [subprocess.Popen(list(map(str, a))) for a in (
                (run, 'labels', *first, data / 'heights', slopes, RINGS, 'zone', 'relief', *choices, weight, out / f'joined-{way}-{weight}.csv'),
                (run, 'given', *first, data / f'{way}-joined', *choices, weight, out / f'given-{way}-{weight}.csv'))]
            if any([j.wait() for j in jobs]): raise SystemExit('a runner stopped')
            a, b = read(f'joined-{way}-{weight}'), read(f'given-{way}-{weight}')
            report(f'slopes from {way}, weight {weight}: figures of the 114 watersheds against the finished parts', sum(a.get(u, {}).get(c) != v for u, r in b.items() for c, v in r.items()) + abs(len(a) - 114), 114 * 25)
        none = sum(int(r['terrain_total']) - int(r['terrain_whole']) for r in a.values()); k = [int(r['limit']) for r in a.values()]
        report(f'  pixels without a kind of terrain, {none} here, against the maps', abs(none - gaps[way]), sum(int(r['terrain_total']) for r in a.values())); print(f'  limits {min(k)} to {max(k)}; pixels of the zones, of them with a landform, with 13, with 14: ' + ', '.join(str(sum(int(r[c]) for r in a.values())) for c in ('zone', 'formed', 'untold', 'without')))
        for kind, (file, key) in dict(terrain=('cluster.json', 'terrainClusters'), plains=('lulc_plain.json', 'LxP_cluster'), slopes=('lulc_slope.json', 'LxS_cluster')).items():
            p = {f['properties']['uid']: f['properties'] for f in json.loads((T / file).read_text())['features']}
            other = [(u, int(p.get(u, {}).get(key, -1)), int(r[f'{kind}_label']), r[f'{kind}_same_unrounded']) for u, r in a.items()]; other = [o for o in other if o[1] != o[2]]
            print(f'  for the record, published {kind} labels: {len(other)} of {len(a)} are another here ' + '; '.join(f'{u} {p} -> {q}' for u, p, q, _ in other), flush=True)
    # What the choice of the zone and of the slopes changes, by area.
    print(f'  pixels of the zones: {pixels}')
    print(f"  slopes of the grid of the heights against those one pixel of the landforms apart: {tally['apart']} of {tally['pixels']} pixels of the zones have another landform; "
          f"against those of the published map: {tally['slopes']} have another level and {tally['landforms']} another landform")
    subprocess.run(list(map(str, (run, 'given', *first, data / 'heights-apart', *choices, 'area', out / 'apart-heights-area.csv'))), check=True)
    for kind in ('centre', 'touched'): subprocess.run(list(map(str, (run, 'given', *first, data / f'levels-{kind}', *choices, 'area', out / f'{kind}-levels-area.csv'))), check=True)
    cells = lambda r, c: [int(v) for v in r[c].split(';')]; names = [f'{k}_{v}' for k in ('terrain', 'plains', 'slopes') for v in ('parts', 'whole')]
    total = lambda r: (int(r['plains_whole']) + int(r['slopes_whole'])) / 1e10
    for text, a, b in (('zone `centre`', 'joined-levels', 'centre-levels'), ('zone `touched`', 'joined-levels', 'touched-levels'), ('slopes `apart`', 'joined-heights', 'apart-heights'), ('slopes of the published map', 'joined-heights', 'joined-levels')):
        a, b = read(f'{a}-area'), read(f'{b}-area')
        changed = sum(p != q for u in a for c in names for p, q in zip(cells(a[u], c), cells(b[u], c))); of = sum(len(cells(r, c)) for r in a.values() for c in names)
        share = max(abs(p - q) for u in a for c in ('terrain', 'plains', 'slopes') for p, q in zip(cells(a[u], f'{c}_shares'), cells(b[u], f'{c}_shares'))) / 100
        labels = [(u, c) for u in a for c in ('terrain', 'plains', 'slopes') if a[u][f'{c}_label'] != b[u][f'{c}_label']]
        print(f'  {text} against the joined program: {changed} of {of} areas and {len(labels)} of {3 * len(a)} labels are others {labels}, a share moves by up to {share} points; divisors of plains and slopes together, km2: {[round(sum(map(total, t.values())), 2) for t in (a, b)]}', flush=True)
