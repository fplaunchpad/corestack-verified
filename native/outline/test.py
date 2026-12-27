"""Compares the proved outlines with three other programs. Needs build.sh first, and rasterio, geopandas and
shapely. The parts run side by side. Usage: test.py [NUMBER OF RANDOM OUTLINES] [PROCESSES]

1. The 114 watersheds of Chintamani: class-areas clip, rasterio, and centres that lie exactly on an edge.
2. Random outlines with corners on centres, holes, slivers, touching and overlapping parts: an exact count in
   Python that uses another rule for the same answer, class-areas clip, and rasterio away from the edges.
3. How many of the 114 watersheds have no centre on coarse grids."""
import contextlib, io, json, pathlib, random, struct, subprocess, sys, tempfile, zipfile, zlib
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
import geopandas, numpy as np, shapely
from affine import Affine
from rasterio.features import rasterize
from shapely.geometry import MultiPolygon, Polygon, mapping
native = pathlib.Path(__file__).resolve().parent.parent; run = native/'build/outline/run'; india = native/'build/india'
clip = native/'class-areas'; data = native/'build/outline/data'; data.mkdir(exist_ok=True); bad = 0
def say(name, wrong, more=''):
    global bad; bad += int(wrong != 0); print(('ok    ' if not wrong else 'WRONG ')+name, more)

# {1 Exact arithmetic}  The unit is 1/2^110 of a degree, so that all numbers are whole.
def whole(x): v = F(x)*2**110; assert v.denominator == 1; return v.numerator
def rings(polygons): return [[[tuple(map(whole, p)) for p in r] for r in part] for part in polygons]
def inside(part, x, y):
    """The centre moved a little to the east, and very much less to the north, is on no edge and level with no
    corner. It is inside when an odd number of edges lie west of it."""
    x, y = x*2**400+2**200, y*2**400+1; odd = False
    for r in part:
        for (ax, ay), (bx, by) in zip(r, r[1:]+r[:1]):
            ax, ay, bx, by = (v*2**400 for v in (ax, ay, bx, by))
            if (ay < y) != (by < y):
                side = (x-ax)*(by-ay)-(y-ay)*(bx-ax); assert side
                odd ^= (side > 0) == (by > ay)
    return odd
def on_edge(part, x, y):
    return any((x-ax)*(by-ay) == (y-ay)*(bx-ax) and min(ax, bx) <= x <= max(ax, bx) and min(ay, by) <= y <= max(ay, by)
               for r in part for (ax, ay), (bx, by) in zip(r, r[1:]+r[:1]))
def crossings_on_centres(part, X, Y, dx, dy):
    """How often an edge runs through a centre, row by row, without a window."""
    n = 0
    for r in part:
        for (ax, ay), (bx, by) in zip(r, r[1:]+r[:1]):
            lo, hi = min(ay, by), max(ay, by)
            for k in range((2*(Y-hi)//dy-1)//2, (2*(Y-lo)//dy+1)//2+1):
                y = Y-(2*k+1)*dy//2
                if lo <= y <= hi:
                    if ay == by: n += any((2*x+dx-2*X) % (2*dx) == 0 for x in (ax, bx)) or (2*(ax-X)+dx)//(2*dx) != (2*(bx-X)+dx)//(2*dx)
                    else: q, e = (y-ay)*(bx-ax)+(ax-X)*(by-ay), by-ay; n += (2*q-dx*e) % (2*dx*e) == 0
    return n

# {1 Chintamani}
def windows(name):
    j = json.load(open(f'{data/name}.json')); b = np.fromfile(f'{data/name}.bin', 'u1'); n = len(j['years'])
    return j, {w['uid']: (w, b[w['at']:w['at']+n*w['width']*len(w['ground'])].reshape(n, len(w['ground']), w['width'])) for w in j['windows']}
def table(program, how, files, out):
    subprocess.run([program, how, *files, out], check=True, capture_output=True); return out.read_bytes()
def published():
    years = '2017,2018,2019,2020,2021,2022,2023,2024,2025'
    files = [india, india/'watersheds.json', india/'layer.zip', years]
    r = subprocess.run([run, 'clip', *files, data/'ours'], check=True, capture_output=True, text=True); print(r.stderr.strip())
    subprocess.run([clip, 'clip', *files, data/'clip'], check=True)
    same = all((data/f'ours.{e}').read_bytes() == (data/f'clip.{e}').read_bytes() for e in ('json', 'bin'))
    j, ours = windows('ours'); size = (data/'ours.bin').stat().st_size
    say('Chintamani, files of class-areas clip', not same, f'{len(ours)} watersheds, {size} values')
    say('Chintamani, table of class-areas ellipsoid', table(run, 'areas', files, data/'ours.csv') != table(clip, 'ellipsoid', files, data/'clip.csv'))
    subprocess.run([run, 'clip', *files, data/'json', 'json'], check=True, capture_output=True)
    _, short = windows('json'); layer = geopandas.read_file(f'zip://{india}/layer.zip').set_index('uid'); shape = layer.geometry
    pixels = other = ties = 0; moved = {}
    for uid, (w, a) in ours.items():
        a = a[0] != 254; h, n = a.shape; g = shape[uid]
        m = rasterize([(g, 1)], out_shape=(h, n), dtype='u1',
            transform=Affine(j['dx'], 0, j['x']+w['col']*j['dx'], 0, -j['dy'], j['y']-w['row']*j['dy'])) == 1
        pixels += int(a.sum()); other += int((a != m).sum())
        v, b = short[uid]; b = b[0] != 254; a_, b_ = {(r+w['row'], c+w['col']) for r, c in np.argwhere(a)}, {(r+v['row'], c+v['col']) for r, c in np.argwhere(b)}
        if a_ != b_: moved[uid] = len(a_-b_), len(b_-a_)
        X, Y, dx, dy = (whole(j[k]) for k in ('x', 'y', 'dx', 'dy'))
        for part in rings([[list(p.exterior.coords), *(list(i.coords) for i in p.interiors)] for p in getattr(g, 'geoms', [g])]):
            ties += crossings_on_centres(part, X, Y, dx, dy)
    say('Chintamani, rasterio', other, f'{pixels} pixels'); say('Chintamani, centres on an edge', ties)
    lost, new = (sum(m[k] for m in moved.values()) for k in (0, 1))
    print(f'      corners of watersheds.json, rounded to 8 decimals: {lost+new} pixels differ in {len(moved)} watersheds, {lost} lost and {new} new')
    print('      '+', '.join(f'{u} -{l}+{n}' for u, (l, n) in sorted(moved.items())))
    # The published areas of the crop classes 8 to 11 in hectares, on the sphere of the CoRE Stack function.
    for name, zones in (('layer.zip', ours), ('watersheds.json', short)):
        off = []
        for uid, (w, a) in zones.items():
            top = np.radians(j['y']-(w['row']+np.arange(a.shape[1]+1))*j['dy'])
            area = 6378137.**2*np.radians(j['dx'])*-np.diff(np.sin(top))/1e4
            for y in range(9):
                for field, code in (('single_kh', 8), ('single_no', 9), ('doubly_cr', 10), ('triply_cr', 11)):
                    column = field+{'single_kh': 'a', 'single_no': 'n', 'doubly_cr': 'o', 'triply_cr': 'o'}[field] if y == 0 else field+str(y-1)
                    off.append(abs((a[y] == code).sum(1)@area-layer[column][uid])*1e4)
        far = sum(d > 1 for d in off); line = f'{len(off)} areas, {far} differ by more than 1 square metre, the largest difference is {max(off):.6f}'
        if name == 'layer.zip': say('Chintamani, published crop areas with the corners of layer.zip', far, line)
        else: print('      with the corners of watersheds.json:', line)

# {1 Random outlines}
D = 2.0**-13; X, Y = 77.0, 13.0; SIZE = 24
def outline(rng):
    """Corners in quarters of a pixel, most of them on centres (2 in 4)."""
    q = lambda: rng.choice([4*rng.randint(0, SIZE-1)+2]*3+[rng.randint(0, 4*SIZE)])
    kind = rng.randrange(7); box = lambda a, b, c, d: [(a, b), (c, b), (c, d), (a, d)]
    if kind == 0: return kind, [[[(q(), q()) for _ in range(rng.randint(3, 9))]]]                  # crosses itself
    if kind == 1: return kind, [[box(q(), q(), q(), q())]]
    if kind == 2:                                                                                   # with holes
        return kind, [[box(2, 2, 94, 94), *([(q(), q()) for _ in range(rng.randint(3, 5))] for _ in range(rng.randint(1, 3)))]]
    if kind == 3:                                                                                   # a sliver
        a, b, c, d = q(), q(), q(), q(); return kind, [[[(a, b), (c, d), (c+rng.randint(-1, 1), d+rng.randint(-1, 1))]]]
    if kind == 4:                                                                                   # parts that touch
        a, b = sorted((q(), q())); m = q(); return kind, [[box(2, a, m, b)], [box(m, a, 94, b)], [[(2, b), (94, b), (m, 96)]]]
    if kind == 5: return kind, [[[(q(), q()) for _ in range(rng.randint(3, 6))]] for _ in range(2)]  # parts that overlap
    a = [(q(), q()) for _ in range(rng.randint(3, 7))]; return kind, [[a+a[:1]+[a[0]]*rng.randint(0, 2)]]  # repeated corners
def place(polygons, x=X, y=Y, d=D): return [[[(x+a*d/4, y-b*d/4) for a, b in r] for r in part] for part in polygons]
def answers(cases):
    with tempfile.NamedTemporaryFile('w', suffix='.json') as f:
        json.dump(cases, f); f.flush()
        return subprocess.run([run, 'cases', f.name], check=True, capture_output=True, text=True).stdout.splitlines()
def grid_of(line, size=SIZE, edge=3):
    """The answer as a square of pixels with [edge] more on each side."""
    r, c, w, *rows = line.split(' '); r, c, w = int(r), int(c), int(w); a = np.zeros((size+2*edge,)*2, bool)
    rows = [s for s in rows if s or not w]
    for i, s in enumerate(rows):
        for k, v in enumerate(s):
            if v == '1': a[r+i+edge, c+k+edge] = 1
    return a
def exact(polygons, x, y, d, size=SIZE, edge=3):
    parts = rings(polygons); a = np.zeros((size+2*edge,)*2, bool); t = a.copy(); X, Y, H = whole(x), whole(y), whole(d/2)
    for i in range(size+2*edge):
        for k in range(size+2*edge):
            cx, cy = X+(2*(k-edge)+1)*H, Y-(2*(i-edge)+1)*H
            a[i, k] = any(inside(p, cx, cy) for p in parts); t[i, k] = any(on_edge(p, cx, cy) for p in parts)
    return a, t
def tif(path, a):
    h, w = a.shape; t = np.zeros((512, 512), 'u1'); t[:h, :w] = a; tile = zlib.compress(t.tobytes())
    s = lambda k, v: (k, 3, 1, struct.pack('>HH', v, 0))
    tags = [s(256, w), s(257, h), s(258, 8), s(259, 8), s(262, 1), s(277, 1), s(322, 512), s(323, 512), (324, 4, 1, None),
            (325, 4, 1, struct.pack('>I', len(tile))), (34264, 12, 16, struct.pack('>16d', D, 0, 0, X, 0, -D, 0, Y, *[0]*7, 1)),
            (34735, 3, 16, struct.pack('>16H', 1, 1, 2, 3, 1024, 0, 1, 2, 1025, 0, 1, 1, 2048, 0, 1, 4326)), (42113, 2, 4, b'0.0\0')]
    at = 8+2+12*len(tags)+4; head = extra = b''; size = sum(len(v) for *_, v in tags if v and len(v) > 4)
    for k, ty, n, v in tags:
        if v is None: v = struct.pack('>I', at+size)
        if len(v) > 4: head += struct.pack('>HHII', k, ty, n, at+len(extra)); extra += v
        else: head += struct.pack('>HHI', k, ty, n)+v
    path.write_bytes(b'MM\0*'+struct.pack('>IH', 8, len(tags))+head+b'\0'*4+extra+tile)
def by_clip(program, zones):
    """The squares that a program with the command clip gives for outlines on one raster."""
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d); tif(d/'2017.tif', np.ones((SIZE, SIZE), 'u1'))
        shapes = [MultiPolygon([Polygon(p[0], p[1:]) for p in z]) if len(z) > 1 else Polygon(z[0][0], z[0][1:]) for z in zones]
        names = [f'z{i}' for i in range(len(zones))]
        geopandas.GeoDataFrame(dict(uid=names), geometry=shapes, crs=4326).to_file(d/'l.shp')
        json.dump(dict(type='FeatureCollection', features=[dict(type='Feature', properties=dict(uid=u), geometry=mapping(s)) for u, s in zip(names, shapes)]), open(d/'w.json', 'w'))
        prj = zipfile.ZipFile(india/'layer.zip'); prj = prj.read([n for n in prj.namelist() if n.endswith('.prj')][0])
        with zipfile.ZipFile(d/'l.zip', 'w') as z:
            for e in ('shp', 'dbf', 'shx'): z.write(d/f'l.{e}', f'l.{e}')
            z.writestr('l.prj', prj)
        subprocess.run([program, 'clip', d, d/'w.json', d/'l.zip', '2017', d/'o'], check=True, capture_output=True)
        j = json.load(open(d/'o.json')); b = np.fromfile(d/'o.bin', 'u1'); out = []
        for w in j['windows']:
            a = np.zeros((SIZE+6, SIZE+6), bool); h, n = len(w['ground']), w['width']
            if h and n: a[w['row']+3:w['row']+3+h, w['col']+3:w['col']+3+n] = b[w['at']:w['at']+h*n].reshape(h, n) != 254
            out.append(a)
        return out
def outlines_of(count): rng = random.Random(1); return [outline(rng) for _ in range(count)]
def made_up(count):
    zones = [place(z) for _, z in outlines_of(count)]
    ours = [grid_of(l) for l in answers([[X, Y, D, D, z] for z in zones])]; wrong = ties = gdal = tied = 0; differ = []
    for z, a, c in zip(zones, ours, by_clip(clip, zones)):
        e, t = exact(z, X, Y, D); wrong += int((a != e).sum()); ties += int(t.sum())
        assert t.any() == any(crossings_on_centres(p, whole(X), whole(Y), whole(D), whole(D)) for p in rings(z))
        if (a != c).any(): differ.append((int((a != c).sum()), int(((a != c) & ~t).sum())))
        shape = [(dict(type='Polygon', coordinates=[r+r[:1] for r in p]), 1) for p in z]
        m = rasterize(shape, out_shape=a.shape, transform=Affine(D, 0, X-3*D, 0, -D, Y+3*D), dtype='u1') == 1
        gdal += int(((a != m) & ~t).sum()); tied += int(((a != m) & t).sum())
    say('random outlines, exact count', wrong, f'{count} outlines, {ours[0].size*count} pixels, {sum(int(a.sum()) for a in ours)} inside, {ties} with the centre on an edge')
    print(f'      class-areas clip differs in {sum(d for d, _ in differ)} pixels of {len(differ)} outlines, {sum(o for _, o in differ)} of them with the centre on no edge')
    say('random outlines, rasterio, centres on no edge', gdal); print(f'      with the centre on an edge, rasterio differs in {tied} of {ties}')
    twice = [grid_of(l) for l in answers([[X, Y, D, D, z2] for z in zones for z2 in (
        [[r[::-1] for r in p] for p in z], [[r[1:]+r[:1] for r in p] for p in z[::-1]])])]
    say('the same drawn the other way, and from another corner', sum((a != twice[2*i]).any() or (a != twice[2*i+1]).any() for i, a in enumerate(ours)))
def near_centres(count):
    # The grid of the land cover maps, whose numbers are not short binary fractions, and corners near its centres.
    x, y, d = 77.86866377333249, 13.717723546147155, 8.983152841195215e-05; near = [place(z, x, y, d) for _, z in outlines_of(count)]
    ours = [grid_of(l) for l in answers([[x, y, d, d, z] for z in near])]; wrong = gdal = 0
    for z, a in zip(near, ours):
        wrong += int((a != exact(z, x, y, d)[0]).sum())
        gdal += int((a != (rasterize([(dict(type='Polygon', coordinates=[r+r[:1] for r in p]), 1) for p in z], out_shape=a.shape, transform=Affine(d, 0, x-3*d, 0, -d, y+3*d), dtype='u1') == 1)).sum())
    say('corners within rounding of the centres, exact count', wrong, f'{count} outlines'); print(f'      rasterio differs in {gdal} pixels')
def cut_squares(count):
    # Two outlines on both sides of a line from edge to edge of a square.
    rng = random.Random(2); lost = 0; cuts = []
    for _ in range(count):
        a, b = rng.randint(0, 96), rng.randint(0, 96)
        cuts += [[[[(0, 0), (a, 0), (b, 96), (0, 96)]]], [[[(a, 0), (96, 0), (96, 96), (b, 96)]]]]
    halves = [grid_of(l) for l in answers([[X, Y, D, D, place(z)] for z in cuts])]; full = np.zeros((SIZE+6,)*2, bool); full[3:-3, 3:-3] = 1
    for w, e in zip(halves[::2], halves[1::2]): lost += int((w & e).sum()+((w | e) != full).sum())
    level = [rasterize([(Polygon(place([[[(0, u), (96, u), (96, v), (0, v)]]])[0][0]), 1)], out_shape=(SIZE,)*2, transform=Affine(D, 0, X, 0, -D, Y), dtype='u1') for u, v in ((0, 42), (42, 96))]
    print(f'      a square of {SIZE} rows cut level through the centres of a row: rasterio gives {int((level[0] & level[1]).sum())} pixels to both halves')
    say('squares cut by a line, pixels lost or given twice', lost, f'{count} cuts')

# {1 Coarse grids}
def coarse():
    """Watersheds without a centre. The 500 m grid is that of MODIS, in metres on the sinusoidal projection; the corners are
    projected in rounded numbers. The other grids are in degrees."""
    earth, m = 6371007.181, 463.3127165279165; shape = list(geopandas.read_file(f'zip://{india}/layer.zip').geometry)
    metres = lambda p: np.stack([earth*np.radians(p[:, 0])*np.cos(np.radians(p[:, 1])), earth*np.radians(p[:, 1])], 1)
    for name, x, y, d, shapes in (('500 m, images', -20015109.354, 10007554.677003, m, [shapely.transform(g, metres) for g in shape]),
            ('0.05 degrees, rain', -180, 50, .05, shape), ('0.01 degrees', -180, 50, .01, shape), ('0.1 degrees', -180, 50, .1, shape)):
        w, _, _, n = (f(v) for f, v in zip((min, min, max, max), zip(*(g.bounds for g in shapes)))); w, n = x+(w-x)//d*d, y-(y-n)//d*d
        lines = answers([[w, n, d, d, [[[list(p) for p in r.coords] for r in [q.exterior, *q.interiors]] for q in getattr(g, 'geoms', [g])]] for g in shapes])
        k = [l.split(' ', 3)[3].count('1') for l in lines]; area = [g.area/d/d for g in shapes]
        print(f'      {name}: {k.count(0)} of {len(k)} watersheds without a centre, median {int(np.median(k))} pixels, smallest area {min(area):.2f} pixels')
def quietly(part):
    """The part's output and its number of wrong answers."""
    global bad
    bad = 0; name, *args = part; text = io.StringIO()
    with contextlib.redirect_stdout(text): globals()[name](*args)
    return text.getvalue(), bad
if __name__ == '__main__':
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 300; wrong = 0
    with ProcessPoolExecutor(int(sys.argv[2]) if len(sys.argv) > 2 else 4) as pool:
        for text, b in pool.map(quietly, [('published',), ('made_up', count), ('near_centres', count), ('cut_squares', count), ('coarse',)]): print(text, end=''); wrong += b
    sys.exit(min(wrong, 1))
