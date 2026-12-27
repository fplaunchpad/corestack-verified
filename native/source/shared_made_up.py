"""Made-up outlines, grids and rasters for the joined programs, and a second way to find the pixels of an outline. With fractions, so
that nothing is rounded. Written from the words of the README and of native/outline/outline_spec.ml; no part of the programs is used."""
import json, math, random, struct, subprocess, zipfile, zlib
from fractions import Fraction as F

def word(v):
    """A number as the case format has it: m/e for m * 2^e, or as a float."""
    if isinstance(v, str): return v
    v = F(v); assert F(float(v)) == v, v
    return float(v).hex()

def inside(region, x, y):
    """Even-odd in each part, and any part will do. A ray to the east; a corner on its line counts as south of it."""
    def odd(part):
        n = 0
        for ring in part:
            for (ax, ay), (bx, by) in zip(ring, ring[1:] + ring[:1]):
                if (ay > y) != (by > y) and ax + (y - ay) * (bx - ax) / (by - ay) > x: n += 1
        return n % 2 == 1
    return any(odd(p) for p in region)

class Grid:
    def __init__(s, x, y, dx, dy, across, down): s.x, s.y, s.dx, s.dy, s.across, s.down = x, y, dx, dy, across, down
    def centre(s, r, c): return s.x + (F(2 * c + 1, 2)) * s.dx, s.y - F(2 * r + 1, 2) * s.dy
    def holder(s, x, y): return math.floor((s.y - y) / s.dy), math.floor((x - s.x) / s.dx)      # the northern and western edge are its own
    def rows(s, region):
        """The rows whose centre is from the lowest corner on to below the highest one: those need an area."""
        ys = [p[1] for part in region for ring in part for p in ring]
        if not ys: return range(0)
        first = math.floor((s.y - max(ys)) / s.dy - F(1, 2)) + 1; last = math.floor((s.y - min(ys)) / s.dy - F(1, 2))
        return range(first, last + 1)
    def pixels(s, region):
        ps = [p for part in region for ring in part for p in ring]
        if not ps: return []
        lo = min(p[0] for p in ps), max(p[1] for p in ps); hi = max(p[0] for p in ps), min(p[1] for p in ps)
        (r0, c0), (r1, c1) = s.holder(*lo), s.holder(*hi)
        return [(r, c) for r in range(r0 - 1, r1 + 2) for c in range(c0 - 1, c1 + 2) if inside(region, *s.centre(r, c))]
    def words(s, twice=False):
        """With `twice`, each number m * 2^e is written as 2m * 2^(e - 1), which is the same number."""
        def even(v): n, d = F(v).numerator, F(v).denominator; return f'{2 * n}/{-d.bit_length()}'
        return ' '.join(map(even if twice else word, (s.x, s.y, s.dx, s.dy)))

def outline(rng, g):
    """One to three parts with up to two holes each. Corners are on quarters of a pixel, so many are on lines of centres, and some
    outlines go beyond the raster or are wholly outside it."""
    def ring(r, c, size):
        n = rng.choice([3, 4, 5]); return [(g.x + (c + F(rng.randint(-4 * size, 4 * size), 4)) * g.dx, g.y - (r + F(rng.randint(-4 * size, 4 * size), 4)) * g.dy) for _ in range(n)]
    def box(r, c, h, w): return [(g.x + b * g.dx, g.y - a * g.dy) for a, b in ((r, c), (r, c + w), (r + h, c + w), (r + h, c))]
    parts = []
    for _ in range(rng.randint(1, 3)):
        r, c = (rng.randint(-3, n + 2) if n < 24 else rng.randint(9, 15) for n in (g.down, g.across))
        if rng.random() < .5: part = [ring(r, c, rng.randint(1, 5))] + [ring(r, c, 1) for _ in range(rng.randint(0, 2))]
        else:
            h, w = rng.randint(1, 7), rng.randint(1, 7); part = [box(r, c, h, w)] + ([box(r + F(1, 2), c + F(1, 4), F(h, 2), F(w, 2))] if rng.random() < .6 else [])
        parts.append(part)
    return parts

def grid(rng, across=None, down=None):
    dx, dy = rng.choice([F(1), F(3, 4), F(1, 1024)]), rng.choice([F(1), F(5, 8), F(3, 1024)])
    return Grid(F(rng.randint(-99, 99), 8), F(rng.randint(-99, 99), 8), dx, dy, across or rng.choice([rng.randint(1, 9), 24]), down or rng.choice([rng.randint(1, 9), 24]))

class File:
    def __init__(s, year, g, values): s.year, s.g, s.values, s.extra, s.twice = year, g, list(values), 0, False
    def at(s, r, c): return s.values[r * s.g.across + c] if 0 <= r < s.g.down and 0 <= c < s.g.across else 255
    def words(s, g=None):
        v = s.values + [1] * s.extra if s.extra >= 0 else s.values[:s.extra]
        return f'{s.year} {(g or s.g).words(s.twice)} {s.g.across} {s.g.down} {len(v)} ' + ' '.join(map(str, v))

def region_words(region):
    out = [len(region)]
    for part in region:
        out.append(len(part))
        for ring in part: out.append(len(ring)); out += [word(v) for p in ring for v in p]
    return ' '.join(map(str, out))

class Ground:
    """An area for each of the rows, and some more on each side."""
    def __init__(s, rng, rows):
        spare = rng.randint(0, 2); s.first = (rows[0] if len(rows) else 0) - spare
        s.cells = [rng.choice([1, 7, 10**6, 999_983, 2 * 10**9]) if rng.random() < .3 else rng.randint(1, 10**6) for _ in range(len(rows) + 2 * spare)]
    def __getitem__(s, r): return s.cells[r - s.first]
    def words(s): return ' '.join(map(str, (s.first, len(s.cells), *s.cells)))

# {1 Files}  The same kinds of file as those of the real maps, so that the readers and the ground areas of the runners are tested too.
def tif(path, g, values):
    """One band of bytes in tiles of 512, as native/wcs.ml reads it."""
    wide, high = -(-g.across // 512), -(-g.down // 512); tiles = []
    for i in range(wide * high):
        t = bytearray(512 * 512); r0, c0 = 512 * (i // wide), 512 * (i % wide)
        for r in range(r0, min(r0 + 512, g.down)): row = bytes(values[r * g.across + c0:r * g.across + min(c0 + 512, g.across)]); t[512 * (r - r0):512 * (r - r0) + len(row)] = row
        tiles.append(zlib.compress(bytes(t)))
    n = len(tiles); at = 8; offsets = []
    for t in tiles: offsets.append(at); at += len(t)
    at += at % 2; extra = b''; tags = []
    def tag(k, kind, count, data):
        nonlocal extra
        if len(data) <= 4: v = data.ljust(4, b'\0')
        else: v = struct.pack('>I', at + len(extra)); extra += data + b'\0' * (len(data) % 2)
        tags.append(struct.pack('>HHI', k, kind, count) + v)
    for k, v in (256, g.across), (257, g.down), (258, 8), (259, 8), (262, 1), (277, 1), (322, 512), (323, 512): tag(k, 3, 1, struct.pack('>H', v))
    tag(324, 4, n, struct.pack(f'>{n}I', *offsets)); tag(325, 4, n, struct.pack(f'>{n}I', *map(len, tiles)))
    tag(34264, 12, 16, struct.pack('>16d', float(g.dx), 0, 0, float(g.x), 0, -float(g.dy), 0, float(g.y), *[0] * 7, 1))
    tag(34735, 3, 16, struct.pack('>16H', 1, 1, 2, 3, 1024, 0, 1, 2, 1025, 0, 1, 1, 2048, 0, 1, 4326)); tag(42113, 2, 4, b'0.0\0')
    body = b''.join(tiles); body += b'\0' * (len(body) % 2); directory = at + len(extra)
    path.write_bytes(b'MM\0*' + struct.pack('>I', directory) + body + extra + struct.pack('>H', len(tags)) + b''.join(tags) + b'\0' * 4)

def boundaries(folder, regions):
    """The outlines with rounded corners in watersheds.json, and with all their digits in layer.zip."""
    close = lambda part: [[*r, r[0]] for r in part]; rings = {u: [r for part in o for r in close(part)] for u, o in regions.items()}
    feature = lambda u, o: dict(type='Feature', properties=dict(uid=u), geometry=dict(type='MultiPolygon', coordinates=[[[[round(float(v), 8) for v in p] for p in r] for r in close(part)] for part in o]))
    (folder / 'watersheds.json').write_text(json.dumps(dict(type='FeatureCollection', features=[feature(*i) for i in regions.items()])))
    shp = b''; dbf = b'\3' + bytes(3) + struct.pack('<IHH', len(regions), 65, 21) + bytes(20) + b'uid'.ljust(11, b'\0') + b'C' + bytes(4) + bytes([20]) + bytes(15) + b'\r'
    for i, (u, rs) in enumerate(rings.items(), 1):
        points = [p for r in rs for p in r]; starts = [sum(map(len, rs[:k])) for k in range(len(rs))]
        body = struct.pack('<I4dII', 5, 0, 0, 0, 0, len(rs), len(points)) + struct.pack(f'<{len(rs)}I', *starts) + b''.join(struct.pack('<2d', *map(float, p)) for p in points)
        shp += struct.pack('>II', i, len(body) // 2) + body; dbf += b' ' + u.encode().ljust(20)
    head = struct.pack('>I', 9994) + bytes(20) + struct.pack('>I', (100 + len(shp)) // 2) + struct.pack('<II', 1000, 5) + bytes(64)
    with zipfile.ZipFile(folder / 'layer.zip', 'w') as z:
        z.writestr('a.shp', head + shp); z.writestr('a.dbf', dbf); z.writestr('a.prj', 'GEOGCS["WGS 84",AUTHORITY["EPSG","4326"]]')

def real_ground(g, r, sphere=False):
    """Square centimetres of a pixel of row [r], with Simpson's rule from its southern to its northern edge."""
    north, south = (math.radians(float(g.y - k * g.dy)) for k in (r, r + 1)); a = 6378137.; e2 = 0. if sphere else 0.0818191908426215 ** 2
    thin = lambda t: a * a * (1 - e2) * math.cos(t) / (1 - e2 * math.sin(t) ** 2) ** 2
    return round(math.radians(float(g.dx)) * (north - south) * (thin(north) + 4 * thin((north + south) / 2) + thin(south)) / 6 * 1e4)

class Real_ground:
    def __init__(s, g, sphere=False): s.g, s.sphere, s.known = g, sphere, {}
    def __getitem__(s, r):
        if r not in s.known: s.known[r] = real_ground(s.g, r, s.sphere)
        return s.known[r]

def world(rng):
    """A grid of 100 m near 13 N and 78 E, one of 300 m that is not in line with it, and 30 outlines. Numbers are as doubles hold them."""
    double = lambda v: F(float(v)); g = Grid(double(78.12345670004), double(13.45678910004), double(0.001), double(0.0010004), 40, 36)
    own = Grid(double(78.1229), double(13.4571), double(0.003), double(0.0030004), 14, 13)
    return g, own, {f'w{i}': [[[tuple(map(double, p)) for p in ring] for ring in part] for part in outline(rng, g)] for i in range(30)}
