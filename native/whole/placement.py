"""Looks up again, from the raw files, what the proof takes as given: the pixels of each watershed, the area
of a pixel of each row, soil code and slope bin, daily rain and evapotranspiration. It shares no code with
class-areas, layers.py or reference/inputs, so that a tile that is turned or shifted there would show.
Usage: placement.py BUILD, the folder native/build. Needs numpy, geopandas and shapely."""
import glob, json, math, pathlib, re, struct, sys, zlib
from concurrent.futures import ProcessPoolExecutor
import geopandas, numpy as np, shapely
N = pathlib.Path(sys.argv[1]).resolve(); RAW = N / 'inputs/raw'; DATA = N / 'whole/data'; YEARS = range(2017, 2026)

def tiff(year):
    d = (N / f'india/{year}.tif').read_bytes(); e = {b'MM': '>', b'II': '<'}[d[:2]]; o, = struct.unpack_from(e + 'I', d, 4); tag = {}
    for i in range(struct.unpack_from(e + 'H', d, o)[0]):
        k, kind, n = struct.unpack_from(e + 'HHI', d, o + 2 + 12*i); f = {2: 's', 3: 'H', 4: 'I', 12: 'd'}.get(kind); p = o + 10 + 12*i
        if f is None: continue
        if struct.calcsize(f)*n > 4: p, = struct.unpack_from(e + 'I', d, p)
        tag[k] = struct.unpack_from(f'{e}{n}{f}', d, p)
    w, h, tw, th = (tag[k][0] for k in (256, 257, 322, 323)); assert tag.get(317, (1,))[0] == 1 and tag[258][0] == 8 and tag[259][0] in (8, 32946)
    out = np.zeros((h, w), 'u1')
    for i, (a, n) in enumerate(zip(tag[324], tag[325], strict=True)):
        r, c = divmod(i, -(-w//tw)); part = out[r*th:(r + 1)*th, c*tw:(c + 1)*tw]
        part[:] = np.frombuffer(zlib.decompress(d[a:a + n]), 'u1').reshape(th, tw)[:part.shape[0], :part.shape[1]]
    return out, tag[34264]

def source(name): return [(*map(int, re.findall(r'-(\d+)', pathlib.Path(f).name)), np.array(next(iter(json.load(open(f)).values())))) for f in glob.glob(f'{RAW}/{name}-*.json')]
def under(tiles, x, y, dx, dy, lon, lat):
    r, c = np.floor((y - lat)/dy).astype(int), np.floor((lon - x)/dx).astype(int); out = np.full((len(r), len(c)), -1)
    for r0, c0, a in tiles:
        i, j = np.flatnonzero((r >= r0) & (r < r0 + a.shape[0])), np.flatnonzero((c >= c0) & (c < c0 + a.shape[1]))
        if len(i) and len(j): out[np.ix_(i, j)] = a[np.ix_(r[i] - r0, c[j] - c0)]
    assert out.min() >= 0; return out
def quad(lat):
    a, b = 6378137., 6356752.314245179; e = math.sqrt(1 - b*b/a/a); s = np.sin(np.radians(lat)); return b*b/2*(s/(1 - e*e*s*s) + np.arctanh(e*s)/e)

SHAPES = geopandas.read_file(f'zip://{N}/india/layer.zip').set_index('uid').geometry; UIDS = sorted(SHAPES.index)
WINDOWS = {w['uid']: w for w in json.load(open(DATA / 'pixels.json'))['windows']}
OFFSET = np.r_[0, np.cumsum([2*WINDOWS[u]['width']*len(WINDOWS[u]['ground']) for u in UIDS])]
def setup():
    global MAPS, SOIL, SLOPE
    MAPS = [tiff(y) for y in YEARS]; SOIL, SLOPE = source('soil'), source('slope')
def one(i):
    u = UIDS[i]; g = SHAPES[u]; w = WINDOWS[u]; m = MAPS[0][1]; assert all(t == m for _, t in MAPS); dx, dy, x, y = m[0], -m[5], m[3], m[7]
    a, b, c, d = g.bounds; cols = np.arange(int((a - x)/dx) - 1, int((c - x)/dx) + 2); rows = np.arange(int((y - d)/dy) - 1, int((y - b)/dy) + 2)
    inside = shapely.contains_xy(g, *np.meshgrid(x + (cols + .5)*dx, y - (rows + .5)*dy)); r, c = np.flatnonzero(inside.any(1)), np.flatnonzero(inside.any(0))
    rows, cols, inside = rows[r[0]:r[-1] + 1], cols[c[0]:c[-1] + 1], inside[r[0]:r[-1] + 1, c[0]:c[-1] + 1]; h, n = inside.shape
    assert (w['row'], w['col'], w['width'], len(w['ground'])) == (rows[0], cols[0], n, h), (u, 'another window')
    v = np.stack([np.where(inside, t[np.ix_(rows, cols)], 254) for t, _ in MAPS]); top = y - rows*dy; lon, lat = x + (cols + .5)*dx, y - (rows + .5)*dy
    slope = np.tan(np.radians(under(SLOPE, -180 - 1/7200, 60 + 1/7200, 1/3600, 1/3600, lon, lat)/100))
    layers = np.fromfile(DATA / 'layers.bin', 'u1', 2*h*n, offset=int(OFFSET[i])).reshape(2, h, n)
    days = [round(1000*z) for f in sorted(glob.glob(f'{RAW}/rain-*.json')) for z in next(r for r in json.load(open(f))['rows'] if r[0] == u)[1:]]
    p = next(f['properties'] for f in json.load(open(RAW / 'dgf.json'))['features'] if f['properties']['uid'] == u)
    et = [round(1000*json.loads(p[k])['ET']) for k in sorted(k for k in p if re.match(r'20\d\d-', k))]
    series = lambda name: np.fromfile(N / f'inputs/{name}.bin', '<i4').reshape(len(UIDS), -1)[i]
    pairs = {'pixels': (np.fromfile(DATA / 'pixels.bin', 'u1', v.size, offset=w['at']).reshape(v.shape), v),
             'areas': (np.array(w['ground']), np.rint(np.radians(dx)*(quad(top) - quad(top - dy))*1e4)),
             'soil': (layers[0], under(SOIL, -180.002170844, 90.002208316, 0.002245788210303053, 0.002245788210300429, lon, lat)),
             'slope': (layers[1], np.minimum(np.floor((1 - np.exp(-13.86*slope))*50), 49)),
             'rain': (series('rain_day'), np.array(days)), 'evapotranspiration': (series('et_fortnight'), np.array(et))}
    return {k: (a.size, int((a != b).sum()) if a.shape == b.shape else a.size) for k, (a, b) in pairs.items()}
if __name__ == '__main__':
    with ProcessPoolExecutor(4, initializer=setup) as pool: found = list(pool.map(one, range(len(UIDS))))
    bad = 0
    for k in found[0]:
        n, d = (sum(f[k][i] for f in found) for i in (0, 1)); bad += d; print(f'{k}: {len(found)} watersheds, {n} values, {d} differ')
    sys.exit(bad > 0)
