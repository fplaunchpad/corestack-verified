"""Soil code and slope bin of each pixel of the windows that `class-areas clip` writes.

Usage: layers.py PIXELS.json OUT. Reads the soil and slope that reference/inputs/land.py keeps in
native/build/inputs/raw, asks no server, and takes the source pixel under the centre of the 10 m pixel
and the same bins as land.py. Writes OUT.bin: for each watershed in the order of the uids, a byte of soil
code for each pixel, row by row, then a byte of slope bin for each. Not proved."""
import contextlib, json, pathlib, sys; sys.dont_write_bytecode = True
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'reference/inputs'))
import land
from common import SOIL, SRTM, RAW
class Offline:
    def __getattr__(self, name): return self
    def __call__(self, *a): return self
def no_server(name, get):
    path = RAW / name; assert path.exists(), f'{path} is missing: run reference/inputs/land.py'
    return json.loads(path.read_text())
land.cost = lambda ee, what: contextlib.nullcontext(); land.cached = no_server
def under(a, g, lon, lat):
    return a[((g[1] - lat) / g[3]).astype(int)[:, None], ((lon - g[0]) / g[2]).astype(int)[None, :]]
px = json.load(open(sys.argv[1])); x, y, dx, dy, w, h = (px[k] for k in ('x', 'y', 'dx', 'dy', 'w', 'h'))
box = [x, y - h * dy, x + w * dx, y]
soil, sg = land.fetch(Offline(), 'soil', Offline(), SOIL, box, 256)
slope, tg = land.fetch(Offline(), 'slope', Offline(), SRTM, box, 500)
with open(sys.argv[2] + '.bin', 'wb') as f:
    for v in sorted(px['windows'], key=lambda v: v['uid']):
        if not v['ground'] or not v['width']: continue   # no pixel centre is inside
        r = v['row'] + np.arange(len(v['ground'])); c = v['col'] + np.arange(v['width'])
        assert r.min() >= 0 and c.min() >= 0 and r.max() < h and c.max() < w, 'a watershed beyond the map'
        lon, lat = x + (c + .5) * dx, y - (r + .5) * dy
        s, d = under(soil, sg, lon, lat), under(slope, tg, lon, lat); t = np.tan(np.radians(d / 100))
        b = np.minimum(((1 - np.exp(-13.86 * t)) * land.BINS).astype(int), land.BINS - 1)
        assert s.min() >= 0 and s.max() < 256 and d.min() >= 0, 'soil or slope is missing'
        f.write(s.astype(np.uint8).tobytes()); f.write(b.astype(np.uint8).tobytes())
