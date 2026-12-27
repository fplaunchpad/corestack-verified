"""Writes the inputs of Chintamani for run.ml, in parts that can run side by side, real0.bin and so on: prepare.py [PARTS].
sky.bin has the same without the land cover maps, for joined_test.py. Asks no server. Not proved.

It needs native/build/inputs/raw and native/build/india, as reference/inputs/README.md says, and the images, the rain and
the bounds of the gamma distribution that native/indices/real.py puts together (native/build/indices/real.bin).

Of reference/inputs/drought.py only two results go in: which 500 m pixels are cropland, and the week of the onset."""
import contextlib, io, subprocess, sys; from fractions import Fraction as F; from pathlib import Path
import numpy as np
here = Path(__file__).resolve().parent; sys.dont_write_bytecode = True
sys.path[:0] = [str(here), str(here.parents[2] / 'reference/inputs')]
from data import *
import common as C
def walk(path):
    """The record and the tasks of real.bin, in the format of native/indices/data.py."""
    a = np.fromfile(path, '<i4'); at = 0
    def num():
        nonlocal at; at += 1; return int(a[at - 1])
    def arr():
        nonlocal at; n = num(); at += n; return a[at - n:at]
    def imgs(): return [arr() for _ in range(num())]
    assert num() == 1; r = dict(first_green=num()); num(); r.update(ndvi=imgs(), ndwi=imgs(), clear=imgs())
    r['first_water'] = num(); num()
    r.update(et=imgs(), pet=imgs()); r['first_rain'] = num(); num(); r['rain'] = imgs(); tasks = []
    while at < len(a):
        assert num() == 2; num(); year = num(); crop, cells, lo, hi = arr(), arr(), arr(), arr()
        cloudy, least, onset = num(), num(), num(); at += 4
        tasks.append((year, crop, cells, lo, hi))
    return r, tasks
def outline(shape):
    parts = [shape] if shape.geom_type == 'Polygon' else list(shape.geoms)
    return [[[(c[0], c[1]) for c in ring.coords] for ring in (p.exterior, *p.interiors)] for p in parts]
def grid():
    """West, north, and half the width and height of a pixel in 10^-15 m, from the decimal numbers."""
    _, x, y, dx, dy = C.MODIS; v = [F(repr(q)) * 10**15 for q in (x, y, dx / 1, dy / 1)]; v[2] /= 2; v[3] /= 2
    assert all(q.denominator == 1 for q in v); return [int(q) for q in v]
def ground(y, dx, dy, rows):
    """Square centimetres of a pixel of each row on the ellipsoid, as in native/areas/run.ml."""
    b, e = 6356752.314245179, 0.0818191908426215
    def q(lat): s = np.sin(np.radians(lat)); return b * b / 2 * (s / (1 - e * e * s * s) + np.arctanh(e * s) / e)
    lat = y - rows * dy; return np.round(np.radians(dx) * abs(q(lat) - q(lat - dy)) * 1e4).astype(np.int64)
def real():
    """The record, and a task for each watershed without its maps."""
    if not (NATIVE / 'build/indices/real.bin').exists():
        subprocess.run([sys.executable, str(NATIVE / 'indices/real.py')], check=True)
    r, seasons = walk(NATIVE / 'build/indices/real.bin')
    with contextlib.redirect_stdout(io.StringIO()): import drought as D
    r.update(grid=grid(), images=(D.r0, D.c0, D.h, D.w), rain_part=(D.q0, D.k0, D.qh, D.kw), cropland=D.crop.astype(int),
        cloudy_years=1, least=1)
    onset = np.fromfile(NATIVE / 'build/inputs/onset_week.bin', '<i4').reshape(9, 114); n = len(C.UIDS); tasks = []
    for i, (name, shape) in enumerate(zip(C.UIDS, C.shapes())):
        mine = seasons[i::n]; assert [s[0] for s in mine] == C.SEASONS
        tasks.append(dict(name=name, outline=outline(shape), seasons=[(s[0], s[3], s[4], int(onset[j, i])) for j,
            s in enumerate(mine)]))
    return r, tasks, D
def add_maps(tasks):
    """The published maps of 10 m, cut to the pixels whose centre is in the outline, by Shapely, -1 for any other."""
    shapes = C.shapes(); maps = {s: C.land_cover(s) for s in C.SEASONS}
    for i, t in enumerate(tasks):
        g = maps[2017][1]; h, w = maps[2017][0].shape; r, c = C.members(shapes[i], *g, w, h); a, b = r.min(), c.min()
        H, W = r.max() - a + 1, c.max() - b + 1
        t.update(width=W, ground=ground(g[1], g[2], g[3], np.arange(a, a + H)), maps=[])
        for s in C.SEASONS:
            v = np.full((H, W), -1, 'i1'); v[r - a, c - b] = maps[s][0][r, c]; t['maps'].append((s, v.ravel()))
if __name__ == '__main__':
    k = int(next((a for a in sys.argv[1:] if a.isdigit()), 3)); r, tasks, _ = real(); head = record(r)
    (OUT / 'sky.bin').write_bytes(head + b''.join(map(task, tasks))); add_maps(tasks)
    for p in range(k): (OUT / f'real{p}.bin').write_bytes(head + b''.join(map(task, tasks[p::k])))
