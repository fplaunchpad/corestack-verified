"""Chintamani: the cropland pixels of the proved program against those of reference/inputs/drought.py, over all 500 m pixels
and in each of the 114 watersheds. Asks no server. It needs native/build/inputs/raw and native/build/india."""
import contextlib, io, sys, time
from fractions import Fraction as F
import numpy as np
sys.dont_write_bytecode = True
from data import *
sys.path.insert(0, str(NATIVE.parent / 'reference/inputs'))
import common as C
def grid():
    """West, north, and half the width and height of a pixel in 10^-15 m, from the decimal numbers."""
    v = [F(repr(q)) * 10**15 for q in C.MODIS[1:]]; v[2] /= 2; v[3] /= 2
    assert all(q.denominator == 1 for q in v); return [int(q) for q in v]
def python():
    """What drought.py finds: cropland, years with data, the pixels of each watershed. Kept, as it takes a while."""
    kept = OUT / 'python.npz'; new = max((NATIVE.parent / 'reference/inputs' / f).stat().st_mtime for f in
        ('drought.py', 'common.py'))
    if not kept.exists() or kept.stat().st_mtime < new:
        with contextlib.redirect_stdout(io.StringIO()): import drought as D
        of = np.zeros((len(D.OF), D.w * D.h), bool)
        for i, o in enumerate(D.OF): of[i, o] = True
        np.savez(kept, crop=D.crop, seen=D.there.sum(0), of=of, images=(D.r0, D.c0, D.h, D.w), usual=D.usual,
            count=np.stack([D.count[y] for y in YEARS]))
    return np.load(kept)
def prepare(p):
    maps = [C.land_cover(y) for y in YEARS]; assert all(m[1] == maps[0][1] for m in maps)
    (OUT / 'real.bin').write_bytes(case([m[0] for m in maps], maps[0][1], grid(), p['images'])); return maps
def gaps(count, inside):
    """The pixels where the usual share of kharif is exactly that of the largest other class, and the
    smallest other difference."""
    valid = count[:, :, 1:].sum(2); level, near = [], 1.
    for i in np.flatnonzero(valid.min(0) > 0):
        mean = lambda *g: sum(F(int(count[y, i, list(g)].sum()), int(valid[y, i])) for y in range(8)) / 8
        k = mean(8, 10, 11); d = k - max(mean(g) for g in (1, 2, 3, 4, 5, 6, 7, 9, 12))
        if k and d == 0: level.append(int(i))
        elif inside[i]: near = min(near, abs(float(d)))
    return level, near
def rounded(count, pixels):
    """In how many seasons of the pixels the class of the area sown, by 75 and 85 percent of the usual, changes when the area is
    rounded to a whole percent first, as CoRE Stack stores it. See rule.md."""
    valid = count[:, :, 1:].sum(2); kharif = count[:, :, [8, 10, 11]].sum(2); level = lambda v: (v > 75) + (v >= 85); changed = 0
    for i in pixels:
        share = [F(int(k), int(v)) for k, v in zip(kharif[:, i], valid[:, i])]; mean = sum(share) / 8
        changed += sum(level(s / mean * 100) != level(round(s / mean * 100)) for s in share)
    return f'{changed} of {8 * len(pixels)}'
def nearest(images):
    """How near a centre comes to a line between two columns or rows of the images, in metres. The nearest in floating point are
    looked at again as fractions, by second.py."""
    import second as S
    m, frame = C.land_cover(2017); h, w = m.shape; g = grid(); out = []
    lat = frame[1] - (np.arange(h) + .5) * frame[3]; lon = frame[0] + (np.arange(w) + .5) * frame[2]
    x = (C.EARTH * np.radians(lon)[None] * np.cos(np.radians(lat))[:,
        None] - C.MODIS[1]) / C.MODIS_PX; y = (C.MODIS[2] - C.EARTH * np.radians(lat)) / C.MODIS_PX
    r, c = np.unravel_index(np.argmin(np.abs(x - np.round(x))), x.shape); q = int(np.argmin(np.abs(y - np.round(y))))
    px, _ = S.project(*S.centre(frame, int(r), int(c))); _, py = S.project(*S.centre(frame, q,
        0)); side = lambda v, n: min(v % n, n - v % n) / 1e15
    return f'{side(px - g[0], 2 * g[2]):.1e} m (columns) and {side(g[1] - py, 2 * g[3]):.1e} m (rows)'
if __name__ == '__main__':
    p = python(); prepare(p); t = time.time(); a, = answers(OUT / 'real.bin'); t = time.time() - t
    crop, seen, known = (np.array(a[k]) for k in ('cropland', 'seen', 'known')); of = p['of']; bad = 0
    print(f'{len(crop)} pixels of 500 m in {t:.1f} s: cropland {crop.sum()}, '
        f'no data {np.sum(seen == 0)}, data in some years only {np.sum((seen > 0) & (seen < 8))}')
    for what, x, y in (('cropland', crop, p['crop']), ('years with data', seen, p['seen']),
            ('map pixels with data', known, p['count'][:, :, 1:].astype(int).sum((0, 2)))):
        d = np.flatnonzero(x != y); bad += len(d); print(f'{what}: {len(d)} pixels differ', d[:10])
    level, near = gaps(p['count'].astype(int), of.any(0)); print('level with another class, exactly:', level,
        f'; the smallest other gap of usual shares in a watershed: {near:.1e}')
    np.savez(OUT / 'answer.npz', cropland=crop, seen=seen, known=known, images=p['images'],
        level=level); print('no centre in the images is nearer to a line than', nearest(p['images']))
    print('seasons in which rounding changes the class of the area sown:', rounded(p['count'].astype(int),
        np.flatnonzero(of.any(0) & (crop == 1))))
    lists = [np.array_equal(np.flatnonzero(o & (crop == 1)), np.flatnonzero(o & p['crop'])) for o in of]
    print(f'{sum(lists)} of {len(of)} watersheds have the same list; '
        f'{of.any(0).sum()} pixels are in one, {(crop[of.any(0)] == 1).sum()} of them cropland')
    print('least map pixels with data in a watershed pixel, all years:', known[of.any(0)].min(), '; median', int(np.median(known[of.any(0)])))
    print('least years with data in a watershed:', seen[of.any(0)].min(), '; least pixels of 10 m with data in a year:',
        p['count'][:, of.any(0), 1:].sum(2).min())
    bad += len(of) - sum(lists); sys.exit(bad > 0)
