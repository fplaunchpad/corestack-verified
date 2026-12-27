"""Made-up maps against second.py: test.py [CASES] [PROCESSES] [PROGRAM]. Counts how often each outcome occurs, and fails when one
of them does not occur, or when an answer differs."""
import collections, random, sys, tempfile; from concurrent.futures import ProcessPoolExecutor; from fractions import Fraction as F
import numpy as np
sys.dont_write_bytecode = True
from data import *
import second as S
FIRST = ['years', 'numbers', 'frames', 'bytes', 'poles', 'longitudes', 'place']
def world(rnd):
    """Eight small maps, and images of which each pixel holds a few map pixels. One centre lies on a line between columns, one on a
    line between rows, or 10^-15 m beside it."""
    h, w = rnd.randint(1, 14), rnd.randint(1, 16); wide, high = (rnd.choice([1 / 1024, 8.983152841195215e-05, .1, .37]) for _ in
        'ab')
    left, top = rnd.uniform(-180, 180 - w * wide), rnd.uniform(-70, 70)
    if rnd.random() < .2: top = high * (rnd.randrange(h) + .5)                              # rows on both sides of the equator
    frame = (left, top, wide, high)
    x, y = S.project(*S.centre(frame, rnd.randrange(h), rnd.randrange(w))); a, b = S.project(*S.centre(frame, 0,
        0)), S.project(*S.centre(frame, h, w))
    across, down = rnd.randint(1, 6), rnd.randint(1, 5)
    half_w, half_h = max(1, abs(b[0] - a[0]) // rnd.randint(1, 2 * across)), max(1, (a[1] - b[1]) // rnd.randint(1, 2 * down))
    row, col = rnd.choice([0, rnd.randint(-10**6, 10**6)]), rnd.choice([0, rnd.randint(-10**6, 10**6)])
    beside = rnd.choice([(0, 0), (0, 0), (1, 1), (-1, -1), (1, -1)])
    grid = (x + beside[0] - 2 * half_w * (col + rnd.randint(0, across)), y + beside[1] + 2 * half_h * (row + rnd.randint(0,
        down)), half_w, half_h)
    values = rnd.choice([[8, 6], [8, 10, 11, 6, 13], [8, 9, 12], [11, 7, 0], [0, 8, 1, 2, 3, 4, 5], list(range(14)),
        [8, 14, 255, 5], [9, 12, 13]])
    maps = []
    for _ in YEARS:
        m = np.array([[rnd.choice(values) for _ in range(w)] for _ in range(h)], 'u1').reshape(h, w)
        if rnd.random() < .25: m[:] = rnd.choice(values + [0])                              # the same everywhere, or no data
        if rnd.random() < .25: m[:, rnd.randrange(w):] = 0
        maps.append(m)
    if rnd.random() < .3: maps = [rnd.choice(maps[:2]) for _ in YEARS]
    return dict(maps=maps, frames=[frame] * 8, grid=grid, images=(row, col, down, across), years=list(YEARS))
def spoil(rnd, t):
    k = rnd.randrange(16); j = rnd.randrange(8); f = list(t['frames'][j]); m = t['maps'][j]; rows, cols = m.shape
    whole = lambda g: t.update(frames=[tuple(g)] * 8)
    if k == 0: t['maps'].pop(j); t['frames'].pop(j); t['years'].pop(j)
    if k == 1: t['years'][j] += rnd.choice([-1, 1])
    if k == 2: t['maps'].append(m); t['frames'].append(t['frames'][j]); t['years'].append(2025)
    if k == 3: t.update(maps=[], frames=[], years=[])
    if k == 4: f[rnd.choice([2, 3])] = rnd.choice([0., -.001]); whole(f)
    if k == 5: f[rnd.randrange(4)] = (rnd.choice([1, 3]), rnd.choice([-100, 101])); whole(f)
    if k == 6: q = rnd.randrange(4); f[q] = float(np.nextafter(f[q], 400)); t['frames'][rnd.randint(1, 7)] = tuple(f)
    if k == 7: t['maps'][rnd.randint(1, 7)] = np.zeros(rnd.choice([(rows + 1, cols), (rows, cols + 1)]), 'u1')
    if k == 8: t['maps'][j] = (rows, cols, m.tobytes()[1:])
    if k == 9: t['maps'][j] = (rows, cols, m.tobytes() + b'\x08')
    if k == 10: t['maps'] = [(0, cols, b'')] * 8
    if k == 11: f[1] = rnd.choice([90.5 + rows * f[3], 90.001, -90.2, -89.999, 180., 300., -300.]); whole(f)
    if k in (14, 15): f[0] = rnd.choice([-180.001, 179.999, 185., 360., -300., 1000.]); whole(f)
    if k in (12, 13):
        q = rnd.randrange(4); p = list(t['images']); p[q] = rnd.choice([10**6 + 1, -10**6 - 1]) if q < 2 else rnd.choice([0,
            10**4 + 1, -1]); t['images'] = tuple(p)
def on_lines(t):
    """How many centres lie just on a line between rows, and between columns."""
    out = collections.Counter(); g = t['grid']
    for r in range(t['maps'][0].shape[0]):
        for c in range(t['maps'][0].shape[1]):
            x, y = S.project(*S.centre(t['frames'][0], r, c))
            out['centre on a line between columns'] += (x - g[0]) % (2 * g[2]) == 0
            out['centre on a line between rows'] += (g[1] - y) % (2 * g[3]) == 0
    return out
def one(job):
    seed, program = job; rnd = random.Random(seed); seen = collections.Counter(); wrong = []; cases = []
    for _ in range(4):
        t = world(rnd)
        if rnd.random() < .3: spoil(rnd, t)
        cases.append(t)
    with tempfile.NamedTemporaryFile(dir=OUT, suffix='.cases') as f:
        for t in cases: f.write(case(t['maps'], t['frames'], t['grid'], t['images'], t['years']))
        f.flush(); got = answers(f.name, program)
    assert len(got) == len(cases)
    for o, t in zip(got, cases):
        why = S.refused(t['years'], t['maps'], t['frames'], t['images'])
        if why or 'refused' in o:
            w = min(why, key=FIRST.index) if why else None; seen[f'refused, {w}'] += 1; wrong += [(seed, o.get('refused'),
                w)] * (o != dict(refused=w)); continue
        want, where = S.cropland(t['maps'], t['frames'][0], t['grid'], t['images']); seen['answered'] += 1; seen += on_lines(t)
        wrong += [(seed, 'cropland')] * (o['cropland'] != [a for a, *_ in want]) + [(seed, 'seen')] * (o['seen'] !=
            [n for _, n, *_ in want])
        wrong += [(seed, 'known')] * (o['known'] != [k for _, _, k, _ in want])
        for a, n, known, level in want:
            seen['cropland' if a else 'other land' if n else 'never data'] += 1
            seen['level with another class'] += level; seen['data in some years only'] += 0 < n < 8
        seen['centre outside the images'] += sum(k is None for k in
            where.values()); seen['centre inside'] += sum(k is not None for k in where.values())
    return seen, wrong
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2000; k = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    program = sys.argv[3] if len(sys.argv) > 3 else OUT / 'run'
    seen = collections.Counter(); wrong = []
    with ProcessPoolExecutor(k) as pool:
        for s, w in pool.map(one, [(i, program) for i in range(n // 4)], chunksize=10): seen += s; wrong += w
    for name in sorted(seen): print(f'{seen[name]:8} {name}')
    need = ['answered', 'cropland', 'other land', 'never data', 'level with another class', 'data in some years only',
        'centre outside the images', 'centre inside',
            'centre on a line between columns', 'centre on a line between rows', *(f'refused, {c}' for c in FIRST)]
    missing = [name for name in need if not seen[name]]
    print('never occurred:', missing, '; differ:', wrong[:5], len(wrong)); sys.exit(bool(wrong or missing))
