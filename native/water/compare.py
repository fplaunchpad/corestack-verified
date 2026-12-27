#!/usr/bin/env python3
"""Compares the proved program with the second program of reference/water, on every result.

    compare.py [COUNT] [SEED] [PROGRAM]

The inputs: the real ones for Chintamani (pixels with both values of `split` and other arguments, and the
published layer), COUNT random small ones, and every refused input of cases.py with its neighbours that
pass. An input whose tables have the wrong shape cannot be written in the format of the program. Those are
counted and left out. A land cover code that needs more than 63 bits is written as 255: both mean no data. Exits with an error if a number differs, or if one side refuses and the other does not.
"""
import collections, concurrent.futures as cf, copy, pathlib, random, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0, str(root / 'reference/water'))
import cases, second

def text(kind, g):
    """An input in the format of the proved program. None if a table has the wrong shape."""
    n, W, B = g['n'], g['W'], len(g['lists']); crops = g['crops']
    if len(crops) != W or any(len(w) != n or any(len(y) != 4 for y in w) for w in crops): return None
    out = [f'years {n}', f'watersheds {W}', *(f'{k} {g[k]}' for k in ('gaps', 'split', 'base', 'bare')), f'bodies {B}']
    line = lambda v: out.append(' '.join(map(str, v)))
    for l in g['lists']: line([len(l), *l])
    for i, name in enumerate(('only_kharif', 'only_other', 'double', 'triple')):
        out.append(name)
        for y in range(n): line(crops[w][y][i] for w in range(W))
    if kind == 'pixels':
        if any(len(p[3]) != n for p in g['pixels']): return None
        out.append(f"pixels {len(g['pixels'])}")
        for a, b, w, c in g['pixels']: line([a, b, w, *(v if abs(v) < 2 ** 62 else 255 for v in c)])
    else:
        v = g['values']
        if not len(g['extents']) == len(g['totals']) == len(v) == B or any(len(b) != n or any(len(y) != 4 for y in b) for b in v): return None
        out.append('layer'); out.append('extent'); line(g['extents']); out.append('total'); line(g['totals'])
        for i, name in enumerate(('area', 'k', 'kr', 'krz')):
            out.append(name)
            for y in range(n): line(v[b][y][i] for b in range(B))
    return '\n'.join(out) + '\n'

def expected(r):
    if isinstance(r, str): return ['refused']
    flat = lambda years: [v for y in years for v in y]; rows = []
    for b in range(len(r.extent)): rows.append(['body', b + 1, r.size[b], r.extent[b], *flat(r.areas[b]), *flat(r.shares[b])])
    for w in range(len(r.ws_extent)):
        rows.append(['watershed', w + 1, r.ws_extent[w], *flat(r.ws_areas[w]), *r.of_water[w], *r.of_crops[w], *r.mean_area[w], r.ratio[w]])
    rows.append(['left', r.left_extent, *flat(r.left_areas)])
    return [' '.join(map(str, x)) for x in rows]

def compare(program, name, kind, g):
    t = text(kind, g)
    if t is None: return name, 'shape', None
    with tempfile.NamedTemporaryFile('w', suffix='.txt') as f:
        f.write(t); f.flush(); p = subprocess.run([program, f.name], capture_output=True, text=True)
    if p.returncode: return name, 'unreadable', p.stderr.strip()
    want, got = expected(cases.ask(kind, g)), p.stdout.split('\n')[:-1]
    if want == got: return name, 'refused by both' if want == ['refused'] else 'equal', sum(len(x.split()) for x in want)
    return name, 'DIFFERENT', next(((a[:200], b[:200]) for a, b in zip(want, got) if a != b), (len(want), len(got)))

def main(count=3000, seed=11, program=None):
    program = program or str(root / 'native/build/water/water'); R = random.Random(seed); jobs = []
    data = root / 'native/build/water-data'
    for f in ('pixels', 'layer'):
        kind, g = second.read(data / f'{f}.txt')
        for change in ({}, {'split': 1}, {'base': 1, 'bare': 1, 'gaps': 1}) if f == 'pixels' else ({}, {'base': 1, 'bare': 1}):
            jobs.append((f'real {f} {change}', kind, {**g, **change}))
    jobs += [('random', *(cases.random_pixels if i % 2 else cases.random_layer)(R)) for i in range(count)]
    jobs += [('large', *x) for x in cases.large()]
    for kind, good, changes in (('pixels', cases.GOOD_P, cases.with_pixels()), ('layer', cases.GOOD_L, cases.with_layer())):
        for i, (why, change) in enumerate(changes):
            g = copy.deepcopy(good); change(g); jobs.append((f'{kind} change {i} ({why})', kind, g))
    seen = collections.Counter(); numbers = 0
    with cf.ThreadPoolExecutor(4) as pool:
        for name, what, more in pool.map(lambda j: compare(program, *j), jobs):
            seen[what] += 1
            if what == 'equal': numbers += more
            if name.startswith('real'): print(name, what, more)
            elif what in ('DIFFERENT', 'unreadable'): print(' ', name, what, more)
    print(dict(seen), f'{numbers:,} numbers and words equal'); sys.exit(bool(seen['DIFFERENT'] or seen['unreadable']))

if __name__ == '__main__': main(*map(int, sys.argv[1:3]), *sys.argv[3:4])
