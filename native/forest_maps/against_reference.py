#!/usr/bin/env python3
"""Compares the built program with rule_1.py of reference/additionality, which another author wrote from the rule alone. A test, not a proof.

    against_reference.py [SEED] [COUNT]      needs build.sh first

COUNT made-up cases of that folder for each of the maps, the classes and the slope, and three large grids. Every number of OUT, every line
of the page and the reason of each refusal is compared. Each side has its own bounds for the lengths and the slopes, so one may be sure
where the other is not. Such cases are counted, and the numbers that are not sure are not compared. More than one case in a thousand of them is a failure, as it would hide mistakes. A map with rows of unequal length is
given with the number of columns of a row that is wrong. x0 and y0 with metres are not read, and are cut to 63 bits."""
import collections, concurrent.futures, itertools, pathlib, random, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; here = pathlib.Path(__file__).resolve().parent; root = here.parents[1]
sys.path[:0] = [str(here), str(root / 'reference/additionality')]; import forms, made_up, rule_1
RUN = root / 'native/build/forest_maps_proof/forest_maps'
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; count = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
REASON = {'A1 H': 'rows', 'A1 W': 'columns', 'A2 dx': 'width', 'A2 dy': 'height', 'A3': 'sides', 'A7': 'pixels', **{f'A4 {n}': n for n in ('regrown', 'border', 'blank', 'share')},
          **{f'A5 {n}': f'size {n}' for n in rule_1.NAMES}, **{f'A6 {n}': f'value {n}' for n in rule_1.NAMES},
          'B1': 'pixels', 'B2': 'lengths', 'B3 n': 'classes', 'B4 top': 'top', 'B5 risk': 'risk', 'B6 use': 'use', 'B7': 'above', 'B8': 'zero',
          'C1 H': 'rows', 'C1 W': 'columns', 'C2 east': 'easts', 'C2 south': 'souths', 'C3 east': 'east', 'C3 south': 'south', 'C4': 'size', 'C5': 'height'}
flat = lambda m: [v for r in m for v in r]
size = lambda m, w: (len(m), next((len(r) for r in m if len(r) != w), w))
cut = lambda v: max(-2 ** 62, min(2 ** 62 - 1, v))

def refused(e): return ('refused', REASON[e.reason])
def answer(kind, code, page, out):
    if code == 2: assert len(page) == 1 and page[0].startswith('refused ') and out is None; return ('refused', page[0][8:])
    assert code == 0, (kind, code, page)

def maps(g, d):
    f = forms.maps_file(g['kind'], g['H'], g['W'], [flat(g[n]) for n in forms.MAPS], x0=cut(g['x0']), y0=cut(g['y0']), dx=g['dx'], dy=g['dy'], regrown=g['regrown'],
                        border=g['border'], blank=g['blank'], share=g['share'], sizes=[size(g[n], g['W']) for n in forms.MAPS])
    code, page, out = forms.run(RUN, 'maps', f, d); mine = answer('maps', code, page, out)
    try: a = rule_1.maps(**g)
    except rule_1.Refused as e: return mine, refused(e), True
    if mine: return mine, 'an answer', True
    mine = forms.read_maps(page, out); both = mine.pop('sure') and a['sure']
    other = {'rows': a['rows'], 'cols': a['columns'], 'limit': a['threshold'] if isinstance(a['threshold'], str) else f"threshold {a['threshold']}", **{n: a['maps'][n] for n in forms.MAPS},
             **{f't{i + 1}': s for i, s in enumerate(a['states'])}, **{f'd{i + 1}': s for i, s in enumerate(a['distances'])},
             **{f'{k}{p}{s}': a[w][i][k] for s, w in (('', 'changes given'), ('_counted', 'changes')) for i, p in enumerate(('12', '23', '13')) for k in ('change', 'loss', 'gain')}}
    return (mine, other, True) if both else (None, None, False)

def classes(g, d):
    code, page, out = forms.run(RUN, 'classes', forms.classes_file(g['n'], g['top'], g['risk'], g['use']), d); mine = answer('classes', code, page, out)
    try: a, V = rule_1.classes(**g)
    except rule_1.Refused as e: return mine, refused(e), True
    return mine or (page, list(struct.unpack(f'<{len(out)}b', out))), ([f'made {len(a)} {V}'], a), True

def slope(g, d):
    f = forms.slope_file(g['H'], g['W'], g['east'], g['south'], flat(g['height']), size=size(g['height'], g['W']))
    code, page, out = forms.run(RUN, 'slope', f, d); mine = answer('slope', code, page, out)
    try: a, sure = rule_1.slope(**g)
    except rule_1.Refused as e: return mine, refused(e), True
    if mine: return mine, 'an answer', True
    n = g['H'] * g['W']; pairs = list(struct.iter_unpack('<ib', out)); assert len(pairs) == n; s, ok = zip(*pairs); assert set(ok) <= {0, 1}
    both = [bool(x) and y for x, y in zip(ok, flat(sure))]
    return (page, [v for v, b in zip(s, both) if b]), ([f"made {g['H']} {g['W']}"], [v for v, b in zip(flat(a), both) if b]), all(both)

def places(g, d):
    """The source of each new pixel only, for a grid too large for the other program."""
    n = g['H'] * g['W']; code, page, out = forms.run(RUN, 'maps', forms.maps_file(g['kind'], g['H'], g['W'], [[1] * n, [0] * n, [1] * n, [1] * n, [1] * n], y0=g['y0'], x0=g['x0'], dx=g['dx'], dy=g['dy']), d)
    assert answer('maps', code, page, out) is None; h, w = map(int, page[0].split()[1:]); v = struct.unpack_from(f'<{h + w}i', out)
    rows, columns, sure = rule_1.new_grid(g['kind'], g['H'], g['W'], g['y0'], g['dx'], g['dy'])
    return (list(v[:h]), list(v[h:]), page[1]), (rows, columns, 'sure true'), sure

def part(jobs):
    with tempfile.TemporaryDirectory() as d: return [(f.__name__, g, *f(g, pathlib.Path(d))) for f, g in jobs]

def main():
    D = rule_1.DEGREE; jobs = []
    for f, case, name in ((maps, made_up.case_a, 'A'), (classes, made_up.case_b, 'B'), (slope, made_up.case_c, 'C')):
        r = random.Random(f'forest maps {seed} {name}'); jobs += [(f, case(r)) for _ in range(count)]
    jobs += [(places, dict(kind='degrees', H=1, W=360, x0=-180 * D, y0=60 * D, dx=D, dy=1)), (places, dict(kind='degrees', H=120, W=1, x0=0, y0=60 * D, dx=1, dy=D)),
             (places, dict(kind='metres', H=10 ** 6, W=1, x0=0, y0=0, dx=25_000, dy=1))]
    done, wrong = collections.Counter(), 0
    with concurrent.futures.ProcessPoolExecutor(3) as pool:
        for kind, g, mine, other, sure in itertools.chain.from_iterable(pool.map(part, [jobs[i::60] for i in range(60)])):
            done[f'{kind}, ' + (f'refused {other[1]}' if isinstance(other, tuple) and other[0] == 'refused' else 'answered' if sure else 'not sure on one side')] += 1
            if mine != other:
                wrong += 1
                if wrong < 5: print('DIFFERS', kind, str(mine)[:300], '|', str(other)[:300], '|', str(g)[:400])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    unsure = sum(n for k, n in done.items() if 'not sure' in k); print(f'{wrong} of {len(jobs)} differ, {unsure} not sure on one side'); sys.exit(wrong > 0 or 1000 * unsure > len(jobs))

if __name__ == '__main__': main()
