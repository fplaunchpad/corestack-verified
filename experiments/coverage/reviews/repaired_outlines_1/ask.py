"""ask.py PROGRAM SEED COUNT: outlines by chance against own.py, and the conditions at sample points."""
import sys, os, random, subprocess, tempfile, time
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from own import *
def make(r):
    k = r.randrange(12); big = r.choice([1, 1, 1, 10**15, 'edge', 10**6 + 3])
    n = r.choice([2, 3, 4, 6]); pt = lambda: (r.randint(0, n), r.randint(0, n))
    ring = lambda m: [pt() for _ in range(m)]
    if k == 0: o = [[ring(r.randint(3, 9))]]
    elif k == 1: o = [[ring(4)]]
    elif k == 2:                                     # spikes, repeated and run-over sides
        g = ring(r.randint(3, 5)); i = r.randrange(len(g)); g = g[:i + 1] + [pt()] + g[i:] ; o = [[g + g[:r.randint(0, 3)]]]
    elif k == 3:
        a = lambda: (lambda x, y, w, h: [(x, y), (x + w, y), (x + w, y + h), (x, y + h)][::r.choice([1, -1])])(r.randint(0, 3), r.randint(0, 3), r.randint(1, 3), r.randint(1, 3)); o = [[a() for _ in range(r.randint(1, 3))] for _ in range(r.randint(1, 3))]
    elif k == 4: o = [[ring(r.randint(3, 5)), ring(r.randint(3, 5))]]
    elif k == 5: o = [[ring(r.randint(3, 4))] for _ in range(r.randint(2, 3))]
    elif k == 6: g = ring(r.randint(3, 6)); o = [[g], [g[::r.choice([1, -1])]]]
    elif k == 7: g = ring(r.randint(3, 6)); o = [[g, g[::-1]]] if r.random() < .3 else [[g + g]]
    elif k == 8:                                     # collinear corners
        g = [(0, 0), (4, 0), (4, 4), (0, 4)] if r.random() < .5 else ring(4); h = []
        for a, b in sides(g):
            h.append((a[0] * 4, a[1] * 4)); h += [(a[0] * 4 + (b[0] - a[0]) * t, a[1] * 4 + (b[1] - a[1]) * t) for t in (1, 2, 3) if r.random() < .5]
        o = [[h]]
    elif k == 9: o = [[ring(r.randint(0, 6)) for _ in range(r.randint(0, 3))] for _ in range(r.randint(0, 3))]
    elif k == 10: o = [[[(r.randint(-10**6, 10**6), r.randint(-10**6, 10**6)) for _ in range(r.randint(4, 8))]]]
    else: g = [(0, 0), (6, 0), (6, 6), (0, 6)]; o = [[g, ring(r.randint(3, 5))], *([[ring(4)]] if r.random() < .5 else [])]
    if k != 10:
        if big == 'edge':                            # the corners of the range itself
            xs = max([c[0] for p in o for g in p for c in g] + [1]); ys = max([c[1] for p in o for g in p for c in g] + [1])
            f = lambda c: (-180 * 10**15 + 360 * 10**15 * c[0] // xs, -60 * 10**15 + 120 * 10**15 * c[1] // ys)
        else: a, b = r.choice([(0, 0), (-3, -2)]); f = lambda c: ((c[0] + a) * big, (c[1] + b) * big)
        o = [[[f(c) for c in g] for g in p] for p in o]
    return k, o
if __name__ == '__main__':
    prog, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); qs = []; seen = Counter()
    for _ in range(count):
        k, o = make(r); fill = r.randrange(3); lands = [o]
        if r.random() < .15: lands.insert(r.randrange(2), None)
        if r.random() < .1: lands.append(make(r)[1])
        qs.append((k, fill, lands))
    with tempfile.TemporaryDirectory() as t:
        open(t + '/in', 'w').write(''.join(words(f, l) + '\n' for _, f, l in qs)); subprocess.run([prog, t + '/in', t + '/out'], check=True, stdout=subprocess.DEVNULL); got = open(t + '/out').read().splitlines()
    assert len(got) == len(qs); bad = 0
    for (k, f, l), g in zip(qs, got):
        es = [edges(o, f) if o is not None else ([], []) for o in l]; w = answer_of(l, [e for e, _ in es])
        for o, (e, s) in zip(l, es): check(o, f, e, s + [(p[0], inside(o, f, p[0])) for x in s[:4] for p in [x]] if o is not None else [])
        seen[k, 'edges' if any(e for e, _ in es) else 'none'] += 1; seen['fractions'] += any(c.denominator > 1 for e, _ in es for s in e for p in s for c in map(F, p)); seen['four or more meet'] += any(max(Counter(s[0] for s in e).values(), default=0) > 1 for e, _ in es)
        if g != w: bad += 1; print('DIFFERENT', words(f, l), '\n  program', g, '\n  own    ', w)
    print('seed', seed, 'questions', count, 'different', bad, dict(sorted(((str(k), v) for k, v in seen.items()))))
