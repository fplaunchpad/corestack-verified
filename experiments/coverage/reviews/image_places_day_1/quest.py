"""quest.py PROGRAM SEED NUMBER [tree]   asks own.py and PROGRAM the same made-up questions and counts the answers that differ."""
import collections, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import own
E = 10**15; D = 43200000
def leafs(r): return r.randint(-10**6, 95 * 10**6)
def tree(r, n, lim=lambda r, f: r.randint(-2 * 10**9, 2 * 10**9)):
    """n splits, in the order of a stored tree: a node, all below its first, all below its second."""
    def go(n, at):
        if n == 0: return [('L', leafs(r))]
        a = r.randint(0, n - 1); f = r.randint(0, 25); one = go(a, at + 1); two = go(n - 1 - a, at + 1 + len(one)); return [('S', f, lim(r, f), at + 1, at + 1 + len(one))] + one + two
    return go(n, 0)
def dec(v, d): s = '-' if v < 0 else ''; v = abs(v); return f'{s}{v // 10**d}.{v % 10**d:0{d}d}'
def text(t):
    out = []
    def go(i, k, q):
        n = t[i]; pad = '  ' * (k.bit_length() - 1); v = dec(n[1], 6) if n[0] == 'L' else '0.5'
        out.append(f'{pad}{k}) {q} 3 .5 {v}' + (' (7)' if k == 1 else '') + (' *' if n[0] == 'L' else ''))
        if n[0] == 'S': w = own.NAMES[n[1]]; x = dec(n[2], 9); go(n[3], 2 * k, f'{w} <= {x}'); go(n[4], 2 * k + 1, f'{w} > {x}')
    go(0, 1, 'root'); return '\n'.join(out) + '\n'
def rect(a, b, c, d): return [(a * E, b * E), (c * E, b * E), (c * E, d * E), (a * E, d * E)]
def outline(r, near):
    x, y = near; k = r.random(); g = lambda: r.randint(-3, 3)
    if k < .05: return []
    if k < .1: return [[]]
    if k < .16: return [[[((x + g()) * E, (y + g()) * E)]]]
    if k < .24: return [[[((x + g()) * E, (y + g()) * E), ((x + g()) * E, (y + g()) * E)]]]
    ps = []
    for _ in range(r.choice([1, 1, 1, 2])):
        if r.random() < .5:
            a, b = x + g(), y + g(); w, h = r.randint(1, 6), r.randint(1, 6); s = rect(a, b, a + w, b + h)
            if r.random() < .5: s.reverse()
            p = [s]
            if r.random() < .5 and w > 2 and h > 2: p.append(rect(a + 1, b + 1, a + w - 1, b + h - 1))
            if len(p) == 2 and r.random() < .3 and w > 4 and h > 4: p.append(rect(a + 2, b + 2, a + w - 2, b + h - 2))
        else: p = [[((x + g()) * E + r.choice([0, 0, 0, 1, -1]), (y + g()) * E + r.choice([0, 0, 1])) for _ in range(r.randint(3, 6))]]
        ps.append(p)
    return ps
def place(r, degree):
    per = 1 if degree else 4; k = r.random()
    if k < .08: return (0, r.choice([-180, 180, -181, 179, 0, 78]), r.choice([-60, 60, 61, 59, 0]), 1)
    if k < .3: return (0, *(lambda a, b: (a, b))(r.randint(-179 * 8, 179 * 8), r.randint(-59 * 8, 59 * 8)), 8)       # lines, centres and corners of cells
    if k < .45: return (0, r.randint(70, 90) * 8 * 10**9 + r.randint(0, 8) * 10**9 + r.choice([-1, 0, 1]), r.randint(8, 30) * 8 * 10**9 + r.randint(0, 8) * 10**9 + r.choice([-1, 0, 1]), 8 * 10**9)
    if k < .75: u = r.choice([1, 7, 1000, 10**6, 10**18]); return (0, r.randint(-180 * u, 180 * u), r.randint(-60 * u, 60 * u), u)
    u = r.choice([4, 8, 4000, 3711, 10**15]); s = r.randint(1, max(1, u // 3)); return (1, r.randint(60, 80) * u + r.randint(0, u), r.randint(20, 40) * u, s, u, r.randint(0, 40), r.randint(0, 40))
def question(r, big=False, inside=None):
    degree = r.random() < .6; q = dict(cells='degree' if degree else 'quarter', parts=r.choice(['code', 'alike']), short=r.choice(['none', 'leave', 'leave']), time=r.choice([0, 1672137600000, -10**12]))
    q['place'] = place(r, degree); p = own.position(q['place'])
    if inside is None: inside = r.random() < .94
    if p and inside:
        cs = own.four(q, *p); m = 4 if degree else 1; a, b = min(c[0] for c in cs) * m, min(c[1] for c in cs) * m; x, y = (max(c[0] for c in cs) + 1) * m, (max(c[1] for c in cs) + 1) * m
        e = [0 if r.random() < .7 else r.choice([1, 1, 2, -1]) for _ in range(4)]; e = [v if r.random() < .9 else 0 for v in e]; q['block'] = (a - e[0], b - e[1], x - a + e[0] + e[2], y - b + e[1] + e[3])
        if r.random() < .8:       # keep it in the grid where this loses nothing
            a, b, w, h = q['block']; x, y = min(a + w, 1440), min(b + h, 600); a, b = max(a, 0), max(b, 0)
            if x > a and y > b: q['block'] = (a, b, x - a, y - b)
    else: q['block'] = r.choice([(0, 0, 2, 2), (1439, 599, 1, 1), (1439, 599, 2, 1), (0, 0, 0, 3), (100, 100, 8, 8), (1032, 304, 2, 2), (-1, 0, 2, 2)])
    n = max(0, q['block'][2]) * max(0, q['block'][3]); T = q['time']; hole = r.choice([0, 0, .1, .4, .8, .95]); near = r.random() < .9
    def num(i):
        v = r.choice([r.randint(-3, 3), r.randint(-10**9, 10**9), r.randint(-10**4, 10**4) * 10**9]); return None if r.random() < hole else v
    ts = sorted(set([T + r.choice([-D, -D - 1, -D + 1, 0, 1, D, D - 1, D + 1, r.randint(-2 * D, 2 * D), r.randint(-D, D - 1)]) for _ in range(r.choice([0, 1, 1, 2, 3]))]))
    holes17 = r.random() < .15       # one quantity alone without numbers, sometimes in one image alone
    q['images'] = [(t, [[num(i) for i in range(n)] for _ in range(17)]) for t in ts]
    if holes17 and ts:
        k = r.randint(0, 16)
        for im in q['images'] if r.random() < .5 else q['images'][:1]: im[1][k][:] = [None] * n
    q['bands'] = tuple(r.choice([0, 1, 2, 65535, r.randint(0, 65535), r.randint(7000, 20000)]) for _ in range(8))
    if r.random() < .06: k = r.randint(0, 7); q['bands'] = q['bands'][:k] + (None,) + q['bands'][k + 1:]
    q['area'] = outline(r, (75, 15)); nz = r.choice([0, 1, 1, 2, 3, 5]); ns = r.sample(range(1, 101), nz)
    q['zones'] = [(z, outline(r, r.choice([(75, 15), (75, 15), (79, 15), (81, 21)]))) for z in ns]
    q['a'] = r.choice([1, 1, 10**9, r.randint(1, 1000)]); q['b'] = r.choice([1, 10**4, 10**9, r.randint(1, 1000)])
    more = {}; q['forests'] = []; ans = own.answer({**q, 'forests': [(z, [[('L', 0)]]) for z in ns]}, more); fs = None
    if ans[0] == 0 and ans[2] == 0:
        fs = own.features(q, more['ws'])
        s = 2 * q['bands'][4] + 1; d = s * s - 8 * (q['bands'][4] - q['bands'][3]); import math; fs[0] = (F(s) - F(math.isqrt(d * 10**24), 10**12)) / 2       # near enough to place a limit
    def lim(r, f):
        if fs is None or r.random() < .2: return r.randint(-2 * 10**9, 2 * 10**9)
        v = fs[f] * 10**9; return max(-10**18, min(10**18, v.numerator // v.denominator + r.choice([-1, 0, 0, 1, 2, r.randint(-10**8, 10**8)])))
    fz = [z for z in ns if r.random() < .9]; r.shuffle(fz)
    if r.random() < .3 and 100 not in fz: fz.append(r.choice([z for z in range(1, 101) if z not in fz]))
    for z in fz[:20]:
        k = 10 if big else r.choice([1, 1, 2, 3, 7]); ts = [tree(r, r.randint(800, 900) if big else r.choice([0, 1, 5, 30]), lim) for _ in range(k)]; q['forests'].append((z, [text(t) if r.random() < .3 else t for t in ts]))
    # one or two faults
    for _ in range(r.choice([0] * 12 + [1, 1, 2])):
        k = r.randint(0, 13); im = [i for i in q['images'] if n]
        if k == 0: q['bands'] = (r.choice([-1, 65536]),) + q['bands'][1:]
        if k == 1: q['bands'] = q['bands'][:7] + (r.choice([-1, 65536]),)
        if k == 2 and len(q['images']) > 1: q['images'][1] = (q['images'][0][0] - r.choice([0, 1]), q['images'][1][1])
        if k == 3: q['time'] = r.choice([10**14 + 1, -10**14 - 1])
        if k == 4 and im: l = r.choice(r.choice(im)[1]); l[r.randrange(n)] = r.choice([10**18 + 1, -10**18 - 1])
        if k == 5 and q['zones']: q['zones'][-1] = (q['zones'][-1][0], [[[(180 * E + r.choice([0, 1]), r.choice([60, -60]) * E + r.choice([0, 1, -1]))]]])
        if k == 6 and q['zones']: q['zones'].append((r.choice([0, 101, q['zones'][0][0]]), []))
        if k == 7 and q['forests']: q['forests'].append((r.choice([0, 101, q['forests'][0][0]]), [[('L', 1)]]))
        if k == 8 and q['forests']: q['forests'][-1] = (q['forests'][-1][0], r.choice([[], [[]], [[('S', 26, 0, 1, 2), ('L', 0), ('L', 1)]], [[('S', 2, 0, 1, 1), ('L', 0), ('L', 1)]], [[('L', 10**9 + 1)]]]))
        if k == 9: q['a'] = r.choice([0, 10**9 + 1])
        if k == 10: q['b'] = r.choice([0, 10**9 + 1])
        if k == 11: q['place'] = r.choice([(0, 1, 1, 0), (1, 78, 14, 0, 4, 0, 1), (1, 78, 14, 1, 4, -1, 1), (1, 78, 14, 1, 4, 10**7 + 1, 1), (0, 181, 0, 1)])
        if k == 12 and q['images']: q['images'][-1] = (10**14 + 1, q['images'][-1][1])
        if k == 13: q['area'] = [[[(-180 * E, r.choice([-60 * E, -60 * E - 1]))]]]
    return q
if __name__ == '__main__':
    prog, seed, number = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); big = 'tree' in sys.argv
    qs = []
    while len(qs) < number:       # with [fig] only questions that have a figure, or miss one by a quantity, are taken
        q = question(r, big)
        if 'fig' not in sys.argv or (lambda a: a[0] == 0 and a[2] in (0, 5))(own.answer(q)): qs.append(q); seen = collections.Counter(); bad = 0
    with tempfile.TemporaryDirectory() as d:
        i, o = pathlib.Path(d, 'i'), pathlib.Path(d, 'o'); i.write_text(''.join(own.words(q) + '\n' for q in qs)); subprocess.run([prog, i, o], check=True, stdout=subprocess.DEVNULL); got = o.read_text().split('\n')[:-1]
    assert len(got) == len(qs)
    for q, g in zip(qs, got):
        w = own.answer(q); seen[w[0] or f'reason {w[2]}'] += 1; t = ' '.join('M' if v is None else str(v) for v in w)
        if t != g:
            bad += 1
            if bad < 4: print('mine', t, 'program', g, own.words(q)[:600])
    print(prog.split('/')[-1], seed, len(qs), 'different', bad, dict(sorted(seen.items(), key=str)), 'figures', len({g for g in got}))
