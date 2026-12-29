"""My own reading of section 3b, for refusals and figures, against a built program: mine.py PROGRAM SEED COUNT. Two faults at once, and both ends of each range."""
import array, collections, itertools, os, pathlib, random, subprocess, sys, tempfile
M = -10**18; T13 = 10**13; NAN = 10**9
def half_up(p, q): return (2 * p + q) // (2 * q)
def ok(v, a, b, gap=False): return (gap and v == M) or (v != M and a <= v <= b)
# ---- the words of section 2, on one map
def why2(q, maps):
    n, T = len(q['w']), q['T']; C = len(maps)
    if n > 10**7 or not 1 <= len(q['g']) <= 300 or T > 1000 or n * T > 10**9 or not 1 <= C <= 1000 or n * C > 10**9 or any(l != 'all' and not 1 <= len(l) <= 256 for l in q['g']): return 11
    if [1 for v in q['w'] if not ok(v, 1, 10**12)]: return 12
    if [1 for m in maps for c in m if not ok(c, 0, 255, True)] or [1 for l in q['g'] if l != 'all' for c in l if not ok(c, 0, 255)]: return 13
    if not ok(q['lo'], -T13, T13) or not ok(q['hi'], -T13, T13) or q['lo'] > q['hi']: return 14
    if [1 for i in q['v'] for v in i if not ok(v, -T13, T13, True)]: return 15
    if not ok(q['least'], 0, 10**6): return 16
    if not ok(q['a'], 1, 10**9) or not ok(q['b'], 1, 10**12): return 17
    return 0
def members(l, cl): return [i for i, c in enumerate(cl) if l == 'all' or (c != M and c in l)]
def head(q, l, cl):
    s = sum(q['w'][i] for i in members(l, cl)); W = sum(q['w']); return [len(members(l, cl)), s, half_up(10**6 * s, W) if q['w'] else None]
def five(q, l, cl, im):
    me = members(l, cl); kn = [i for i in me if im[i] != M and q['lo'] <= im[i] <= q['hi']]; S = sum(q['w'][i] for i in me); K = sum(q['w'][i] for i in kn)
    r = 1 if not q['w'] else 2 if not me else 3 if not kn else 4 if K * 10**6 < q['least'] * S else 0
    return [half_up(sum(q['w'][i] * im[i] for i in kn) * q['a'], K * q['b']) if r == 0 else None, r, len(kn), K, half_up(10**6 * K, S) if me else None]
def opened(q, cl): return sum(w for w, c in zip(q['w'], cl) if c == M)
def series(q):
    y = why2(q, q['maps'])
    if y: return [y]
    if [1 for x in q['names'] if not ok(x, 1, len(q['maps']))]: return [18]
    if not ok(q['ua'], 1, 10**9) or not ok(q['ub'], 1, 10**12): return [19]
    o = [0, len(q['w']), sum(q['w'])]
    for m in q['maps']:
        o.append(opened(q, m))
        for l in q['g']: h = head(q, l, m); o += h + [half_up(h[1] * q['ua'], q['ub'])]
    for im, x in zip(q['v'], q['names']):
        for l in q['g']: o += five(q, l, q['maps'][x - 1], im)
    return o
def rings(q):
    n = len(q['x']); D = 180 * NAN; N = 60 * NAN
    if n > 10**7 or not 1 <= q['R'] <= 255 or not 1 <= len(q['wanted']) <= 256: return 21
    if not ok(q['px'], -D, D) or not ok(q['py'], -N, N): return 22
    if not ok(q['kx'], 1, 112 * 10**6) or not ok(q['ky'], 1, 112 * 10**6): return 23
    if not ok(q['inner'], 0, 10**7) or not ok(q['step'], 1, 10**7): return 24
    if [1 for v in q['x'] if not ok(v, -D, D)] or [1 for v in q['y'] if not ok(v, -N, N)]: return 25
    if [1 for c in q['cl'] if not ok(c, 0, 255, True)] or [1 for c in q['wanted'] if not ok(c, 0, 255)]: return 26
    if [1 for v in [q['h'], *q['ht']] if not ok(v, -10**5, 10**6, True)]: return 27
    o = []
    for x, y, c, t in zip(q['x'], q['y'], q['cl'], q['ht']):
        d = ((x - q['px']) * q['kx'])**2 + ((y - q['py']) * q['ky'])**2; rad = [((q['inner'] + k * q['step']) * NAN)**2 for k in range(q['R'] + 1)]
        ring = next((k for k in range(1, q['R'] + 1) if rad[k - 1] < d <= rad[k]), 1 if d == 0 and q['inner'] == 0 else 0)
        o.append(0 if ring == 0 or (c != M and c not in q['wanted']) or (t != M and q['h'] != M and t >= q['h']) else M if M in (c, t, q['h']) else ring)
    return o
def both(q):
    c = rings(q)
    if isinstance(c, int): return [c]
    y = why2(q, [c])
    if y: return [y]
    o = [0, len(c), sum(q['w']), opened(q, c)]
    for l in q['g']: o += head(q, l, c)
    for l in q['g']:
        for im in q['v']: o += five(q, l, c, im)
    return o
def file(kind, q):
    g = q['g']; tail = [1, len(q['w']), len(g), q['T'], q['lo'], q['hi'], q['least'], q['a'], q['b'], *(-1 if l == 'all' else len(l) for l in g), *(c for l in g if l != 'all' for c in l), *q['w']]; im = [v for i in q['v'] for v in i]
    if kind == 3: return [3, len(q['maps']), q['ua'], q['ub'], *tail, *(c for m in q['maps'] for c in m), *im, *q['names']]
    return [4, 2, len(q['x']), q['R'], len(q['wanted']), q['px'], q['py'], q['h'], q['kx'], q['ky'], q['inner'], q['step'], *q['wanted'], *q['x'], *q['y'], *q['cl'], *q['ht'], *tail, *im]
def base(r, kind):
    n = r.choice([0, 1, 1, 2, 3, 6]); T = r.choice([0, 1, 2, 3]); cl = lambda: r.choice([M, 0, 1, 2, 3, 255]); cls = [0, 1, 2, 3, 255]
    q = dict(T=T, w=[r.choice([1, 2, 7, 10**12]) for _ in range(n)], g=[r.choice(['all', [r.choice(cls)], [r.choice(cls) for _ in range(3)]]) for _ in range(r.choice([1, 2, 3]))], lo=r.choice([-T13, -5, 0]), hi=r.choice([T13, 5, 0]), least=r.choice([0, 10**6, 500000, 333333]), a=r.choice([1, 864, 10**9]), b=r.choice([1, 2, 10**12]),
             v=[[r.choice([M, -T13, T13, -5, -6, 0, 1, 5, 6, -10**17]) if r.random() < .02 else r.choice([M, -5, 0, 1, 5, T13, -T13]) for _ in range(n)] for _ in range(T)])
    if kind == 3:
        C = r.choice([1, 2, 3, 5]); q |= dict(maps=[[cl() for _ in range(n)] for _ in range(C)], names=[r.randrange(1, C + 1) for _ in range(T)], ua=r.choice([1, 3, 10**9]), ub=r.choice([1, 2, 100000, 10**12]))
    else:
        st = r.choice([1, 50000, 10**7]); R = r.choice([1, 2, 3, 29, 255]); q |= dict(R=R, wanted=[r.choice(cls) for _ in range(r.choice([1, 2]))], px=r.choice([0, 180 * NAN, -180 * NAN, 77]), py=r.choice([0, 60 * NAN, -60 * NAN]), h=r.choice([M, 1000, -10**5, 10**6]), kx=r.choice([1, 10**8, 112 * 10**6]), ky=r.choice([1, 10**8]), inner=r.choice([0, 1, 50000, 10**7]), step=st)
        q |= dict(x=[], y=[], cl=[cl() for _ in range(n)], ht=[r.choice([M, 999, 1000, 1001, -10**5, 10**6]) for _ in range(n)])
        for _ in range(n):
            k = r.randrange(0, R + 2); far = (q['inner'] + k * st) * NAN; q['x'].append(max(-180 * NAN, min(180 * NAN, q['px'] + r.choice([1, -1, 0]) * (far // q['kx'] + r.choice([0, 0, 1, -1]))))); q['y'].append(max(-60 * NAN, min(60 * NAN, q['py'] + r.choice([0, 0, 1, -1]))))
    return q
RANGES = {'w': (1, 10**12), 'c': (0, 255), 'lo': (-T13, T13), 'hi': (-T13, T13), 'v': (-T13, T13), 'least': (0, 10**6), 'a': (1, 10**9), 'b': (1, 10**12), 'ua': (1, 10**9), 'ub': (1, 10**12), 'px': (-180 * NAN, 180 * NAN), 'py': (-60 * NAN, 60 * NAN), 'x': (-180 * NAN, 180 * NAN), 'y': (-60 * NAN, 60 * NAN), 'kx': (1, 112 * 10**6), 'ky': (1, 112 * 10**6), 'inner': (0, 10**7), 'step': (1, 10**7), 'h': (-10**5, 10**6), 'ht': (-10**5, 10**6)}
def ends(r, k): a, b = RANGES[k]; return r.choice([a, b, a - 1, b + 1, a - 1, b + 1, M, M + 1, M - 1, 2**62, -2**62, 2**63 - 1, -2**63])
def fault(r, kind, q):
    """Changes one part of the question to an end of its range or beside it."""
    n = len(q['w']); k = r.choice(['w', 'c1', 'cl', 'lo', 'hi', 'v', 'least', 'a', 'b', 'G', 'T', 'L'] + (['ua', 'ub', 'name', 'name', 'C'] if kind == 3 else ['px', 'py', 'kx', 'ky', 'inner', 'step', 'h', 'x', 'y', 'ht', 'R', 'wanted', 'W']))
    if k in ('lo', 'hi', 'least', 'a', 'b', 'ua', 'ub', 'px', 'py', 'kx', 'ky', 'inner', 'step', 'h'): q[k] = ends(r, k)
    elif k in ('w', 'x', 'y', 'ht') and n: q[k][r.randrange(n)] = ends(r, k)
    elif k == 'v' and n and q['v']: q['v'][r.randrange(len(q['v']))][r.randrange(n)] = ends(r, 'v')
    elif k == 'cl' and n and (kind == 4 or q['maps']): m = r.choice(q['maps']) if kind == 3 else q['cl']; m[r.randrange(n)] = ends(r, 'c')
    elif k == 'c1':
        l = [x for x in q['g'] if x != 'all' and x]
        if l: x = r.choice(l); x[r.randrange(len(x))] = ends(r, 'c')
    elif k == 'wanted' and q['wanted']: q['wanted'][r.randrange(len(q['wanted']))] = ends(r, 'c') if q['wanted'] else 0
    elif k == 'W': q['wanted'] = [1] * r.choice([0, 256, 257])
    elif k == 'G': q['g'] = r.choice([[], [[1]] * 300, [[1]] * 301, ['all'] * 301])
    elif k == 'L': q['g'][:1] = [[2] * r.choice([0, 256, 257])]
    elif k == 'T':
        T = r.choice([1000, 1001]); q['v'] = [q['v'][0] if q['v'] else [0] * n] * T; q['T'] = T
        q['v'] = [list(x) for x in q['v']]
        if kind == 3: q['names'] = [1] * T
    elif k == 'R': q['R'] = r.choice([0, 255, 256, -1, M])
    elif k == 'C':
        C = r.choice([0, 1000, 1001]); q['maps'] = [list(q['maps'][0]) if q['maps'] else [0] * n for _ in range(C)]
        if C == 1000 and q['names']: q['names'][-1] = 1000
    elif k == 'name' and q['names']: C = len(q['maps']); q['names'][r.randrange(len(q['names']))] = r.choice([0, 1, C, C + 1, C + 1, M, -1, 2**62])
    else: return None
    return k
def ask(run, d, l):
    i, o = d / 'in', d / 'out'; i.write_bytes(array.array('q', l).tobytes()); p = subprocess.run([run, i, o], capture_output=True); assert p.returncode == 0, p
    return [None if x == '-' else int(x) for x in o.read_text().split('\n')[:-1]]
if __name__ == '__main__':
    run, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); seen = collections.Counter(); bad = 0
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        for _ in range(count):
            kind = r.choice([3, 4]); q = base(r, kind); f = r.choice([0, 1, 2, 2, 2, 3])
            for _ in range(f): fault(r, kind, q)
            want = series(q) if kind == 3 else both(q); got = ask(run, d, file(kind, q)); seen[kind, f, want[0]] += 1
            if want != got:
                bad += 1
                if bad < 6: print('DIFFER', kind, str(file(kind, q))[:400], want[:12], got[:12])
    t = collections.Counter()
    for (k, f, w), c in seen.items(): t[k, w] += c
    print(sorted(t.items())); print(bad, 'of', count, 'differ')
