"""Random small inputs, through the program and through a plain reading of the rule in exact
fractions. A test, by the author of the definition: it finds slips, not a wrong reading.

    test.py [CASES [PROGRAM]]"""
import pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as Q
from math import floor
def R(a, b): return floor(Q(a, b) + Q(1, 2))
M, TOP = 10**6, 10**14
SEASONS = {0: {2, 3, 4}, 1: {3, 4}, 2: {4}}

def check(c):
    """Section 5: whether the input is accepted."""
    n, W, lists, crops = c['n'], c['W'], c['lists'], c['crops']
    if not (1 <= n <= 100 and W >= 1): return False
    if any(c[a] not in (0, 1) for a in ('gaps', 'split', 'base', 'bare')): return False
    for l in lists:
        named = [w for w in l if w != 0]
        if not 1 <= len(l) <= 100 or any(w < 0 or w > W for w in l) or len(set(named)) < len(named): return False
    if any(not (v in (-1, 0) or 10_000 <= v <= TOP) for t in crops for row in t for v in row): return False
    if 'pixels' in c:
        for a, b, w, cl in c['pixels']:
            if not (10_000 <= a <= 2_000_000_000 and 1 <= b <= len(lists) and 0 <= w <= W): return False
            if w != 0 and w not in lists[b - 1]: return False
        return {p[1] for p in c['pixels']} == set(range(1, len(lists) + 1)) and sum(p[0] for p in c['pixels']) <= TOP
    if c['split'] == 1: return False
    for b, l in enumerate(c['layer']):
        if any(not -1 <= v <= TOP for v in (l['extent'], l['total'], *l['A'])): return False
        for K in l['K']:
            if any(not -1 <= k <= M for k in K): return False
        for A, K in zip(l['A'], l['K']):
            if -1 in K: continue
            if K[1] > K[0] or K[2] > K[1]: return False
            if l['extent'] > 0 and A != -1 and abs(R(l['extent']*K[0], M) - A) > 1 + Q(l['extent'], M): return False
    return sum(max(0, extent_of(l)) for l in c['layer']) <= TOP

def extent_of(l):
    if l['extent'] > 0: return l['extent']
    years = [(A, K[0]) for A, K in zip(l['A'], l['K']) if A > 0 and K[0] > 0]
    if years: return R(M*years[-1][0], years[-1][1])
    return l['total'] if l['total'] > 0 else -1

def totals(c, b):
    """The areas of a body, season by season for each year, then the extent."""
    n = c['n']
    if 'layer' in c:
        l = c['layer'][b - 1]; e = extent_of(l)
        return [-1 if -1 in l['K'][y] or e == -1 else R(e*l['K'][y][s], M) for y in range(n) for s in range(3)] + [e]
    mine = [p for p in c['pixels'] if p[1] == b]; out = []
    for y in range(n):
        known = [p[3][y] in range(1, 14) for p in mine]
        lost = not all(known) if c['gaps'] else not any(known)
        out += [-1 if lost else sum(p[0] for p in mine if p[3][y] in SEASONS[s]) for s in range(3)]
    return out + [sum(p[0] for p in mine if set(p[3]) & {2, 3, 4}) if any(v in range(1, 14) for p in mine for v in p[3]) else -1]

def pieces(c, b, T):
    """What each watershed gets of every total of a body."""
    l = c['lists'][b - 1]; m = len(l); got = {}
    if c['split'] == 0:
        for i, w in enumerate(l):
            part = [-1 if t == -1 else floor(Q(t + m - 1 - i, m)) for t in T]
            got.setdefault(w, []).append(part)
    else:
        for w in {*l, *(p[2] for p in c['pixels'] if p[1] == b)}:
            held = [p for p in c['pixels'] if p[1] == b and p[2] == w]
            part = [sum(p[0] for p in held if p[3][y] in SEASONS[s]) for y in range(c['n']) for s in range(3)]
            part.append(sum(p[0] for p in held if set(p[3]) & {2, 3, 4}))
            got[w] = [[-1 if t == -1 else v for t, v in zip(T, part)]]
    return got

def answer(c):
    if not check(c): return 'refused'
    n, W, out = c['n'], c['W'], []; at = {w: [] for w in range(W + 1)}
    for b in range(1, len(c['lists']) + 1):
        T = totals(c, b); e = T[-1]
        size = -1 if e == -1 else sum(e >= limit for limit in (5*M, 10*M, 50*M))
        out.append(['body', b, size, e, *T[:-1], *(-1 if t == -1 or e <= 0 else R(M*t, e) for t in T[:-1])])
        for w, parts in pieces(c, b, T).items(): at[w] += parts
    def add(w): return [-1 if -1 in col else sum(col) for col in zip(*at[w])]
    def mean(l): return R(sum(l), len(l)) if l else -1
    for w in range(1, W + 1):
        T = add(w) if at[w] else [0 if c['bare'] else -1]*(3*n + 1); e = T[-1]; area = lambda y, s: T[3*y + s]
        water = [mean([R(M*area(y, s), base) for y in range(n) for base in [e if c['base'] else area(y, 0)]
                       if area(y, s) != -1 and base > 0]) for s in range(3)]
        crop = []
        for s, use in enumerate(((0, 2, 3), (1, 2, 3), (3,))):
            values = []
            for y in range(n):
                land = [c['crops'][k][y][w - 1] for k in use]
                if area(y, s) != -1 and -1 not in land and sum(land) > 0: values.append(R(M*area(y, s), sum(land)))
            crop.append(mean(values))
        kharif, rabi = ([area(y, s) for y in range(n) if area(y, s) != -1] for s in (0, 1))
        ratio = R(10_000*sum(rabi), sum(kharif)) if sum(kharif) > 0 else -1
        out.append(['watershed', w, e, *T[:-1], *water, *crop, mean(kharif), mean(rabi), ratio])
    T = add(0) if at[0] else [0]*(3*n + 1); out.append(['left', T[-1], *T[:-1]])
    return '\n'.join(' '.join(map(str, r)) for r in out)

def text(c):
    rows = lambda t: [' '.join(map(str, r)) for r in t]
    out = [f'years {c["n"]}', f'watersheds {c["W"]}'] + [f'{a} {c[a]}' for a in ('gaps', 'split', 'base', 'bare')]
    out += [f'bodies {len(c["lists"])}'] + rows([len(l), *l] for l in c['lists'])
    for name, t in zip(('only_kharif', 'only_other', 'double', 'triple'), c['crops']): out += [name] + rows(t)
    if 'pixels' in c: return '\n'.join(out + [f'pixels {len(c["pixels"])}'] + rows([a, b, w, *cl] for a, b, w, cl in c['pixels']))
    L = c['layer']; out += ['layer', 'extent', *rows([[l['extent'] for l in L]]), 'total', *rows([[l['total'] for l in L]])]
    out += ['area'] + rows([l['A'][y] for l in L] for y in range(c['n']))
    for s, name in enumerate(('k', 'kr', 'krz')): out += [name] + rows([l['K'][y][s] for l in L] for y in range(c['n']))
    return '\n'.join(out)

def case(r):
    n, W, B = r.randint(1, 4), r.randint(1, 3), r.choice((0, 1, 1, 2, 2, 3, 4))
    c = dict(n=n, W=W, lists=[], **{a: r.randint(0, 1) for a in ('gaps', 'split', 'base', 'bare')})
    for _ in range(B):
        l = r.sample(range(1, W + 1), r.randint(0, W)) + [0]*r.choice((0, 0, 1, 2)); r.shuffle(l); c['lists'].append(l or [0])
    land = lambda: r.choice((-1, 0, 0, 10_000, r.randint(10_000, 10**7), r.randint(10_000, TOP), TOP))
    c['crops'] = [[[land() for _ in range(W)] for _ in range(n)] for _ in range(4)]
    if r.random() < .6:
        size = lambda: r.choice((10_000, 1_000_000, 4_999_999, 5*M, 9_999_999, 10*M, 49_999_999, 50*M, 2*10**9, r.randint(10_000, 10**8)))
        kinds = r.choice(([2, 3, 4, 6, 0], [2, 3, 4, 1, 13, 0, 14, -1, 255], [2, 3, 4], [6, 0], [0]))
        c['pixels'] = [(size(), b, r.choice([0, *(w for w in c['lists'][b - 1] if w)]), [r.choice(kinds) for _ in range(n)])
                       for b in range(1, B + 1) for _ in range(r.randint(1, 5))]
        r.shuffle(c['pixels'])
    else:
        c['split'] = 0; c['layer'] = []
        for _ in range(B):
            e = r.choice((-1, 0, 1, r.randint(1, 10**8), r.randint(1, 10**13))); real = e if e > 0 else r.randint(1, 10**9); A, K = [], []
            for _ in range(n):
                k = sorted((r.choice((0, 1, 333_333, 500_000, M, r.randint(0, M))) for _ in range(3)), reverse=True)
                if r.random() < .2: k = [0, 0, 0]
                room = 1 + real//M; A.append(max(-1, r.choice((-1, 0 if e <= 0 else -1, R(real*k[0], M) + r.choice((0, room, -room))))))
                if r.random() < .2: k[r.randrange(3)] = -1
                K.append(k)
            c['layer'].append(dict(extent=e, total=r.choice((-1, 0, 1, r.randint(1, 10**10))), A=A, K=K))
    if r.random() < .35: spoil(c, r)
    return c

def spoil(c, r):
    """One change that can make the input wrong, often exactly at a limit."""
    def edit(row, v): row[r.randrange(len(row))] = v
    B = len(c['lists']); kind = r.randrange(4)
    if kind == 0: c[r.choice(('gaps', 'split', 'base', 'bare'))] = r.choice((-1, 2, 1))
    elif kind == 1: edit(r.choice(r.choice(c['crops'])), r.choice((-2, 1, 9_999, 10_000, TOP, TOP + 1)))
    elif kind == 2 and B:
        l = r.choice(c['lists']); how = r.randrange(5)
        if how == 0: l.append(r.choice(l))
        elif how == 1: l.clear()
        elif how == 2: edit(l, r.choice((-1, c['W'], c['W'] + 1)))
        elif how == 3: l += [0]*(r.choice((100, 101)) - len(l))
        else: l.pop()
    elif B and 'pixels' in c:
        p = r.randrange(len(c['pixels'])); a, b, w, cl = c['pixels'][p]; how = r.randrange(5)
        if how == 0: a = r.choice((9_999, 10_000, 2*10**9, 2*10**9 + 1, -1))
        elif how == 1: b = r.choice((0, B, B + 1))
        elif how == 2: w = r.choice((-1, 0, c['W'], c['W'] + 1))
        elif how == 3: c['pixels'] = [q for q in c['pixels'] if q[1] != b] or c['pixels']; return
        else: b = r.randint(1, B)
        c['pixels'][p] = (a, b, w, cl)
    elif B:
        l = r.choice(c['layer']); how = r.randrange(6)
        if how == 0: edit(l['A'], r.choice((-2, TOP, TOP + 1)))
        elif how == 1: l['total'] = r.choice((-2, TOP, TOP + 1))
        elif how == 2: l['extent'] = r.choice((-2, TOP, TOP + 1, TOP - 5)); l['A'] = [-1]*c['n']
        elif how == 3: edit(r.choice(l['K']), r.choice((-2, M, M + 1, 0)))
        elif how == 4: y = r.randrange(c['n']); l['A'][y] = max(-1, l['A'][y] + r.choice((-1, 1, 2, -2)))
        else: c['split'] = 1

def fixed():
    """Limits that random inputs do not reach."""
    base = dict(gaps=0, split=0, base=0, bare=0, W=1); blank = lambda n: [[[0]] * n for _ in range(4)]
    for n in (0, 1, 100, 101): yield dict(base, n=n, lists=[[1]], crops=blank(n), pixels=[(M, 1, 1, [4]*n)])
    yield dict(base, n=1, W=0, lists=[[0]], crops=[[[]] for _ in range(4)], pixels=[(M, 1, 0, [4])])
    layer = lambda *es: dict(base, n=1, lists=[[1] for _ in es], crops=blank(1),
        layer=[dict(extent=e, total=-1, A=[-1], K=[[M, M, 0]]) for e in es])
    for e, d in ((40*M, 41), (40*M, 42), (2*M - 1, 2), (2*M - 1, 3), (M*M, M + 1), (M*M, M + 2)):  # A off by d, with all of the extent wet
        for sign in (1, -1):
            c = layer(e); c['layer'][0]['A'] = [e + sign*d]; yield c
    yield layer(TOP - 1, 1); yield layer(TOP, 1); yield layer(TOP, -1)
    for last in (2*10**9 - 10_000, 2*10**9 - 9_999):  # 10^14 cm2 in all, and one more
        yield dict(base, n=1, lists=[[1]], crops=blank(1), pixels=[(2*10**9, 1, 1, [4])]*49_999 + [(last, 1, 1, [3]), (10_000, 1, 1, [2])])

if __name__ == '__main__':
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    program = sys.argv[2] if len(sys.argv) > 2 else str(pathlib.Path(__file__).resolve().parent.parent/'build/water/water')
    refused = wrong = done = 0; r = random.Random(20261227)
    with tempfile.TemporaryDirectory() as t:
        path = pathlib.Path(t)/'case'
        for c in [*(case(r) for _ in range(cases)), *fixed()]:
            path.write_text(text(c) + '\n'); want = answer(c)
            got = subprocess.run([program, str(path)], capture_output=True, text=True).stdout.strip()
            done += 1; refused += want == 'refused'
            if got != want:
                wrong += 1
                if wrong == 1: print('WRONG', text(c)[:1500], 'program:', got[:1500], 'rule:', want[:1500], sep='\n')
                if len(sys.argv) > 2: break
    print(f'{done - wrong} of {done} cases agree, {refused} of them refused'); sys.exit(wrong > 0)
