"""Section 5 of the rule, read from its words alone, and made-up questions shaped like real tehsils.  mine.py PROGRAM SEED TIMES"""
import operator, random, subprocess, sys, tempfile, os
from fractions import Fraction as Q
M = 'M'; T14 = 10**14; T300 = 10**300
OPS = {1: operator.eq, 2: operator.ne, 3: operator.gt, 4: operator.lt, 5: operator.ge, 6: operator.le}
NAMES = [{'hard rock': 0, 'alluvium': 1, 'alluvial': 1}, {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4}]
# a figure: ('ok', Q) or ('no', reason)
def gone(r): return ('no', r)
def gapped(cells, skip, f):
    "f of the known ones"
    if not cells: return gone(5)
    miss = [c[1] for c in cells if c[0] == M]; known = [Q(c[0]) for c in cells if c[0] != M]
    if miss and (not skip or not known): return gone(miss[0])
    return f(known)
def trend(xs, crit):
    k = len(xs)
    if k < 5: return gone(5)
    S = sum((b > a) - (b < a) for i, a in enumerate(xs) for b in xs[i + 1:])
    V = k * (k - 1) * (2 * k + 5) - sum((xs.count(x) - 1) * (2 * xs.count(x) + 5) for x in xs)
    if S == 0 or 18 * (abs(S) - 1) ** 2 * 10**8 <= crit * V: return ('ok', Q(0))
    return ('ok', Q(1 if S > 0 else -1))
def look(layer, key, val):
    if layer is None: return gone(1)
    xs = [v for k, v in layer if k == key]
    if not xs: return gone(2)
    if any(x != xs[0] for x in xs): return gone(3)
    return gone(4) if xs[0] == M else ('ok', xs[0])
def code(name, table, unrated):
    if name[0] == 0: return gone(name[1])
    s = ''.join(' ' if c in (45, 95, 9, 10, 13) else chr(c + 32) if 65 <= c <= 90 else chr(c) for c in name[1]); s = ' '.join(p for p in s.split(' ') if p)
    if s in ('', 'no data'): return gone(4)
    if s not in NAMES[table]: return gone(5)
    n = NAMES[table][s]
    return gone(4) if table == 1 and n == 4 and unrated == 1 else ('ok', Q(n))
def answer(q):
    r = refused(q)
    if r: return [r]
    out = [0]; P = q['patterns']; tot = [[0, 0] for _ in P]
    for w in range(q['W']):
        figs = []
        vill = look(q['lists'], w + 1, None)
        for kind, gaps, extra, cols in q['figures']:
            rows = [q['columns'][c - 1][1][w] for c in cols] if kind <= 6 else None; sk = gaps == 1
            if kind == 1: x = gapped(rows[0], sk, lambda k: ('ok', sum(k) / len(k)))
            elif kind == 2: x = gapped(rows[0], sk, lambda k: trend(k, q['crit']))
            elif kind == 3:
                pairs = list(zip(*rows)); miss = [c[1] for p in pairs for c in p if c[0] == M]; used = [p for p in pairs if p[0][0] != M and p[1][0] != M]
                if miss and (not sk or not used): x = gone(miss[0])
                else:
                    z = [Q(a[0], b[0]) for a, b in used if b[0] > 0]; x = ('ok', sum(z) / len(z)) if z else gone(5)
            elif kind == 4: x = gapped([c for r in rows for c in r], sk, lambda k: ('ok', sum(k)))
            elif kind == 5:
                ts = []
                for year in zip(*rows):
                    m = [c[1] for c in year if c[0] == M]; ts.append((M, m[0]) if m else (int(sum(c[0] for c in year) >= extra), 0))
                x = gapped(ts, sk, lambda k: ('ok', sum(k)))
            elif kind == 6:
                v, r = rows[0][0]; x = ('ok', Q(1)) if r in (0, 3, 4) else ('ok', Q(0)) if r == 2 else gone(r)
            elif kind == 7: x = code(q['names'][cols[0] - 1][w], extra, q['unrated'])
            else:
                if vill[0] == 'no': x = vill
                else:
                    seen = []
                    for v in vill[1]:
                        if v != M and v >= 1 and v not in seen: seen.append(v)
                    lay = q['values'][cols[0] - 1]; tab = q.setdefault('_idx', {}).setdefault(cols[0], None)
                    x = ('any', [look(lay, v, None) for v in seen])
            figs.append(x)
        inten = unk = 0
        for pi, (counted, conds) in enumerate(P):
            st = []
            for f, op, a, b in conds:
                x = figs[f - 1]; t = lambda z: OPS[op](Q(z[1]), Q(a, b))
                if x[0] == 'ok': s = 1 if t(x) else 0
                elif x[0] == 'no': s = -x[1]
                else:
                    ms = [z[1] for z in x[1] if z[0] == 'no']; s = 1 if any(t(z) for z in x[1] if z[0] == 'ok') else -ms[0] if ms else 0
                if s < 0 and q['unknown'] == 1: s = 0
                st.append(s)
            h = st.count(1); neg = [s for s in st if s < 0]
            if 0 in st: out += [0, 0, h]
            elif neg: out += [M, -neg[0], h]; tot[pi][1] += 1; unk += counted
            else: out += [1, 0, h]; tot[pi][0] += 1; inten += counted
        out += [inten, unk]
    for a, b in tot: out += [a, b, int(a > 0)]
    return out
def rng(x, a, b): return x != M and a <= x <= b
def refused(q):
    C = q['columns']; N = q['names']; F = q['figures']; P = q['patterns']; V = q['values']
    if not (rng(q['W'], 0, 100000) and rng(q['unknown'], 0, 1) and rng(q['unrated'], 0, 1) and rng(q['crit'], 0, 10**9)): return 11
    for kind, gaps, extra, cols in F:
        if not (rng(kind, 1, 8) and rng(gaps, 0, 1)): return 11
        n = len(cols); lo, hi = {4: (1, 20), 5: (1, 20), 3: (2, 2)}.get(kind, (1, 1))
        if not lo <= n <= hi: return 11
        if kind == 5 and not rng(extra, -10**16, 10**16): return 11
        if kind == 7 and not rng(extra, 0, 1): return 11
        if kind not in (5, 7) and extra != 0: return 11
        top = len(N) if kind == 7 else len(V) if kind == 8 else len(C)
        if any(not rng(c, 1, top) for c in cols): return 11
        if kind != 3 and len(set(cols)) < n: return 11
        if kind in (3, 5) and len({C[c - 1][0] for c in cols}) > 1: return 11
        if kind == 6 and C[cols[0] - 1][0] > 1: return 11
    for counted, conds in P:
        if not rng(counted, 0, 1): return 11
        for f, op, a, b in conds:
            if not (rng(f, 1, len(F)) and rng(op, 1, 6) and rng(a, -T300, T300) and rng(b, 1, T300)): return 11
    if len(F) > 1000 or len(P) > 100 or any(not 1 <= len(c) <= 20 for _, c in P) or any(not 1 <= y <= 1000 for y, _ in C): return 12
    if any(len(l) > 10000 for _, l in q['lists'] or [] if l != M) or any(n[0] == 1 and len(n[1]) > 1000 for col in N for n in col): return 12
    for y, rows in C:
        for row in rows:
            for v, r in row:
                if not rng(r, 0, 5) or (v == M) != (r != 0) or (v != M and abs(v) > T14): return 13
    for col in N:
        for n in col:
            if n[0] == 0 and not rng(n[1], 1, 5): return 13
            if n[0] == 1 and any(not rng(c, 0, 1114111) for c in n[1]): return 13
    for lay in [q['lists']] + V:
        if lay and any(not rng(k, 1, 10**1000) for k, _ in lay): return 13
    for lay in V:
        if lay and any(v != M and abs(v) > T14 for _, v in lay): return 13
    for f in F:
        if f[0] == 3 and any(c[0] != M and c[0] < 0 for row in C[f[3][1] - 1][1] for c in row): return 13
    return 0
def line(q):
    o = [5, 315, q['W'], q['unknown'], q['unrated'], q['crit'], len(q['columns']), len(q['names']), len(q['values']), len(q['figures']), len(q['patterns'])]
    for y, rows in q['columns']: o += [y] + [x for r in rows for c in r for x in c]
    for col in q['names']:
        for n in col: o += [0, n[1]] if n[0] == 0 else [1, len(n[1]), *n[1]]
    if q['lists'] is None: o += [0]
    else:
        o += [1, len(q['lists'])]
        for k, l in q['lists']: o += [k, M] if l == M else [k, len(l), *l]
    for lay in q['values']: o += [0] if lay is None else [1, len(lay)] + [x for p in lay for x in p]
    for k, g, e, c in q['figures']: o += [k, g, e, len(c), *c]
    for c, cs in q['patterns']: o += [c, len(cs)] + [x for z in cs for x in z]
    return ' '.join(map(str, o))
HA = 10**8
PUBF = [(7, 1, 1, [1]), (2, 1, 0, [1]), (5, 1, 5, [2, 3]), (1, 1, 0, [4]), (3, 1, 0, [5, 6]), (2, 1, 0, [6]), (4, 0, 0, [7, 8]), (4, 0, 0, [9]), (4, 0, 0, [10]), (6, 0, 0, [11]), (8, 0, 0, [1]), (8, 0, 0, [2]), (4, 1, 0, [12])]
PUBP = [(1, [(1, 2, 0, 1), (2, 1, -1, 1)]), (1, [(3, 5, 2, 1), (4, 5, 2, 1)]), (1, [(5, 4, 30, 100), (6, 1, -1, 1)]), (1, [(7, 3, 30 * HA, 1), (8, 3, 30 * HA, 1)]), (1, [(9, 3, 50 * HA, 1)]), (1, [(10, 1, 1, 1)]), (0, [(11, 3, 17, 1), (12, 3, 33, 1)]), (0, [(13, 4, 100, 1)])]
def made(R):
    p = R.choice((0, 0, .1, .3, .7)); W = R.choice((0, 1, 1, 2, 2, 3, 4, 6, 9)) if R.random() < .93 else R.randint(10, 60); Y = R.choice((1, 4, 5, 5, 6, 7, 8, 8, 9, 12))
    def cell(f, reasons=(1, 2, 3, 4, 4, 4, 5)): return (M, R.choice(reasons)) if R.random() < p else (f(), 0)
    def col(y, f): return (y, [[cell(f) for _ in range(y)] for _ in range(W)])
    def txt():
        if R.random() < p: return (0, R.randint(1, 5))
        s = R.choice(['Safe', 'safe', 'Critical', 'Semi-Critical', 'Over_Exploited', 'Over Exploited', 'Not Accessed', 'not assessed', 'No Data', '', 'Saline', 'Semi', ' SAFE ', 'Hard-Rock', 'Alluvium', 'alluvial', 'over  exploited', 'Critical\n', 'critical1', 'safe\u00a0', 'no_data', '\tno--data '])
        return (1, [ord(c) for c in s])
    nv = R.randint(1, 8); vid = R.sample([1, 2, 7, 10**9, 10**12, 11, 12, 13, 14, 15], nv)
    def lst():
        if R.random() < .1: return M
        return [R.choice(vid + [0, -3, M, 99]) if R.random() < .3 else R.choice(vid) for _ in range(R.choice((0, 0, 1, 1, 2, 3, 5, 12)))]
    def lists():
        if R.random() < .05: return None
        o = []
        for w in range(1, W + 1):
            if R.random() < .12: continue
            l = lst(); o.append((w, l))
            if R.random() < .15: o.append((w, l if R.random() < .5 else lst()))
        if R.random() < .1: o.append((W + 3, lst()))
        R.shuffle(o); return o
    def layer(lim):
        if R.random() < .05: return None
        o = []
        for v in vid + [99, 500]:
            if R.random() < .15: continue
            x = M if R.random() < p else R.choice((lim - 1, lim, lim + 1, 0, lim)); o.append((v, x))
            if R.random() < .1: o.append((v, x if R.random() < .5 else lim + 1))
        R.shuffle(o); return o
    head = dict(W=W, unknown=R.randint(0, 1), unrated=R.randint(0, 1), crit=R.choice((384145882,) * 5 + (0, 10**9, 270554345)))
    down = R.random() < .5
    if R.random() < .55:
        def ser(top): 
            def f():
                f.i = getattr(f, 'i', 0) + 1; return top - 40 * ((f.i - 1) % Y) + R.choice((0, 0, 0, 50)) if down else R.randint(-3, 3)
            return f
        cols = [col(Y, ser(0)), col(Y, lambda: R.choice((0, 2, 3, 5))), col(Y, lambda: R.choice((0, 2, 3))), col(Y, lambda: R.choice((1, 2, 2, 3))), None, None, col(1, lambda: R.choice((15 * HA, 15 * HA + 1, 0))), col(1, lambda: 15 * HA), col(1, lambda: 30 * HA + R.randint(0, 1)), col(1, lambda: 50 * HA + R.randint(0, 1)), col(1, lambda: 1), col(R.choice((1, 7, 21)), lambda: R.choice((0, 33, 34, 1, 50)))]
        wh = [[R.choice((10, 20, 100, 0, 5)) if not down else 1000 - 100 * j for j in range(Y)] for _ in range(W)]
        cols[5] = (Y, [[cell(lambda: x) for x in r] for r in wh]); cols[4] = (Y, [[cell(lambda: R.choice((x * 3 // 10, x * 3 // 10, x // 5, 2 * x // 5, x))) for x in r] for r in wh])
        cols[10] = (1, [[(M, R.choice((1, 2, 2, 3, 4, 5))) if R.random() < .6 else (1, 0)] for _ in range(W)])
        if R.random() < .3: cols[11] = (cols[11][0], [[(M, 4)] * cols[11][0] if R.random() < .3 else r for r in cols[11][1]])
        q = dict(head, columns=cols, names=[[txt() for _ in range(W)]], lists=lists(), values=[layer(17), layer(33)], figures=PUBF, patterns=PUBP)
    else:
        small = lambda: R.choice((0, 0, 1, 1, 2, 3, -1, -2, 5, T14 if R.random() < .05 else 4)); pos = lambda: R.choice((0, 0, 1, 2, 3, 4, 7, 10))
        cols = [col(Y, small), col(Y, small), col(Y, pos), col(Y, pos), col(R.randint(1, 6), small), col(1, small), col(1, small)]; names = [[txt() for _ in range(W)] for _ in range(R.randint(1, 2))]
        F = []
        for _ in range(R.choice((0, 1, 3, 6, 6, 10, 20))):
            k = R.randint(1, 8); g = R.randint(0, 1); e = 0
            if k in (1, 2): c = [R.randint(1, 7)]
            elif k == 3: c = [R.randint(1, 4), R.randint(3, 4)]
            elif k == 4: c = R.sample(range(1, 8), R.randint(1, 5))
            elif k == 5: c = R.sample((1, 2, 3, 4), R.randint(1, 4)) if R.random() < .8 else R.sample((6, 7), R.randint(1, 2)); e = R.choice((0, 1, 2, 5, -1, 10**16, -10**16))
            elif k == 6: c = [R.randint(6, 7)]
            elif k == 7: c = [R.randint(1, len(names))]; e = R.randint(0, 1)
            else: c = [R.randint(1, 2)]
            F.append((k, g, e, c))
        def cond():
            f = R.randint(1, len(F)); b = R.choice((1, 1, 1, 2, 3, 10, 7 * 10**20)); a = R.choice((0, 1, 1, 2, -1, 3, 17, 5)) * (b if R.random() < .7 else 1) + R.choice((0, 0, 0, 0, 1, -1))
            return (f, R.randint(1, 6), a, b)
        P = [(R.randint(0, 1), [cond() for _ in range(R.choice((1, 1, 2, 2, 3, 5, 20)))]) for _ in range(R.choice((0, 1, 2, 5, 8, 15)))] if F else []
        q = dict(head, columns=cols, names=names, lists=lists(), values=[layer(1), layer(2)], figures=F, patterns=P)
    if R.random() < .15:
        for _ in range(R.randint(1, 2)): spoil(R, q)
    return q
def spoil(R, q):
    import copy
    for k in ('columns', 'names', 'lists', 'values', 'figures', 'patterns'): q[k] = copy.deepcopy(q[k])
    w = R.randrange(17); F = q['figures']; P = q['patterns']; C = q['columns']
    if w == 0: q[R.choice(('unknown', 'unrated'))] = R.choice((2, -1, M))
    elif w == 1: q['crit'] = R.choice((-1, 10**9 + 1, M))
    elif w == 2 and F: i = R.randrange(len(F)); f = list(F[i]); f[R.randrange(3)] = R.choice((9, -1, M, 2, 10**16 + 1)); F[i] = tuple(f)
    elif w == 3 and F: i = R.randrange(len(F)); f = F[i]; F[i] = (*f[:3], R.choice((f[3] + [f[3][0]] if f[3] else [1], f[3][:-1], [0], [50], [M], f[3] * 2, [5, 6], [1, 5])))
    elif w == 4 and P: i = R.randrange(len(P)); P[i] = (R.choice((2, -1, M)), P[i][1])
    elif w == 5 and P: i = R.randrange(len(P)); P[i] = (P[i][0], R.choice(([], P[i][1] * 21)))
    elif w == 6 and P and P[0][1]: z = list(P[0][1][0]); z[R.randrange(4)] = R.choice((0, -1, 7, M, T300 + 1, 10**5)); P[0][1][0] = tuple(z)
    elif w == 7: C[0] = (R.choice((0, 1001)), [])if q['W'] == 0 else (0, [[] for _ in C[0][1]])
    elif w in (8, 9, 10):
        c = R.choice(C)
        if c[1] and c[1][0]: r = R.choice(c[1]); r[R.randrange(len(r))] = R.choice(((T14 + 1, 0), (-1, 0), (M, 0), (3, 2), (M, 6), (M, -1), (1, M), (-T14, 0)))
    elif w == 11 and q['lists'] is not None: q['lists'].append((R.choice((0, -1, M, 10**20)), R.choice((M, [1]))))
    elif w == 12 and q['values'][0] is not None: q['values'][0].append((R.choice((0, M, 5, 10**30)), R.choice((T14 + 1, -T14, 3))))
    elif w == 13 and q['names'][0]: q['names'][0][0] = R.choice(((0, 0), (0, 6), (0, M), (1, [1114112]), (1, [-1]), (1, [M]), (1, [65] * 1001), (1, [32] * 1000)))
    elif w == 14 and q['lists'] is not None: q['lists'].append((R.choice((1, 0)), [5] * R.choice((10000, 10001))))
    elif w == 15: q['W'] = R.choice((M, -1, 100001))
    elif w == 16 and P: q['patterns'] = P[:1] * 101
def run(prog, lines):
    with tempfile.TemporaryDirectory() as d:
        open(d + '/i', 'w').write('\n'.join(lines) + '\n'); r = subprocess.run([prog, d + '/i', d + '/o'], capture_output=True, text=True); assert r.returncode == 0, r.stderr
        return open(d + '/o').read().split('\n')[:-1]
def batch(seed, n):
    R = random.Random(seed); qs = [made(R) for _ in range(n)]; return qs, [line(q) for q in qs], [' '.join(map(str, answer(q))) for q in qs]
if __name__ == '__main__':
    prog, seed, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); qs, ls, want = batch(seed, n); got = run(prog, ls); assert len(got) == n
    bad = [i for i in range(n) if got[i] != want[i]]; from collections import Counter
    print(n, 'questions, differ', len(bad), Counter(w if len(w) == 2 else 'answered' for w in want), 'states', Counter(x for w in want if len(w) > 2 for x in w.split()[1:]).most_common(4))
    for i in sorted(bad, key=lambda i: len(ls[i]))[:6]: print(ls[i][:900], '\n want', want[i][:200], '\n got ', got[i][:200])
