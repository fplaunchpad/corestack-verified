import random, subprocess, sys, collections, os, oracle
from oracle import *
prog, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); os.makedirs('t', exist_ok=True)
def rain(style, top):
    if style == 'near': return max(0, top + r.randint(-max(1, top // r.choice((50, 200, 1000, 10**5))), max(1, top // 300)))
    if style == 'gamma': return min(10**7, int(r.gammavariate(r.choice((0.15, .5, 2, 8, 30)), top / 10)))
    if style == 'small': return r.randint(0, 4)
    if style == 'skew': return min(10**7, int(10 ** r.uniform(0, 7)))
    return r.randint(0, top)
def make():
    kind = 4 if r.random() < .75 else 5; nc = r.choice((1, 1, 2, 3)) if kind == 4 else r.choice((1, 2, 3, 5)); n = r.choice((2, 3, 4, 5, 8, 12, 20, 30, 43, 44, 60, 120, 200)) if kind == 4 else r.choice((3, 4, 7, 12, 30))
    L = r.choice((1, 1, 2, 4)); top = r.choice((5, 40, 3000, 200000, 10**6, 9 * 10**6)); style = r.choice(('near', 'gamma', 'gamma', 'gamma', 'small', 'skew', 'flat')); dry = r.choice((0, 0, 0, .1, .5, .9))
    days = []; f = r.choice((1, 1, 1, 7, 1000)); equal = r.random() < .04; const = [r.randint(1, 1000) for _ in range(nc)]
    for y in range(n + 1):
        off = r.random() < dry
        for t in range(L):
            if equal: row = [0 if off else c for c in const]
            else: row = [0 if off or r.random() < .02 else min(10**7, f * rain(style, top) if f * top <= 10**7 else rain(style, top)) for _ in range(nc)]
            days.append((y * L + t, row))
    if r.random() < .06: t, row = r.choice(days); row[r.randrange(nc)] = None
    if r.random() < .03: days.pop(r.randrange(len(days)))
    past = [(y * L, y * L + L) for y in range(n)]; now = (n * L, n * L + L)
    if r.random() < .05: now = past[0]
    if r.random() < .05 and L > 1: past[-1] = (now[0] - 1, now[1] - 1)
    r.shuffle(past)
    a, b = r.choice(((100, 1), (100, 1), (100, 1), (1000, 1), (10, 1), (1, 1), (7, 3), (3, 100), (10**9, 10**6), (999999999, 10**9), (1, 10**9), (314159, 2718)))
    q = dict(kind=kind, least=r.choice((2, 2, 3, 3, 3, 20)), short=r.choice((0, 0, 1)), spread=r.choice((0, 1)), flat=r.choice((0, 1)), fine=r.choice((1, 7, 100, 100, 1000)), a=a, b=b, now=now, past=past, cells=[r.choice((1, 3, r.randint(1, 500), 10**9)) for _ in range(nc)], days=days)
    if kind == 5 and r.random() < .2:
        q['a'], q['b'] = q['fine'] , 2 * 1  # halves of the last digit
    if r.random() < .06:
        for _ in range(r.choice((1, 1, 2))): spoil(q)
    return q
def spoil(q):
    w = r.randrange(9)
    if w == 0: q['a'] = r.choice((0, 10**9 + 1, 1000 * q['b'] + 1, -3))
    if w == 1: q['b'] = r.choice((0, 10**9 + 1))
    if w == 2: q['least'] = r.choice((1, 201, 0, 200))
    if w == 3: q['fine'] = r.choice((0, 1001, 1000))
    if w == 4: q['cells'][-1] = r.choice((0, 10**9 + 1, -1))
    if w == 5: q['days'][-1][1][-1] = r.choice((-1, 10**7 + 1, 10**7))
    if w == 6: q['days'][-1] = (r.choice((84005, 84004, 0, -1)), q['days'][-1][1])
    if w == 7: q['past'][-1] = r.choice(((5, 5), (0, 367), (0, 366), (-1, 2), (84004, 84005), (84005, 84006), (9, 4)))
    if w == 8: q['past'] = r.choice(([], q['past'] * (200 // len(q['past']) + 1), q['past']))
def edge(q):
    """A scale that puts an edge near H: a half of the last digit."""
    s = score(total(q['now'], q['cells'], q['days']), [total(w, q['cells'], q['days']) for w in q['past']], 2, 100, 1)
    if s[1] or s[5] is None and s[1]: return
    h, al = height(total(q['now'], q['cells'], q['days']), [total(w, q['cells'], q['days']) for w in q['past']])
    if h is None: return
    z = inverse(h)
    if abs(z) < D('0.001'): return
    best = None  # e = (2k-1) b / 2a near z
    f = F(z).limit_denominator(r.choice((2000, 10**5, 10**8)) ) ; k2, den = f.numerator, f.denominator
    # 2k-1 has to be odd: z ~ u/v, take e = u b/(2a)
    for v in range(den, 0, -1) if den < 3000 else range(den, den - 50, -1):
        u = int((z * v).to_integral_value())
        for odd in (u, u + 1, u - 1):
            if odd % 2 and v % 2 == 0 and v // 2 <= 1000:
                miss = abs(D(odd) / v - z)
                if best is None or miss < best[0]: best = (miss, v // 2, 1)
    # with b: odd*b/(2a)
    for _ in range(300):
        odd = r.choice((1, 3, 5, 7)) * (1 if z > 0 else -1); a = r.randint(10**8, 10**9); b = int((z * 2 * a / odd).to_integral_value())
        if 1 <= b <= 10**9 and a <= 1000 * b:
            miss = abs(D(odd * b) / (2 * a) - z)
            if best is None or miss < best[0]: best = (miss, a, b)
    if best: q['a'], q['b'] = best[1], best[2]; q['kind'] = 4; q['least'] = 2
qs = []
for i in range(count):
    q = make()
    if i % 6 == 0 and q['kind'] == 4 and refusal(q) == 0: edge(q)
    qs.append(q)
i, o = f't/in{seed}', f't/out{seed}'; open(i, 'w').write(''.join(line(q) + '\n' for q in qs)); subprocess.run([prog, i, o], check=True, stdout=subprocess.DEVNULL)
got = [[None if w == 'M' else int(w) for w in l.split()] for l in open(o)]; assert len(got) == len(qs)
bad = 0; c = collections.Counter(); shapes = collections.Counter(); nears = []
for n, (q, g) in enumerate(zip(qs, got)):
    wrong, notes = check(q, g); c[f'line {q["kind"]} ' + (f'refused {g[0]}' if len(g) == 1 else f'reason {g[2]}')] += 1
    for y, al, near in notes:
        c[f'score reason {y}'] += 1
        if al is not None:
            s = '<.1' if al < D('.1') else '<1' if al < 1 else '<100' if al < 100 else '<1e4' if al <= 10000 else '>1e4'
            shapes[s + (' open' if y == 5 else '')] += 1
            if y == 5 and al <= 10000: nears.append(float(near))
            elif y == 0 and near is not None: c['near<1e-9' if near < D('1e-9') else 'far'] += 1; c['answered though near<=1e-12'] += near <= D('1e-12')
    if wrong: bad += 1; print('WRONG', n, wrong, g[:8], line(q)[:600])
print(seed, count, 'wrong', bad, dict(c), dict(shapes), 'open up to 10,000:', len(nears), 'farthest', max(nears, default=None))
