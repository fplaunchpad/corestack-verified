"""Entry 299 from sections 1 and 2 of rule_1.md (and T1 1, 2, 15), with exact fractions. Written before model.py was read."""
import random, subprocess, sys, signal
from fractions import Fraction as F
from math import floor
signal.alarm(900)
R = lambda q: floor(q + F(1, 2))
def answer(q):
    """q: gaps absent single over (0/1) and rows of 17 cells (value or None, why)."""
    gaps, absent, single, over, rows = q
    k = [0]*8; first = [0]*8; top = [F(0)]*8; low = [F(0)]*8; farms = []
    for row in rows:
        area, pl, sl = row[:3]
        land = [(0, 0) if absent == 1 and c[1] == 2 else c for c in row[3:]]
        needed = [area] if over == 1 else [area, pl, sl]
        gone = [c[1] for c in needed if c[1]]
        w = (None, gone[0]) if gone else ((area[0] if over else F(area[0])*(pl[0]+sl[0])), 0)
        def tot(cs):
            g = [c[1] for c in cs if c[1]]
            return (None, g[0]) if g else (sum(c[0] for c in cs), 0)
        s, p = land[:7], land[7:]
        fs = tot(s[3:]); fp = tot([p[3], p[5], p[6]] if single else p[3:])
        farms += [fs, fp]
        for i, x in enumerate([*s[:3], fs, *p[:3], fp]):
            why = x[1] or w[1]
            if why: first[i] = first[i] or why
            else: k[i] += 1; top[i] += w[0]*x[0]; low[i] += w[0]
    out = [0]
    for i in range(8):
        why = first[i] if (gaps == 0 or k[i] == 0) else 0
        if not why and low[i] == 0: why = 5
        out += ['M', why] if why else [R(F(top[i], low[i])), 0]
    out += k
    for v, why in farms: out += ['M', why] if why else [v, 0]
    return ' '.join(map(str, out))
def line(q):
    g, a, s, o, rows = q
    return ' '.join(['2 299 %d 0 %d %d %d %d' % (len(rows), g, a, s, o)] + ['%s %d' % ('M' if c[1] else c[0], c[1]) for r in rows for c in r])
def ask(program, questions, tmp):
    open(tmp+'/in', 'w').write(''.join(line(q)+'\n' for q in questions))
    subprocess.run([program, tmp+'/in', tmp+'/out'], check=True, timeout=300, stdout=subprocess.DEVNULL)
    return open(tmp+'/out').read().splitlines()
def made(r, kind):
    W = {'many': 300, 'few': r.choice([20, 60])}.get(kind, r.randint(1, 6))
    big = kind == 'large'
    A = lambda: r.choice([0, 1, 10**14, 10**14-1, r.randint(0, 10**14)]) if big else r.choice([0, 1, 2, 3, r.randint(0, 9)])
    S = lambda: r.choice([0, 1, 10**6, 10**6-1, r.randint(0, 10**6)]) if big else r.choice([0, 0, 1, 2, r.randint(0, 5)])
    pm = {'few': .97, 'many': r.choice([0, .02, .3])}.get(kind, r.choice([0, 0, .05, .2, .6]))
    rows = []
    for _ in range(W):
        v = [A()] + [S() for _ in range(16)]
        if kind == 'zero': v[r.choice([0, 0, 1])] = 0
        if kind == 'zero' and v[1] == 0: v[2] = 0
        c = [(x, 0) for x in v]
        if kind == 'part':
            for i in r.choice([[0], [1], [2], [1, 2], [0, 1], [0, 2], [0, 1, 2], [], []]): c[i] = (None, r.randint(1, 5))
        elif kind == 'few':
            if r.random() < pm:
                for i in r.choice([[0], [1], [2], range(3, 10), range(10, 17), [r.randint(0, 16)], range(17)]): c[i] = (None, r.randint(1, 5))
        else: c = [(None, r.randint(1, 5)) if r.random() < pm*(1 if kind != 'plain' else .3) else x for x in c]
        rows.append(c)
    if kind == 'half':     # two halves of one weight, shares one apart
        rows = rows[:1]*1; a = r.randint(1, 10**14); p, s = r.randint(0, 10**6), r.randint(1, 10**6)
        one = [(a, 0), (p, 0), (s, 0)] + [(r.randint(0, 10**6-1), 0) for _ in range(14)]
        two = [(a, 0), (s, 0), (p, 0)] + [(c[0]+r.choice([0, 1, 1]), 0) for c in one[3:]]
        rows = [one, two]
    return rows
if __name__ == '__main__':
    r = random.Random(int(sys.argv[2])); qs = []; kinds = ['plain', 'large', 'part', 'zero', 'half', 'few']
    for kind in kinds:
        for i in range(int(sys.argv[3])):
            for m in range(16): qs.append((m & 1, m >> 1 & 1, m >> 2 & 1, m >> 3 & 1, made(r, kind)))
    for m in range(16): qs += [(m & 1, m >> 1 & 1, m >> 2 & 1, m >> 3 & 1, made(r, 'many')) for _ in range(3)]
    got = ask(sys.argv[1], qs, sys.argv[4]); bad = [i for i, (q, g) in enumerate(zip(qs, got, strict=True)) if answer(q) != g]
    miss = sum(' M ' in answer(q) for q in qs); print(len(qs), 'questions,', len(bad), 'differ,', miss, 'with a missing figure')
    for i in bad[:3]: print(line(qs[i])[:400], '\n got', got[i][:200], '\nmine', answer(qs[i])[:200])
