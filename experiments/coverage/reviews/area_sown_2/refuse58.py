"""The refusals of entry 58 from the words of rule.md, each fault alone and two faults in each order, against the runner. refuse58.py RUN"""
import itertools, subprocess, sys
base = lambda n=9: dict(n=n, season=n - 1, r=1, c=2, ground=[100], maps=[[8, 9] for _ in range(n)])
def num(k, v): return lambda q: q.__setitem__(k, v)
def cell(j, v): return lambda q: q['maps'][j].__setitem__(0, v) if len(q['maps']) > j and q['maps'][j] else None
F = {'season -1': num('season', -1), 'season n': lambda q: q.__setitem__('season', q['n']), 'season 0': num('season', 0), 'season n-1': lambda q: q.__setitem__('season', q['n'] - 1),
     'ground 0': num('ground', [0]), 'ground max': num('ground', [2 * 10**9]), 'ground max+1': num('ground', [2 * 10**9 + 1]), 'ground -1': num('ground', [-1]), 'value -2 in 2017': cell(0, -2),
     'value -2 in the year': cell(-1, -2), 'value -1 in 2018': cell(1, -1), 'value 0 in 2017': cell(0, 0), 'value 14 in the year': cell(-1, 14), 'all outside': lambda q: q.__setitem__('maps', [[-1, -1] for _ in q['maps']]),
     'no crop': lambda q: q.__setitem__('maps', [[6, 9] for _ in q['maps']])}
def words(q):
    m = q['maps']
    if q['n'] < 8 or not 0 <= q['season'] < q['n'] or any(not 1 <= g <= 2 * 10**9 for g in q['ground']) or any(v < -1 for x in m for v in x) or any((x[p] == -1) != (m[0][p] == -1) for x in m for p in (0, 1)): return 'refused'
    g = q['ground'][0]; ok = lambda v: 1 <= v <= 13; s = q['season']; com = [p for p in (0, 1) if all(ok(m[k][p]) for k in range(8)) and ok(m[s][p])]; land = g * sum(v != -1 for v in m[s])
    if not com: return f'no common land 0 {land}'
    k = lambda y: g * sum(m[y][p] in (8, 10, 11) for p in com); a, u = k(s), sum(map(k, range(8)))
    if u == 0: return f'never {g*len(com)} {land}'
    return f'percent {a} {u} {80_000*a//u} {2 if 32*a <= 3*u else 1 if 160*a < 17*u else 0} {g*len(com)} {land}'
L = []
for n in (0, 1, 3, 7, 8, 9, 10, 16, 17, 40):
    for f in [()] + [(a,) for a in F] + list(itertools.permutations(F, 2)):
        q = base(n)
        for a in f:
            try: F[a](q)
            except IndexError: pass
        L.append((f'sown {n} {q["season"]} 1 2 ' + ' '.join(map(str, q['ground'] + [v for m in q['maps'] for v in m])), words(q), n, f))
out = subprocess.run([sys.argv[1]], input='\n'.join(x[0] for x in L) + '\n', capture_output=True, text=True).stdout.splitlines()
bad = [(x[2:], o, x[1]) for x, o in zip(L, out) if o != x[1]]; print(len(L), 'inputs,', len(out), 'answers,', sum(x[1] == 'refused' for x in L), 'to refuse,', len(bad), 'differ', bad[:6])
