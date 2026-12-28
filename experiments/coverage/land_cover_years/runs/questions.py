"""What the corrections do to a history: every history of kinds up to 7 or 8 years. The rule equals the code by check.py."""
import itertools, collections
import rule as R
K = R.KINDS[1:]; prod = itertools.product; kinds = lambda y: [R.kind(c) for c in y]
def show(name, it, total, k=3):
    it = list(it); print(f'{name}: {len(it)} of {total}', *it[:k], sep='\n    ' if it else ''); return it
def six(y, **o): return R.six_kinds(list(y), **o)
def chain(y):
    """Kinds of a whole history: six years, then one at a time."""
    o = six(y[:6])
    for t in range(5, len(y) - 1): o[t:] = [R.kind(R.finish(o[t - 1], y[t], 8, y[t + 1])), y[t + 1]]
    return o
H = list(prod(R.KINDS, repeat=6)); N = len(H); S = {y: tuple(six(y)) for y in H}
print('== v4, six years')
show('changed', (y for y in H if S[y] != y), N, 0)
runs = {y: R.runs_of(R.singles(y)) for y in H}
print('by runs of single years', sorted(collections.Counter(tuple(map(len, r)) for r in runs.values()).items()))
def pairs(y):  # without the condition on singles
    return R.pair(list(y))
show('both single years and a pair', ((y, S[y]) for y in H if runs[y] and pairs(y) is not None), N)
def run_first(y):
    r = runs[y]; q = next(q for q in r if len(q) == 2); k = R.two_way(list(y), q[0])
    for t in R.singles(k): k[t] = k[t - 1]
    return tuple(k)
C = [y for y in H if len(runs[y]) == 2 and max(map(len, runs[y])) == 2]
show('run of two before the single', ((y, S[y], run_first(y)) for y in C if run_first(y) != S[y]), len(C))
show('time backwards', ((y, S[y], S[y[::-1]][::-1]) for y in H if S[y[::-1]][::-1] != S[y]), N, 2)
show('tie to the later', ((y, S[y], tuple(six(y, later=1))) for y in H if tuple(six(y, later=1)) != S[y]), N, 2)
second = show('second run changes', ((y, S[y], S[S[y]]) for y in H if S[S[y]] != S[y]), N, 4)
left = show('single years left', ((y, S[y]) for y in H if R.singles(S[y])), N, 2)
print('single years left at places', collections.Counter(tuple(t + 1 for t in R.singles(o)) for _, o in left))
show('second run changes and no single left', (x for x in second if not R.singles(x[1])), N, 4)
def rounds(y):
    n = 0
    while S[y] != y: y = S[y]; n += 1
    return n
print('runs until nothing changes', collections.Counter(map(rounds, H)))
show('kind that was in no year', (y for y in H if not set(S[y]) <= set(y)), N)
show('gap filled or made', (y for y in H if any((a == 0) != (b == 0) for a, b in zip(y, S[y]))), N)
show('one change of kind for good, altered', (y for y in H if sum(a != b for a, b in zip(y, y[1:])) == 1 and S[y] != y), N)
show('kind of the last two years changed in both', ((y, S[y]) for y in H if y[4] == y[5] != S[y][5] and S[y][4] != y[4]), N, 6)
F = [y for y in H if y[0] == y[1] == 6]
show('forest twice, then gone in y5 and y6, given as forest', ((y, S[y]) for y in F if 6 not in y[4:] and 6 in S[y][4:]), len(F), 6)
print('most forest-free years shown as forest', max((sum(a != 6 and b == 6 for a, b in zip(y, S[y])), y, S[y]) for y in H))
print('6 6 7 7 6 6 ->', S[6, 6, 7, 7, 6, 6], ' 6 6 7 12 6 6 ->', S[6, 6, 7, 12, 6, 6], ' 6 6 6 7 6 6 ->', S[6, 6, 6, 7, 6, 6])
show('pair of water years by water', (y for y in H if not runs[y] and (t := pairs(y)) is not None and y[t - 1] == 2), N)
print('== v4, one year at a time')
G = list(prod(K, repeat=7)); ch = {y: tuple(chain(y)) for y in G}
show('year 6 changed although year 7 has the same kind', (y for y in G if y[5] == y[6] and ch[y][5] != y[5]), len(G))
show('year 6 as published first is not as finished', ((y, S[y[:6]][5], o[5]) for y, o in ch.items() if S[y[:6]][5] != o[5]), len(G), 3)
show('years 1 to 5 changed by year 7', (y for y, o in ch.items() if S[y[:6]][:5] != o[:5]), len(G))
def one(y):
    o = list(y)
    for t in range(1, len(y) - 1): o[t] = R.kind(R.finish(o[t - 1], y[t], 8, y[t + 1]))
    return tuple(o)
J = [y for y in H if 0 not in y]
show('one year at a time from the start, other than the six-year rule in years 1 to 5', ((y, S[y], one(y)) for y in J if S[y][:5] != one(y)[:5]), len(J), 4)
show('one at a time, second run', (y for y in J if one(one(y)) != one(y)), len(J))
show('one at a time, single years left', (y for y in J if R.singles(one(y))), len(J))
show('one at a time, a year changed that has the kind of the next', (y for y in J if any(y[t] == y[t + 1] and one(y)[t] != y[t] for t in range(5))), len(J))
show('window from year 2 and not from year 1, years 3 to 5', ((y, ch[y], (y[0],) + S[y[1:]]) for y in G if ch[y][2:5] != S[y[1:]][1:4]), len(G), 2)
z = [y for y in prod((6, 7), repeat=9)]; print('9 years of 6 and 7, most years 7 that end as 6:', max((sum(a == 7 and b == 6 for a, b in zip(y, chain(y))), y, chain(y)) for y in z))
print('== v3'); Q = [9, 10, 11, 9, 10, 11, 9, 10]
kk = lambda y, **o: tuple(kinds(R.v3(y, Q, **o)))
for n in (5, 6, 7):
    G = list(prod(K[:-1], repeat=n)); V = {y: kk(y) for y in G}; m = len(G); print('-- years', n)
    show('changed', (y for y in G if V[y] != y), m, 0)
    show('second run changes', ((y, V[y], V[V[y]]) for y in G if V[V[y]] != V[y]), m, 3)
    show('windows from the last to the first', ((y, V[y], kk(y, back=True)) for y in G if kk(y, back=True) != V[y]), m, 2)
    show('without the second pass', (y for y in G if kk(y, passes=(1, 3)) != V[y]), m)
    show('kind that was in no year', ((y, V[y]) for y in G if not set(V[y]) <= set(y)), m, 3)
    show('one change of kind for good, altered', ((y, V[y]) for y in G if sum(a != b for a, b in zip(y, y[1:])) == 1 and V[y] != y), m)
    if n < 7:
        W = {y: kk(y) for y in prod(K[:-1], repeat=n + 1)}
        for t in range(n): show(f'year {t + 1} changed by one more year', ((y, V[y[:-1]], o) for y, o in W.items() if o[t] != V[y[:-1]][t]), len(W), 1)
Z = list(prod((0,) + K[:-1], repeat=6))
show('fill, second run', (y for y in Z if R.fill(R.fill(y)) != R.fill(y)), len(Z))
