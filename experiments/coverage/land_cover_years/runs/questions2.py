"""More questions, see questions.py."""
import collections, itertools, numpy as np, rule as R, project as P
from questions import H, N, S, runs, pairs, show, chain, kk, K
print('== more')
def pair_first(y):
    k = list(y); t = pairs(y)
    if t is not None: k[t] = k[t + 1] = k[t - 1]
    return tuple(R.six_kinds(k)) if t is None else tuple(k)
show('pair before single years', ((y, S[y], pair_first(y)) for y in H if pair_first(y) != S[y]), N, 2)
def lost(y, o):
    """Two or more equal years in a row of which none keeps its kind."""
    return any(y[t] == y[t + 1] != o[t] and o[t + 1] != y[t] for t in range(len(y) - 1))
l = show('six years: two equal years in a row, both changed', (y for y in H if lost(y, S[y])), N, 0)
shape = lambda y: tuple('AB'[k != y[0]] for k in y)
print('   by form', collections.Counter(''.join(shape(y)) if len(set(y)) == 2 else 'three kinds' for y in l), [(y, S[y]) for y in l if y[0] != y[1]][:3])
G = list(itertools.product(K, repeat=7))
l7 = [y for y in G if lost(y, chain(y))]; print('seven years: two equal years in a row, both changed', len(l7), l7[:3])
l7 = [y for y in G if any(y[t] == y[t+1] == y[t+2] and y[t] not in chain(y)[t:t+3] for t in range(5))]; print('seven years: three equal years in a row, all changed', len(l7))
for y in ((6, 6, 7, 6, 7, 7), (6, 6, 7, 6, 7, 7, 7), (6, 6, 7, 6, 7, 6, 7, 6, 7), (6, 6, 6, 6, 6, 8), (6, 6, 6, 6, 6, 8, 6), (6, 6, 6, 6, 6, 8, 8), (6, 7, 6, 7, 6, 7), (6, 7, 6, 7, 6, 7, 7)):
    print('v4', y, '->', chain(y), ' v3', kk(y) if len(y) < 9 else '')
# the old file, where nothing calls it: same as third = 1 with one crop class for all years and no built, tree, built
h = [y for y in itertools.product((1, 2, 6, 7, 8, 12), repeat=7) if not any(y[t:t+3] == (1, 6, 1) for t in range(5))]
o = P.v3_years('old', np.array(h).T, np.full((7, len(h)), 9)).T.tolist(); w = [R.v3(y, [9] * 7, 1) for y in h]
bad = [(y, a, b) for y, a, b in zip(h, o, w) if a != b]; print('old v3 file against third = 1:', len(h), 'different', len(bad), bad[:3])
y = [8, 8, 9, 6, 11, 8, 9]; q = [8, 9, 10, 11, 8, 9, 10]; f = lambda n: P.v3_years(n, np.array([y]).T, np.array([q]).T)[:, 0].tolist(); print('crop class', q, 'raw', y, 'old', f('old'), 'tehsil', f('tehsil'))
y = [1, 1, 6, 1, 6, 1, 1]; print('raw', y, 'old', P.v3_years('old', np.array([y]).T, np.array([q]).T)[:, 0].tolist(), 'tehsil', P.v3_years('tehsil', np.array([y]).T, np.array([q]).T)[:, 0].tolist())
# repeating the six-year rule: each round that changes something lowers the number of changes of kind from year to year
steps = lambda y: sum(a != b for a, b in zip(y, y[1:]))
for o in ({}, dict(later=1), dict(same=1), dict(later=1, same=1)):
    M = {y: tuple(R.six_kinds(list(y), **o)) for y in H}
    def rounds(y):
        n = 0
        while M[y] != y: y = M[y]; n += 1
        return n
    print('rounds that change something', o, max(map(rounds, H)), 'lower each time', all(steps(M[y]) < steps(y) for y in H if M[y] != y))
every = {a: tuple(b for b in K if b != a) for a in K}; print('the same if all pairs are allowed', all(steps(m) < steps(y) for y in H if (m := tuple(R.six_kinds(list(y), 0, 1, every))) != y))
print('new kinds in version 3', {k for y in itertools.product((1, 2, 6, 7, 8, 12), repeat=6) for k in set(kk(y)) - set(y)})
def places(k): return [t for t in (1, 2, 3) if k[t-1] == k[t+2] and k[t] != k[t-1] != k[t+1] and (t >= 2 and k[t-2] == k[t-1] or t < 3 and k[t+3] == k[t-1])]
print('most pairs in one history: equal kinds too', max(len(places(y)) for y in H), ', only different kinds', max(sum(y[t] != y[t+1] for t in places(y)) for y in H))
