"""The worked examples of rule.md, and random maps on which the plain and the fast form of the rule are compared."""
import numpy as np
import rule as R
from rule import M, NONE
E8 = 100_000_000
rng = np.random.default_rng(3)


def same(name, a, b): assert np.array_equal(np.asarray(a), np.asarray(b)), (name, a, b); print('ok  ', name)
def flat(H, s=30_000): return np.full(H, s), np.full(H, s), np.full(H, s * s // 100)
def text(m): return '\n'.join(' '.join({M: '?', NONE: '-'}.get(int(v), str(int(v))) for v in row) for row in m)
def grid(s): return np.array([[M if c == '?' else int(c) for c in r.split()] for r in s.strip().splitlines()])


print('--- trees')
same('1 usual', [R.usual(*x, v) for x in [(6, 13, 8), (6, 8, 13), (8, 10, 6), (6, 0, 13), (6, 0, 8), (0, 0, 6)] for v in ('tree', 'class')], [1, 1, 1, 0, 0, 0, 1, M, M, M, M, M])
same('2 glc', [R.glc(x) for x in (51, 185, 184, 120, 0, 250, 15)], [1, 1, 0, 0, M, M, M])
c = np.array([[6, 6, 8, 8, 8], [6, 13, 8, 8, 8], [13, 13, 8, 0, 0], [12, 12, 12, 0, 0], [12, 12, 12, 0, 0]])
for v in ('class', 'tree'): print('3', v, R.coarser(c, v)[0].tolist())
c = np.array([[6, 6, 8, 8, 8], [13, 13, 10, 8, 8], [8, 10, 10, 8, 8], [8, 8, 8, 8, 8], [8, 8, 8, 8, 8]])
c4 = np.array([[8, 6, 6, 8, 8], [13, 8, 13, 8, 8], [8, 13, 8, 8, 8], [8, 8, 8, 8, 8], [8, 8, 8, 8, 8]])
for x in (c, c4):
    w = {k: sum(p * q for a, p in R.quarters(0) for b, q in R.quarters(0) if x[a, b] == k) for k in range(1, 14)}
    print('4 quarters of', {k: n for k, n in w.items() if n}, {v: int(R.coarser(x, v)[0][0, 0]) for v in ('class', 'tree')})

print('--- patches, pixels of 30 m by 30 m, 900 m2 each: 12 pixels are 1.08 ha')
w, h, a = flat(6)
t = np.zeros((6, 7), int); t[1:5, 1:4] = 1
s, f = R.plain_patches(t, *flat(6)); print('5 twelve pixels: size', set(s[t == 1].tolist()), 'fringe', int((f == 1).sum()))
t[4, 3] = 0; s, f = R.plain_patches(t, *flat(6)); print('6 eleven: size', set(s[t == 1].tolist()), 'fringe', int((f == 1).sum()))
t = np.zeros((6, 7), int); t[0:2, 0:3] = 1; t[2:4, 3:6] = 1
for j in (8, 4): print('7 two of six at a corner, join', j, set(R.plain_patches(t, *flat(6), join=j)[0][t == 1].tolist()))
t = np.zeros((9, 9), int); t[1:8, 1:8] = 1; s, f = R.plain_patches(t, *flat(9)); print('8 seven by seven:\n' + text(f))
t[4, 4] = 0; print('9 with a hole of one pixel:\n' + text(R.plain_patches(t, *flat(9))[1]))
t[4, 4] = M; print('10 with a gap of one pixel:\n' + text(R.plain_patches(t, *flat(9))[1]))
t = np.ones((7, 7), int); t[:, 6] = 0
for o in (M, 0): print('11 forest up to the border of the grid, outside', 'missing' if o == M else 'no tree', '\n' + text(R.plain_patches(t, *flat(7), outside=o)[1]))
t = np.zeros((4, 4), int); t[1:3, 1:3] = 1; t[0, 0] = M; print('12 small beside a gap: size', set(R.plain_patches(t, *flat(4))[0][t == 1].tolist()), 'fringe', set(R.plain_patches(t, *flat(4))[1][t == 1].tolist()))
for s_ in (10_000, 25_000, 30_000): print('13 pixels of', s_ // 1000, 'm: rows of fringe along a straight edge', sum(1 for k in range(9) if (2 * k + 1) * s_ < 2 * R.FRINGE))
print('14 areas: 16 pixels of 6.25 m2 x 100', 16 * 6_250_000 >= E8, ' one cm2 less', 16 * 6_250_000 - 1 >= E8)

print('--- change')
v = [0, 1, 2, M]; print('15', [[int(R.change(np.array(x), np.array(y))) for y in v] for x in v])

z = np.zeros((5, 5), int); s, f = R.plain_patches(z, *flat(5)); print('25 no trees: size', set(s.ravel().tolist()), 'ring', set(f.ravel().tolist()), 'change', set(R.change(s, s).ravel().tolist()))
for lat in (13.5, 24): print('   pixels of 25 m in 1 ha at', lat, int(np.ceil(E8 / R.ground(lat, 25 / 111319.49, 25 / 111319.49, 1)[2][0])))

print('--- shrubs')
for lat in (0, 13.5, 28.6, 35):
    kx, ky = R.scales(lat); d = 30 / 111319.49079327358; g = int(kx * d + .5), int(ky * d + .5); k = R.reach(*g, R.CIRCLE, False)
    print(f'16 latitude {lat}: pixel {g[0] / 1000:.2f} m by {g[1] / 1000:.2f} m, pixels in the circle', sum((2 * j + 1) * (1 if i == 0 else 2) for i, j in enumerate(k)))
c = np.full((9, 9), 8); c[4, 4] = 6; dist = {(i, j): i * i + j * j for i in range(-3, 4) for j in range(-3, 4) if (i * i + j * j) * 900 <= 10000}
order = sorted((k for k in dist if k != (0, 0)), key=lambda k: (dist[k], k))
def with_shrubs(n, gaps=0):
    m = c.copy()
    for i, j in order[:n]: m[4 + i, 4 + j] = 12
    for i, j in order[n:n + gaps]: m[4 + i, 4 + j] = 0
    return m
for n, g in ((18, 0), (19, 0), (18, 1), (17, 1), (19, 17)):
    r = R.plain_context(with_shrubs(n, g), *flat(9)[:2], outside=0); print(f'17 {n} of {len(dist)} shrubs, {g} missing: tree', 'missing' if r[4, 4] == M else r[4, 4], ' shrubs with code 2:', int((r == 2).sum()))
m = with_shrubs(36); m[4, 4] = 13; print('18 plantation among shrubs', R.plain_context(m, *flat(9)[:2], outside=0)[4, 4])
print('19 three years', [int(R.usual_context(*map(np.array, x), tie)) for x in [(1, 1, 0), (1, 2, 0), (1, M, 1), (1, M, 0)] for tie in ('smallest', 'middle')])

print('--- canopy and change')
print('20', [int(R.canopy(np.array(v), np.array(t), 2, g)) for v, t in ((1, 1), (0, 1), (2, 1), (1, 0), (M, 1), (1, M)) for g in ('drop', 'name')])
rows = [(1, 1, 0), (1, 1, -1), (1, 1, 5), (1, 1, M), (1, 1, -2), (3, 0, -1), (0, 4, 1), (0, 0, 1), (M, M, 1), (3, 1, 0), (3, 1, -1), (2, 2, 0), (1, 0, -1)]
for x in rows: print('21', *('?' if v == M else v for v in x), ' code', int(R.overall(*map(np.array, x))), ' blank name, clash open', int(R.overall(*map(np.array, x), 'name', 'open')))

for x in [(M, 1, 0), (M, 1, -1), (M, 0, -1), (3, M, 0), (M, M, 1)]:
    print('22', *('?' if v == M else v for v in x), [int(R.overall(*map(np.array, x), clash=k, gaps=g)) for k, g in (('order', 'none'), ('order', 'open'), ('open', 'none'))])
print('21b 3 1 ?', [int(R.overall(*map(np.array, (3, 1, M)), b, k)) for b in ('drop', 'name') for k in ('order', 'open')])
who = np.array([[0, 0, 2], [1, 1, 2], [2, 2, 0]]); years = [np.array(q)[who] for q in ((6, 6, 8), (6, 8, 8), (8, 6, 8))]
for v in ('class', 'tree'):
    one = [R.coarser(q, v)[0] for q in years]; print('23', v, 'years first', R.both_steps(*years, v)[0][0, 0], ' 25 m first', R.usual_map(*(np.where(q == 1, 6, 8) for q in one), 'tree')[0, 0])
c = np.full((11, 11), 12); c[5, 5] = 6; w_ = np.full(11, 35_000); w_[5] = 30_000; r = R.plain_context(c, w_, np.full(11, 30_000), 0); print('24 tree', r[5, 5], 'shrub in its row, three columns away', r[5, 8], ' one row up', r[4, 8])
print('24b one shrub alone, beyond the grid open and none', [int(R.plain_context(np.array([[12]]), np.array([30_000]), np.array([30_000]), o)[0, 0]) for o in (M, 0)])

print('--- plain against fast')
n = 0
for k in range(120):
    H, D = rng.integers(1, 15, 2); lat = rng.uniform(-35, 35); d = rng.choice([25, 30, 33, 20]) / 111319.49
    w, h, a = R.ground(lat, d, d, H); w = w + rng.integers(0, 4000, H) * (k % 3 == 0); t = rng.choice([1, 0, M], (H, D), p=[.75, .22, .03] if k % 2 else [.9, .06, .04])
    for o in (0, M):
        for j in (4, 8):
            x, y = R.plain_patches(t, w, h, a, o, j, 5 * 9 * 10**6), R.patches(t, w, h, a, o, j, 5 * 9 * 10**6); assert all(np.array_equal(p, q) for p, q in zip(x, y)); n += H * D
        c = rng.choice([6, 13, 12, 8, 0], (H, D), p=[.2, .05, .55, .18, .02]); assert np.array_equal(R.plain_context(c, w, h, o), R.context(c, w, h, o))
for k in range(300):
    a = rng.integers(0, 14, 3)
    for v in ('tree', 'class'): assert int(R.usual_map(*(np.array(x) for x in a), v)) == R.usual(*map(int, a), v)
print('ok  ', n, 'pixels of patches')
