"""The wide test build (bounds of c 0.1 apart) against the oracle: a slope is not decided when both ends of c - 0.05 .. c + 0.05 differ. wide.py PROG COUNT SEED"""
import sys, random, subprocess, pathlib, collections; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import oracle as o; from fractions import Fraction as F; from decimal import Decimal as D
prog, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); exact = o.steep
def loose(own, w, e, s, n, per, edge, row, deg, top, und):
    if None in (own, w, e, s, n): return None, 1
    X, Y = (e-w)**2, (n-s)**2; K = F(top, und)*F(2*deg, 1000*per)**2-Y; c = o.cos2(F(edge)-F(2*row+1, 2*per)); lo, hi = (c-D('0.05'))*o.d(K) <= X, (c+D('0.05'))*o.d(K) <= X
    return (None, 5) if lo != hi else (int(lo), 0)
def ans(q):
    st, why = loose(*q[1:12]) if not o.fault(q[1:6], *q[6:12]) else (0, 0)
    if why != 5: return o.ans(q)
    if q[0] == 1: return [0, None, 5]
    both = []
    for v in (1, 0): o.steep = lambda *a: (v, 0); both.append(o.ans(q))
    o.steep = exact; a, b = both
    if len(a) == 1: return a
    same = lambda u, v: u if u == v else None
    return [0, None, 5, a[3], a[4], same(a[5], b[5]), 5 if a[5] != b[5] else 0, *(same(u, v) for u, v in zip(a[7:], b[7:]))]
qs = [o.make(r) for _ in range(count)]; txt = lambda q: ' '.join('M' if v is None else str(v) for v in q); f = pathlib.Path(prog).parent/'wq'; f.write_text('\n'.join(map(txt, qs))+'\n'); subprocess.run([prog, f, str(f)+'.out'], check=True, stdout=subprocess.DEVNULL)
got = pathlib.Path(str(f)+'.out').read_text().splitlines(); w = [(txt(q), txt(ans(q)), g) for q, g in zip(qs, got, strict=True) if txt(ans(q)) != g]; und = [(q, g.split()) for q, g in zip(qs, got) if g.startswith('0 M 5')]
print(count, 'questions', len(w), 'differ;', len(und), 'not decided;', collections.Counter((q[12], g[5], g[6]) for q, g in und if q[0] == 2 and q[12] in (5, 6, 7, None))); [print(*x, sep=' | ') for x in w[:4]]
