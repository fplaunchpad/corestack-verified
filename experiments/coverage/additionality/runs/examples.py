"""The examples of ../rule_1.md and ../rule_2.md, worked out by the two programs and checked. Any Python 3."""
from fractions import Fraction as Q
import rule_1 as one, rule_2 as two
from rule_1 import M

U = one.UNIT; N = 0


def same(name, have, want):
    global N
    N += 1; print(f'{name:34} {have}'); assert have == want, (name, want)


def refused(name, f, *a, **k):
    try: f(*a, **k)
    except one.Refused as e: same(name, 'refused: ' + str(e), 'refused: ' + str(e)); return
    assert False, name


print('rule 1')
print('   mm east for a degree', one.east_per_unit() * U)
for d in (0, 8, 13.5, 30, 60): print('   mm north at', d, one.north(round(d * U)))
same('1 metres', one.grid('metres', 0, 0, 30_000, 30_000, 2, 6), ([0, 1, -1], [0, 1, 2, 2, 3, 4, 5, -1]))
same('2 on a line', one.grid('metres', 0, 0, 37_500, 37_500, 1, 2), ([0, -1], [0, 1, 1]))
same('3 finer', one.grid('metres', 0, 0, 10_000, 10_000, 5, 5), ([1, 3], [1, 3]))
s = 3 * U // 10_000
same('4 degrees, 13.5 north', one.grid('degrees', 78 * U, 27 * U // 2, s, s, 4, 4), ([0, 1, 1, 2, 3, 3], [0, 1, 2, 3, 3]))
same('5 degrees, 34 north', one.grid('degrees', 78 * U, 34 * U, s, s, 4, 4), ([0, 1, 1, 2, 3, -1], [0, 1, 2, 3, 3]))
refused('6 step 0', one.grid, 'metres', 0, 0, 0, 1, 1, 1)
refused('6 beyond 60', one.grid, 'degrees', 0, 60 * U + 1, s, s, 1, 1)
row = lambda *v, **k: one.distances([[1] * len(v)], [list(v)], **k)[0]
same('7 row', row(1, 1, 1, 0), [75, 50, 25, 0])
same('8 diagonal', one.distances([[1] * 3] * 3, [[0, 1, 1], [1, 1, 1], [1, 1, 1]]), [[0, 25, 50], [25, 35, 55], [50, 55, 70]])
same('9 border 1', one.distances([[0, 1, 1, 1]], [[1, 1, 1, 0]], border=1)[0], [0, 25, 25, 0])
same('9 border 0', one.distances([[0, 1, 1, 1]], [[1, 1, 1, 0]], border=0)[0], [75, 50, 25, 0])
same('10 blank 0', row(1, -1, 1, 1, 0), [100, -1, 50, 25, 0])
same('10 blank 1', row(1, -1, 1, 1, 0, blank=1), [25, 0, 25, 25, 0])
same('11 no edge', row(1, 1), [-1, -1])
same('12 kept', one.states(1, 0, 1, 0), (1, 0, 0)); same('12 as given', one.states(1, 0, 1, 1), (1, 0, 1))
same('12 new', one.states(0, 1, 1, 0), (0, 0, 0)); same('12 not known', one.states(1, -1, 1, 0), (1, -1, -1)); same('12 not known, lost', one.states(1, -1, 0, 0), (1, -1, 0))
same('13 changes', [one.change(*p) for p in ((1, 0), (0, 1), (1, 1), (0, 0), (1, -1), (-1, 0))], [1, -1, 0, 0, 2, 2])
same('14 half', one.threshold([25, 25, 50, 50], 500), 37); same('14 half, one more', one.threshold([25, 25, 50, 50, 50], 500), 62)
same('15 one distance', one.threshold([40] * 3, 500), 52); same('15 end of a bin', one.threshold([25, 50, 50], 500), 62)
same('15 empty bins', one.threshold([25, 100, 100], 500), 112); same('15 all', one.threshold([25, 25, 50, 50], 1000), 62); same('15 none', one.threshold([], 500), None)
same('16 classes, 30', one.risk_classes([0, 500, 900, 999, 1000, -1, 7], [1] * 6 + [0], 1000, 30), [1, 13, 26, 30, 30, -1, 0])
same('17 classes, 2', one.risk_classes([0, 585, 586, 1000], [1] * 4, 1000, 2), [1, 1, 2, 2])
same('17 classes, 1', one.risk_classes([0, 1000], [1, 1], 1000, 1), [1, 1])
same('18 top 0', one.risk_classes([0, 500, 1000], [1, 1, 0], 0, 2), [1, 2, 0])
refused('19', one.risk_classes, [0, 0], [1, 1], 0, 30); refused('19', one.risk_classes, [11], [1], 10, 30)
same('19 nothing', one.risk_classes([-1, 5], [1, 0], 0, 30), [-1, 0])
sl = lambda z, e=30_000, d=30_000: one.slopes(z, [e] * len(z), [d] * len(z))
same('20 plane', sl([[0, 300, 600]] * 3), [[5711] * 3] * 3)
same('21 45 degrees', sl([[0, 3000], [0, 3000]]), [[45000] * 2] * 2)
same('22 uneven', sl([[0, 100, 600], [0, 100, 600]])[0], [1909, 5711, 9462])
same('23 missing', sl([[0, 300, M, 900], [0, 300, 600, 900]])[0], [5711, 5711, M, M])
same('24 one row', sl([[0, 300]]), [[M, M]])
same('25 sizes', sl([[0, 300], [200, 500]], 30_000, 20_000), [[8049] * 2] * 2)
same('26 steep', sl([[0, 1_000_000], [0, 1_000_000]], 1000, 1000), [[89994] * 2] * 2)

print('rule 2')
same('1 side', [two.side(h) for h in (1, 10_000, 100_000)], [4, 400, 1264])
ones = lambda h, w: [[1] * w for _ in range(h)]
same('2 lines', [two.place(p, 4) for p in range(8)], [0, 0, 1, 1, 1, 1, 2, 2]); same('2 odd', [two.place(p, 3) for p in range(6)], [0, 1, 1, 1, 2, 2])
same('3 cells', two.cells(ones(8, 8), 4, 0), ([(1, 1, 16)], 9))
a = ones(8, 8); a[3][3] = 0
same('4 a hole, whole 0', two.cells(a, 4, 0), ([(1, 1, 15)], 9)); same('4 a hole, whole 1', two.cells(a, 4, 1), ([], 9))
b = ones(8, 12); b[3][3] = 0
same('5 two cells', two.cells(b, 4, 0), ([(1, 2, 16)], 12))
c = ones(6, 4)
same('6 small', two.cells(c, 4, 0), ([(1, 0, 8), (1, 1, 8)], 4)); same('6 whole 1', two.cells(c, 4, 1), ([], 4)); same('6 none', two.cells([[0]], 4, 0), ([], 0))
P = two.P
loss = [[0] * 8 for _ in range(8)]; den = [[0] * 8 for _ in range(8)]
loss[2][2] = loss[2][3] = loss[0][0] = 1; den[2][2] = P; den[3][3] = 100; den[4][4] = -2; den[4][5] = 7; loss[4][5] = -1; loss[4][4] = 1
f, rows, w = two.residuals(ones(8, 8), loss, den, 4)
same('7 residual', (f, rows), (9, [(1, 1, 1, 16, 14, 2 * P, P + 100, 100 - P)])); same('7 map', w[2], [0, 0, 1, 1, 1, 1, 0, 0])
same('8 review', [two.review(*t) for t in ((1, 0, 0), (0, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1), (0, 0, 1), (1, 1, -1), (1, -1, 0), (1, -1, 1))], [1, 0, 2, 3, 3, 3, -1, -1, 3])
px = [(1, 1, 1, P // 2), (1, 1, 0, P // 4), (1, 1, 0, 0), (1, 1, 0, -2), (1, 1, -1, 5), (1, 0, 0, 0), (0, 1, 1, P)]
same('9 areas', two.compare(px), dict(unjudged=2, eligible=3 * P, observed=P, predicted=468_750_000, difference=-156_250_000, error=-250_000, observed_share=333_333, predicted_share=250_000))
same('10 no loss', two.compare([(1, 1, 0, 100)]), dict(unjudged=0, eligible=P, observed=0, predicted=100, difference=100, error=two.M, observed_share=0, predicted_share=0))
same('11 nothing', two.compare([(1, 0, 0, 0)]), dict(unjudged=0, eligible=0, observed=0, predicted=0, difference=0, error=two.M, observed_share=two.M, predicted_share=two.M))
same('12 halves', [two.nearest(*t) for t in ((1, 2), (-1, 2), (-3, 2), (3, 2))], [1, 0, -1, 2])
print(N, 'checked')
