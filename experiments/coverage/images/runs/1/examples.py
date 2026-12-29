"""The examples of rule_1.md and rule_2.md: the answers written there, worked out by hand from the words, against rule.py. The numbers are those of the examples, those of rule_2.md begin with 2/."""
import rule as r
N = None; DAY = r.DAY; n = 0
def same(name, got, want):
    global n; n += 1
    if got != want: print('DIFFERENT', name, got, want)
day = lambda y, m, d: r.first_of(y, m) + d - 1
# 2
same('1a', day(1970, 1, 1), 0); same('1b', day(2022, 7, 1), 19174); same('1c', day(2024, 3, 1) - day(2024, 2, 1), 29); same('1d', day(2100, 3, 1) - day(2100, 2, 1), 28); same('1e', r.first_of(2022, 14), day(2023, 2, 1))
A, B = day(2022, 7, 1), day(2023, 6, 30)
for end, k, last in (('cut', 27, (B, B)), ('whole', 27, (B, B + 16)), ('fit', 25, (B - 28, B - 12))): w = r.steps(A, B, 14, 16, end); same('2 ' + end, (len(w), w[-1]), (k, last))
w = r.steps(A, B, 14, 16, 'cut'); same('2 last but one', (w[-2][0] - A, w[-2][1] - A), (350, 364))
for end, k, last in (('cut', 23, (A + 352, A + 364)), ('whole', 23, (A + 352, A + 368)), ('fit', 22, (A + 336, A + 352))): w = r.steps(A, B, 16, 16, end); same('3 ' + end, (len(w), w[-1]), (k, last))
same('4', r.steps(10, 10, 16, 16, 'cut'), [(10, 10)]); same('4 fit', r.steps(10, 10, 16, 16, 'fit'), []); same('4 fit 26', r.steps(10, 26, 16, 16, 'fit'), [(10, 26)])
same('5', r.months(2022, 6, 2), [(day(2022, 6, 1), day(2022, 7, 1)), (day(2022, 7, 1), day(2022, 8, 1))]); same('5 year', r.year(2023)[1] - r.year(2023)[0], 366); same('5 year b', r.year(2022)[1] - r.year(2022)[0], 365)
t = [(0, 1), (DAY - 1, 2), (DAY, 4), (2 * DAY - 1, 8), (2 * DAY, 16)]; same('6', r.inside(t, (1, 2)), [4, 8]); same('6 India', r.inside(t, (1, 2), 330), [2, 4]); same('6 Peru', r.inside(t, (1, 2), -300), [8, 16])
# 3
f = r.figure; S = [4, N, 1, 10, 2]
same('7', [f(S, w, p=p, a=2)[0] for w, p in (('sum', 0), ('mean', 0), ('count', 0), ('largest', 0), ('percentile', 50), ('percentile', 95), ('percentile', 0), ('percentile', 100), ('percentile', 25))], [34, 9, 8, 20, 6, 20, 2, 20, 3]); same('7 mean 100', f(S, 'mean', a=100), (425, 0, 5, 4, 4))
same('8', [f(range(1, k + 1), 'percentile', p=95, a=2)[0] for k in (19, 20, 21, 39, 40)], [38, 39, 40, 76, 77])
same('9', [f([1000, 1001, N, 1002], 'count', l)[0] for l in (1999, 2000, 2001, 2002, 2003)], [3, 2, 2, 1, 1])
same('10', f([1000, 999], 'sum', 2000, none_kept='zero'), (0, 3, 2, 2, 0)); same('10b', f([1000, 999], 'sum', 2000), (N, 3, 2, 2, 0))
same('11', [f(x, 'sum', no_image='zero')[:2] for x in ([], [N], [0])], [(0, 1), (N, 2), (0, 0)])
same('12', [f(x, 'mean')[0] for x in ([1, 2], [-1, -2], [-1, -1, -2], [0, 0, 1])], [2, -1, -1, 0])
same('13', [f([301, 300, 299, N, 5000], w, 600, a=1, b=10)[0] for w in ('sum', 'mean', 'largest')], [530, 265, 500]); same('13 count', f([301, 300, 299, N, 5000], 'count', 600), (2, 0, 5, 4, 2))
same('14', [f([23232, 23233, 23234], 'count', 46465), f([23232, 23233], 'percentile', p=50, a=2)[0]], [(2, 0, 3, 3, 2), 46465])
# 4
g = lambda c, tie='low': r.frequent([(i, v) for i, v in enumerate(c)], (0, 1), tie)
same('15', [g([4, 0], x) for x in ('low', 'late', 'none')], [(0, 0, 1, 2, 2), (0, 0, 1, 2, 2), (N, 3, 1, 2, 2)]); same('15b', [g([0, 4], x)[0] for x in ('low', 'late', 'none')], [0, 4, N])
same('16', [g([4, 1, 4, 1, 7], x) for x in ('low', 'late')], [(1, 0, 2, 5, 2), (1, 0, 2, 5, 2)]); same('16b', g([1, 4, 1, 4, 7], 'late')[0], 4); same('17', g([4, 4, 0]), (4, 0, 2, 3, 1)); same('18', [g([]), g([N, N]), g([N, 6])], [(N, 1, 0, 0, 0), (N, 2, 0, 0, 0), (6, 0, 1, 1, 1)])
same('19', r.frequent([(5, 4), (5, 1)], (0, 1), 'late')[0], 1)
# 5
def eight(y): b, e = day(y, 1, 1), day(y + 1, 1, 1); return [(d, 4 * min(8, e - d), min(8, e - d)) for d in range(b, e, 8)]
y3, y4 = eight(2022) + eight(2023), eight(2023) + eight(2024); m = lambda y, k: (r.first_of(y, k), r.first_of(y, k + 1)); q = r.spans
same('20', [q(y3, m(2023, 4), 'start', 'total')[0], q(y4, m(2024, 4), 'start', 'total')[0], q(y3, m(2023, 4), 'days', 'total', 30)[0], q(y4, m(2024, 4), 'days', 'total', 30)[0]], [96, 128, 120, 120])
same('21', [q(y3, m(2022, 12), 'start', 'mean', a=1000), q(y4, m(2024, 12), 'start', 'mean', a=1000)[0], q(y3, m(2022, 12), 'days', 'mean', a=1000)], [(3625, 0, 4, 29), 3750, (4000, 0, 5, 31)])
c = [(97, 80, 8), (105, N, 8), (113, 16, 8), (121, 24, 8), (129, 40, 5)]; w = (100, 131)
same('22', [q(c, w, 'start', 'total'), q(c, w, 'days', 'total', 1), q(c, w, 'days', 'total', 23), q(c, w, 'days', 'total', 24), q(c, w, 'days', 'mean', 1, 100)], [(80, 0, 3, 21), (106, 0, 4, 23), (106, 0, 4, 23), (N, 3, 4, 23), (461, 0, 4, 23)]); same('22b', q(c, w, 'start', 'mean', 1, 100), (333, 0, 3, 21))
same('23', [q([], w, 'days', 'total'), q([(92, 5, 8)], w, 'days', 'total'), q([(93, 8, 8)], w, 'days', 'total'), q([(100, N, 8)], w, 'days', 'total'), q([(131, 5, 8)], w, 'start', 'total')], [(N, 1, 0, 0), (N, 1, 0, 0), (1, 0, 1, 1), (N, 2, 0, 0), (N, 1, 0, 0)])
# 6
mid = [r.first_of(2022, k) + 15 for k in range(6, 13)]; h = lambda v, **k: r.by_mean(mid[:len(v)], v, 45, 45, **k)
same('2/1', h([5, N, 8, N, N, N, 4]), [(5, 0, 0), (7, 1, 2), (8, 0, 0), (8, 1, 1), (N, 4, 0), (4, 1, 1), (4, 0, 0)]); same('2/1b', h([N, 3]), [(3, 1, 1), (3, 0, 0)])
same('2/2', [r.by_mean([0, 45], [9, N], 45, 45)[1], r.by_mean([0, 46], [9, N], 45, 45)[1], r.by_mean([0, 45], [N, 9], 45, 45)[0], r.by_mean([0, 44], [N, 9], 45, 45)[0]], [(9, 1, 1), (N, 4, 0), (N, 4, 0), (9, 1, 1)])
l = r.by_line
same('2/3', l([0, 16, 32, 48, 64], [N, 100, N, N, 220], 120), [(100, 3, 16), (100, 0, 0), (140, 1, 48), (180, 1, 48), (220, 0, 0)]); same('2/3b', l([0, 16, 32], [N, 100, N], 120, 'none'), [(N, 5, 0), (100, 0, 0), (N, 5, 0)]); same('2/3c', l([0, 16, 32], [N, 100, N], 120)[2], (100, 2, 16))
same('2/4', l([0, 120, 240, 360, 481], [10, N, 20, N, 90], 120), [(10, 0, 0), (15, 1, 240), (20, 0, 0), (20, 2, 120), (90, 0, 0)]); same('2/4b', l([0, 121], [10, N], 120)[1], (N, 4, 0))
same('2/5', [l([0, 1, 4], [0, N, x], 120)[1][0] for x in (1, 2, -2, -6)], [0, 1, 0, -1])
same('2/6', r.quality([5, 6, 7, 8, N], [10, 8, 5, 2, 10], 3), [5, 6, 7, N, N]); same('2/6b', r.quality([5, 6, 7, 8], [10, 8, 5, 3], 6), [5, 6, N, N]); same('2/6c', r.quality([5], [3], 3), [5])
same('2/7', l([5], [N], 120), [(N, 4, 0)]); same('2/7b', l([5, 21], [-1, N], 120), [(-1, 0, 0), (-1, 2, 16)]); same('2/8', r.by_mean([0, 30, 60], [1, N, 2], 45, 45, a=100), [(100, 0, 0), (150, 1, 2), (200, 0, 0)])
# 7
d = r.difference
same('24', [d(3, 1), d(1, 3), d(5, 0), d(0, 0), d(0, 0, 'zero'), d(5, -1), d(N, 1), d(2, 1), d(1, 2)], [500000, -500000, 1000000, N, 0, N, N, 333333, -333333])
same('25', [r.speed(6 * 10**6, 8 * 10**6), r.speed(6 * 10**6, 8 * 10**6 + 1), r.speed(-3, 4), r.speed(1, 1), r.speed(0, 0), r.speed(N, 1)], [10**7, 10**7 + 1, 5, 2, 0, N]); same('25b', [f([v], 'count', 2 * 10**7, none_kept='zero')[0] for v in (10**7, 10**7 + 1)], [0, 1])
same('26', [r.valid(v, 0, 32700) for v in (-1, 0, 32700, 32701)], [N, 0, 32700, N])
# edges
same('27', [f([], 'sum', no_image='zero')[:2], f([0], 'sum')[:2]], [(0, 1), (0, 0)])
u = [(0, 1, 8), (8, 1, 8)]; o = ('one', 0, 16); same('28', [r.no_month(o, u, 1), q(u, (0, 16), 'start', 'total'), r.no_month(o, u[::-1], 1)], [None, (2, 0, 2, 16), 'Image'])
W = r.no_windows; same('29', [day(2199, 12, 1), r.months(2199, 11, 1)[0][1], r.LAST == day(2199, 12, 31)], [83975, 83975, True])
same('29b', [W(x, 0) for x in (('months', 2199, 11, 1), ('months', 2199, 12, 1), ('year', 2198), ('year', 2199), ('months', 2199, 1, 1001), ('months', 2022, 1, 0))], [None, 'Window', None, 'Window', 'Window', 'Size'])
same('30', [W(('steps', 0, 1000, 1, 366, 'fit'), 0), W(('steps', 84005, 84005, 1, 1, 'fit'), 0), r.steps(84005, 84005, 1, 1, 'fit'), W(('steps', 84005, 84005, 1, 1, 'whole'), 0)], ['Size', None, [], 'Window'])
same('31', [r.above([5], 'count', x, none_kept='zero') for x in ((N, 2), (10, 0), (9, 0))] + [f([5], 'count')], [(N, 2, N, N, N), (0, 3, 1, 1, 0), (1, 0, 1, 1, 1), (1, 0, 1, 1, 1)])
same('32', [r.no_figure([1], 'sum', p=101), r.no_figure([1], 'percentile', p=101), r.no_month(o, u, 367)], [None, 'Percent', 'Least'])
same('33', [r.no_images([5 * DAY], (0, 1), 0, [256]), r.no_images([10**13 + 1], (0, 1), 0), r.no_images([10**13], (0, 1), 0)], ['Class', 'Time', None]); same('34', W(('one', -1, 5), 841), 'Window')
v = [(84004, 8, 8)]; same('35', [r.no_month(('one', 84000, 84005), v, 1), q(v, (84000, 84005), 'days', 'total')], [None, (1, 0, 1, 1)]); same('36', f([d(5, -1)], 'mean'), (N, 2, 1, 0, 0))
same('2/9', [r.no_gaps([5], [N], [11], 3, [120]), r.no_gaps([5], [N], [0], 3, [120]), l([5], r.quality([N], [0], 3), 120), l([5], r.quality([5], [2], 3), 120)], ['Mark', None, [(N, 4, 0)], [(N, 4, 0)]])
same('2/10', r.no_gaps([16, 16], [1, 1], [11, 11], 3, [120]), 'Date'); same('2/11', r.no_gaps([5], [1], None, N, [401]), 'Reach'); same('2/12', l([5], [5], 120, a=1, b=2), [(3, 0, 0)])
print(n, 'examples looked at')
