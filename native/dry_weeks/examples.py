"""The examples of the rule and others for ties, the limits and every reason: examples.py PROGRAM. They are run and not proved.
Each is a line and the line that is expected, worked out by hand. model.py has to agree with each."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import model
E = []; put = lambda name, q, want: E.append((name, ' '.join(map(str, q)) if not isinstance(q, str) else q, want))

# {1 Section 7}
def weeks(onset, crop, empty, labels): return [1, onset, crop, empty, len(labels), *labels]
put('7, 1', weeks(39, 1, 0, [3] * 20 + [0, 1, 2, 3, 3]), '0 5 1 1 1 2 5 4 3 2 1800 2250 2667 3000')
put('7, 2', weeks(43, 1, 0, [0] * 25), '0 1 1 0 0 0 1 0 0 0 0 -1 -1 -1'); put('7, 2 zero', weeks(43, 1, 1, [0] * 25), '0 1 1 0 0 0 1 0 0 0 0 0 0 0')
put('7, 3', weeks(28, 1, 0, [0] * 12 + [1] + [0] * 12), '0 16 15 1 0 0 16 1 0 0 63 1000 -1 -1')
put('7, 4', weeks(30, 0, 0, [1] * 25), '0 14'); put('7, 4 no onset', weeks(-1, 1, 0, [1] * 25), '0')
put('no onset and no cropland', weeks(-1, 0, 0, [1] * 25), '0'); put('onset 19', weeks(19, 1, 0, [3] + [0] * 24), '0 25 24 0 0 1 25 1 1 1 120 3000 3000 3000')
put('week 19 before the onset', weeks(20, 1, 0, [3] + [0] * 24), '0 24 24 0 0 0 24 0 0 0 0 -1 -1 -1'); put('week 43', weeks(19, 1, 0, [0] * 24 + [2]), '0 25 24 0 1 0 25 1 1 0 80 2000 2000 -1')
# A sum of 3 in 16 weeks is 187.5 and goes up, one of 1 in 24 is 41.67, in 21 it is 47.6 and in 22 it is 45.45.
put('187.5', weeks(28, 1, 0, [0] * 24 + [3]), '0 16 15 0 0 1 16 1 1 1 188 3000 3000 3000'); put('41.67', weeks(20, 1, 0, [0] * 24 + [1]), '0 24 23 1 0 0 24 1 0 0 42 1000 -1 -1'); put('45.45', weeks(22, 1, 0, [0] * 24 + [1]), '0 22 21 1 0 0 22 1 0 0 45 1000 -1 -1')
put('24 labels', weeks(30, 1, 0, [0] * 24), '10'); put('26 labels', weeks(30, 1, 0, [0] * 26), '10'); put('no label', weeks(30, 1, 0, []), '10'); put('a label of 4', weeks(43, 1, 0, [4] + [0] * 24), '10'); put('a label of -1', weeks(43, 1, 0, [0] * 24 + [-1]), '10')
for v, want in ((18, '11'), (19, None), (43, None), (44, '11'), (-2, '11'), (0, '11')): put(f'onset {v}', weeks(v, 0, 0, [0] * 25), want or f'0 {44 - v}')
put('cropland 2', weeks(-1, 2, 0, [0] * 25), '12'); put('cropland -1', weeks(30, -1, 0, [0] * 25), '12'); put('labels before the onset', weeks(18, 2, 0, [9] * 25), '10'); put('onset before cropland', weeks(18, 2, 0, [0] * 25), '11')
put('empty 2', weeks(30, 1, 2, [0] * 25), '2'); put('a number too many', weeks(30, 1, 0, [0] * 25) + [0], '2'); put('a number too few', weeks(30, 1, 0, [0] * 25)[:-1], '2')

# {1 Section 8}
def index(i, limits, empty, *values): return [2, i, limits, empty, len(values), *values]
def each(i, limits, values, classes):
    for v, c in zip(values, classes): put(f'index {i}, limits {limits}, {v}', index(i, limits, 0, v), f'0 {c} 1' if c else '0 0 0')
each(1, 0, (3999, 4000, 4001, 6000, 6001, 0, 10_000, -1, 10_001, 5999), (3, 3, 2, 2, 1, 3, 1, 0, 0, 2)); each(1, 1, (3999, 4000, 4001, 6000, 6001, 0, 10_000, -1, 10_001, 5999), (3, 2, 2, 1, 1, 3, 1, 0, 0, 2))
each(2, 0, (0, 2500, 2501, 5000, 5001, 10_000, 10_001, -1), (3, 3, 2, 2, 1, 1, 0, 0)); each(2, 1, (0, 5000, 5001, 7500, 7501, 10_001, 100_000, 100_001, -1), (3, 3, 2, 2, 1, 1, 1, 0, 0))
for limits in (0, 1): each(3, limits, (-2000, -1999, -1500, -1000, 0, 1, 1000, 1500, 2000, 2001, -1499, -999, 1001, 1501, -100_000, 100_000, -100_001, 100_001, -1), (8, 7, 7, 6, 5, 4, 4, 3, 2, 1, 6, 5, 3, 2, 8, 1, 0, 0, 5))
put('8, 3', index(1, 0, 0, 1000, 7000, -1, 7000, 1000), '0 3 2'); put('8, 3 only missing', index(1, 0, 0, -1, -1), '0 0 0'); put('8, 3 worst', index(1, 0, 1, -1, -1), '0 3 0'); put('worst of SPI', index(3, 1, 1, -1_000_000), '0 8 0'); put('worst of MAI', index(2, 1, 1, -5), '0 3 0')
put('a tie of 1 and 2', index(1, 0, 0, 7000, 5000), '0 2 1'); put('a tie of three', index(1, 0, 0, 7000, 1000, 5000), '0 3 1'); put('the first has more', index(1, 0, 0, 7000, 1000, 7000), '0 1 2'); put('the middle has more', index(1, 0, 0, 7000, 5000, 1000, 5000), '0 2 2')
put('SPI, a tie of 1 and 8', index(3, 0, 0, 3000, -3000), '0 8 1'); put('SPI, a tie of 4 and 5', index(3, 0, 0, 0, 1, 0, 1, 3000), '0 5 2')
put('no window', index(1, 0, 0), '20'); put('60 windows', index(1, 0, 0, *[0] * 60), '0 3 60'); put('61 windows', index(1, 0, 0, *[0] * 61), '20'); put('index 0', index(0, 0, 0, 5), '2'); put('index 4', index(4, 0, 0, 5), '2'); put('limits 2', index(1, 2, 0, 5), '2')
put('marks', [3, 5, 1, 0, 1, 1, 0], '0 3'); put('no mark', [3, 1, 0], '0 0'); put('60 marks', [3, 60] + [1] * 60, '0 60'); put('no window, marks', [3, 0], '30'); put('61 marks', [3, 61] + [2] * 61, '30'); put('a mark of 2', [3, 2, 1, 2], '31'); put('a mark of -1', [3, 1, -1], '31')
for p, q, c in ((333, 10, 3), (100, 3, 2), (3331, 100, 2), (3330, 100, 3), (50, 1, 2), (501, 10, 1), (0, 1, 3), (-1, 7, 3), (10 ** 40, 3 * 10 ** 38, 2), (999, 30, 3), (120, 1, 1)): put(f'{p} / {q} percent', [4, 1, p, q], f'0 {c}')
put('no percent', [4, 0], '0 1'); put('a percent over 0', [4, 1, 5, 0], '40'); put('a percent over -3', [4, 1, 5, -3], '40'); put('0 and a percent', [4, 0, 5, 1], '2'); put('1 and no percent', [4, 1], '2'); put('mark 2 and a percent', [4, 2, 5, 1], '2')

# {1 Section 9}
CALM = (0, 0, -1_000_000, -1, -1)
def season(windows, onset=19, crop=1, sown=80, usual=100, least=6, top=3):
    """[windows]: the week of a window, counted from 19, and its numbers. All others are calm."""
    w = [windows.get(i, CALM) for i in range(22)]; return [5, onset, crop, sown, usual, least, top, 22, *(v for x in w for v in x)]
def year(n, labels, *lists):
    """[labels]: from which place to which, and the label. A list: its windows, its different causes, and those given with their windows."""
    l = [0] * 25
    for a, b, v in labels: l[a:b + 1] = [v] * (b + 1 - a)
    return ' '.join(map(str, [0, n, 1, *l, *(v for w, d, *c in lists for v in (w, d, len(c), *(u for x in c for u in x)))]))
three = (1, 1, -2000, 3000, 4000); mid = (0, 1, 0, 5000, 6000)
put('9, 1', season({5: three, 6: three, 7: three, 8: mid}, onset=21), year(7, [(5, 10, 3), (11, 11, 2)], (4, 2, (3, 1, 1, 1, 2, 2, 1, 3), (2, 0, 1, 0, 1, 1, 1, 1)), (0, 0)))
two = {5: (1, 0, 0, 3000, 4000), 6: (1, 0, 0, 3000, 4000)}
put('9, 2', season(two, sown=100), '0 5 0'); put('9, 2 least 5', season(two, sown=100, least=5), year(5, [(5, 9, 2)], (2, 1, (2, 1, 0, 0, 2, 2, 0, 2)), (0, 0)))
once = {0: (1, 0, 0, 5000, 6000), 1: (0, 1, 0, 5000, 6000), 2: (0, 0, -1501, 5000, 6000), 3: (1, 1, 0, 5000, 6000), 4: (1, 0, 0, 1000, 1000)}
S, A, B, C, D = (3, 1, 0, 0, 2, 2, 1, 1), (2, 0, 0, 1, 1, 1, 1, 1), (2, 1, 1, 0, 1, 1, 1, 1), (2, 1, 0, 0, 1, 1, 1, 1), (2, 0, 1, 0, 1, 1, 1, 1)
put('9, 3', season(once), year(8, [(0, 7, 2), (4, 7, 3)], (5, 5, S, A, B), (0, 0)))
for top, l in ((1, (S,)), (4, (S, A, B, C)), (5, (S, A, B, C, D)), (22, (S, A, B, C, D))): put(f'9, 3 top {top}', season(once, top=top), year(8, [(0, 7, 2), (4, 7, 3)], (5, 5, *l), (0, 0)))
put('9, 4', season({i: (0, 0, -1500 if i % 2 else -1_000_000, 1000, 1000) for i in range(22)}, sown=0), '0 0 0'); put('SPI just below', season({i: (0, 0, -1501, 1000, 1000) for i in range(22)}, sown=0), year(25, [(0, 24, 3)], (22, 1, (3, 0, 0, 1, 2, 2, 2, 22)), (0, 0)))
# All seven kinds of triggers once, in the order of the rule, and then all levels. One window alone has four weeks.
kinds = [(0, 0, 1), (1, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 0), (0, 1, 1), (0, 1, 0)]
put('the order of the triggers', season({6 - i: (d, s, -2000 if p else 0, 5000, 6000) for i, (d, s, p) in enumerate(kinds)}, top=22), year(10, [(0, 9, 2)], (7, 7, *((2, *k, 1, 1, 1, 1) for k in kinds)), (0, 0)))
order = [(5000, 6000), (5000, 9000), (5000, 1000), (7000, 6000), (7000, 1000), (1000, 6000), (1000, 9000)]; at = lambda v, a, b: 2 if v < a else 1 if v < b else 0
put('the order of the levels', season({6 - i: (1, 0, 0, v, m) for i, (v, m) in enumerate(order)}, top=22), year(10, [(0, 9, 2)], (7, 7, *((2, 1, 0, 0, at(v, 4000, 6000), at(m, 5001, 7501), 1, 1) for v, m in order)), (0, 0)))
put('mild ones by their levels', season({3 - i: (0, 1, 0, v, m) for i, (v, m) in enumerate([(5000, -1), (-1, 6000), (9000, 9000), (-1, 1000)])}, sown=90, least=0, top=22), year(0, [(0, 6, 1)], (0, 0), (4, 4, (1, 0, 1, 0, 1, 0, 0, 1), (1, 0, 1, 0, 0, 1, 0, 1), (1, 0, 1, 0, 0, 0, 0, 1), (1, 0, 1, 0, 0, 2, 0, 1))))
put('more windows before the higher class', season({0: S[1:3] + (0, 1000, 1000), 4: (0, 1, 0, 5000, 6000), 9: (0, 1, 0, 5000, 6000)}), year(12, [(0, 3, 3), (4, 7, 2), (9, 12, 2)], (3, 2, D[:7] + (2,), S), (0, 0)))
put('top is full with a tie behind', season({0: (0, 1, 0, 5000, 6000), 1: (1, 0, 0, 5000, 6000), 2: (1, 1, 0, 5000, 6000)}, top=2), year(6, [(0, 5, 2)], (3, 3, B, C), (0, 0)))
# the exact limits: one window with a dry spell in week 19, and the class is 3 when both of the others are 2
def one(v, m, sown=0, usual=100, onset=19): return season({0: (1, 0, 0, v, m)}, onset=onset, sown=sown, usual=usual, least=0)
def alone(c, v, m, a): t = (1, 1, (c, 1, 0, 0, v, m, a, 1)); return year(4 if c > 1 else 0, [(0, 3, c)], *((t, (0, 0)) if c > 1 else ((0, 0), t)))
for v, l in ((0, 2), (3999, 2), (4000, 1), (5999, 1), (6000, 0), (10_000, 0), (-1, 0)): put(f'VCI {v}', one(v, 1000), alone(3 if l else 2, l, 2, 2))
for m, l in ((0, 2), (5000, 2), (5001, 1), (7500, 1), (7501, 0), (100_000, 0), (-1, 0)): put(f'MAI {m}', one(1000, m), alone(3 if l else 2, 2, l, 2))
for sown, usual, l in ((75, 100, 2), (76, 100, 1), (84, 100, 1), (85, 100, 0), (-1, 100, 0), (50, 0, 0), (50, -1, 0), (0, 1, 2), (75 * 10 ** 15, 10 ** 17, 2), (75 * 10 ** 15 + 1, 10 ** 17, 1), (85 * 10 ** 15 - 1, 10 ** 17, 1), (85 * 10 ** 15, 10 ** 17, 0), (10 ** 17, 10 ** 17, 0)):
    put(f'sown {sown} of {usual}', one(1000, 1000, sown, usual), alone(3 if l else 2, 2, 2, l))
for v, m, a, c in ((5000, 6000, 80, 2), (1000, 6000, 80, 2), (1000, 1000, 80, 3), (1000, 6000, 0, 3), (5000, 1000, 0, 3), (1000, 1000, 90, 2), (5000, 9000, 90, 1), (9000, 9000, 0, 1), (9000, 6000, 80, 2)): put(f'class of {v}, {m}, {a}', one(v, m, a), alone(c, at(v, 4000, 6000), at(m, 5001, 7501), at(a, 76, 85)))
put('a window in the week of the onset', season({3: (1, 0, 0, 1000, 1000)}, onset=22, least=4), year(4, [(3, 6, 3)], (1, 1, S), (0, 0))); put('a window before the onset', season({3: (1, 0, 0, 1000, 1000)}, onset=23, least=1), '0 0 0'); put('a window before the onset, least 0', season({3: (1, 0, 0, 1000, 1000)}, onset=23, least=0), year(0, [], (0, 0), (0, 0)))
put('the last window', season({21: (1, 0, 0, 1000, 1000)}, onset=40, least=4), year(4, [(21, 24, 3)], (1, 1, S), (0, 0))); put('onset after all windows', season({21: (1, 0, 0, 1000, 1000)}, onset=41, least=0), year(0, [], (0, 0), (0, 0))); put('onset 43', season(once, onset=43), '0 0 0')
put('exactly least', season(once, least=8), year(8, [(0, 7, 2), (4, 7, 3)], (5, 5, S, A, B), (0, 0))); put('one below least', season(once, least=9), '0 8 0')
put('no onset', season(once, onset=-1), '0'); put('no cropland', season(once, crop=0), '0')
put('21 windows', season(once)[:7] + [21] + season(once)[8:-5], '50'); put('23 windows', season(once)[:7] + [23] + season(once)[8:] + list(CALM), '50'); put('0 windows', [5, 19, 1, 1, 1, 6, 3, 0], '50'); put('-1 windows', [5, 19, 1, 1, 1, 6, 3, -1], '2'); put('a window of four', season(once)[:-1], '2')
for name, more, want in (('onset 18', dict(onset=18, crop=2), 51), ('onset 44', dict(onset=44), 51), ('crop 2', dict(crop=2, sown=-2), 52), ('sown -2', dict(sown=-2, least=-1), 53), ('sown above', dict(sown=10 ** 17 + 1), 53), ('usual above', dict(usual=10 ** 17 + 1), 53), ('usual -2', dict(usual=-2), 53), ('least -1', dict(least=-1, top=0), 54), ('least 26', dict(least=26), 54), ('top 0', dict(top=0), 55), ('top 23', dict(top=23), 55)): put(name, season(once, **more), str(want))
put('least 25', season(once, least=25), '0 8 0')
for name, w, want in (('dry 2', (2, 0, 0, 0, 0), 52), ('scanty -1', (0, -1, 0, 0, 0), 52), ('SPI -100001', (0, 0, -100_001, 0, 0), 53), ('SPI 100001', (0, 0, 100_001, 0, 0), 53), ('SPI -999999', (0, 0, -999_999, 0, 0), 53), ('VCI -2', (0, 0, 0, -2, 0), 53), ('VCI 10001', (0, 0, 0, 10_001, 0), 53), ('MAI -2', (0, 0, 0, 0, -2), 53), ('MAI 100001', (0, 0, 0, 0, 100_001), 53)):
    for at_week in (0, 21): put(f'{name} at {at_week}, no onset', season({at_week: w}, onset=-1, crop=0), str(want))
# {2 As text}
put('text of the rule', [6, 3, 1, 0, 1, 2, 1, 2], '0 severe: dry spell + SPI; VCI severe, MAI moderate, area sown severe')
for k, words in zip(kinds, ('SPI', 'dry spell + SPI', 'dry spell + scanty rain + SPI', 'dry spell + scanty rain', 'dry spell', 'scanty rain + SPI', 'scanty rain')): put('text of ' + words, [6, 1, *k, 0, 1, 0], f'0 mild: {words}; VCI normal, MAI moderate, area sown normal')
put('text, moderate', [6, 2, 0, 1, 0, 1, 2, 1], '0 moderate: scanty rain; VCI moderate, MAI severe, area sown moderate')
for q, want in (((0, 0, 0, 0, 9, 0, 0), 60), ((4, 1, 0, 0, 0, 0, 0), 60), ((1, 2, 0, 0, 9, 0, 0), 61), ((1, 0, -1, 1, 0, 0, 0), 61), ((1, 1, 0, 2, 0, 0, 0), 61), ((1, 0, 0, 0, 3, 0, 0), 61), ((1, 1, 0, 0, 3, 0, 0), 62), ((1, 1, 0, 0, 0, -1, 0), 62), ((1, 1, 0, 0, 0, 0, 3), 62)): put(f'text of {q}', [6, *q], str(want))
# {1 Lines}
for name, l, want in (('an empty line', '', '2'), ('blanks', ' \t \r', '2'), ('a word', '4 0 x', '1'), ('a word in front', 'x 4 0', '1'), ('a point', '4 0.', '1'), ('a plus', '4 +0', '1'), ('two minus signs', '4 --0', '1'), ('a minus alone', '4 -', '1'), ('a minus behind', '4 0-', '1'), ('minus 0', '4 -0', '0 1'), ('zeros in front', '004 00', '0 1'), ('tabs', '\t4\t0\r', '0 1'), ('kind 0', '0', '2'), ('kind 7', '7 1', '2'), ('kind -1', '-1', '2'), ('kind alone', '1', '2'), ('a large kind', str(2 ** 64 + 4) + ' 0', '2'), ('a large onset', ' '.join(map(str, weeks(2 ** 64 + 30, 1, 0, [0] * 25))), '11')): put(name, l, want)

# {1 What both statements say alike}  The definition and plain.ml share these limits, words and orders, or say them in nearly the same way. No
# proof would see it when both misread the rule alike, so each has its examples from the words of the rule, on both sides of each limit.

# {2 The order of the reasons}  For each question the faults in the order of its list, each as places of the line and what stands there. Two
# of them for different reasons give the one that comes first in the list, and each alone its own.
def with_(line, *faults):
    l = list(line)
    for f in faults: l = f(l)
    return l
def at_place(**v): return lambda l: [v.get(f'p{i}', x) for i, x in enumerate(l)]
FAULTS = {
 'weeks': (weeks(30, 1, 0, [1] * 25), [(10, '24 labels', lambda l: l[:4] + [24] + l[5:29]), (10, '26 labels', lambda l: l[:4] + [26] + l[5:] + [0]), (10, 'no label', lambda l: l[:4] + [0]), (10, 'label 4', at_place(p5=4)), (10, 'label -1', at_place(p6=-1)),
   (11, 'onset 18', at_place(p1=18)), (11, 'onset 44', at_place(p1=44)), (11, 'onset -2', at_place(p1=-2)), (12, 'crop 2', at_place(p2=2)), (12, 'crop -1', at_place(p2=-1))]),
 'marks': ([3, 2, 1, 0], [(30, 'no window', lambda l: [3, 0]), (30, '61 windows', lambda l: [3, 61] + (l[2:] + [0] * 61)[:61]), (31, 'mark 2', at_place(p2=2)), (31, 'mark -1', at_place(p2=-1))]),
 'causes': (season({3: (1, 0, 0, 1000, 1000)}), [(50, '21 windows', lambda l: l[:7] + [21] + l[8:113]), (50, '23 windows', lambda l: l[:7] + [23] + l[8:118] + [0] * 5), (50, 'no window', lambda l: l[:7] + [0]),
   (51, 'onset 18', at_place(p1=18)), (51, 'onset 44', at_place(p1=44)), (51, 'onset -2', at_place(p1=-2)), (52, 'crop 2', at_place(p2=2)), (52, 'dry 2', at_place(p8=2)), (52, 'scanty -1', at_place(p9=-1)), (52, 'the last dry -1', at_place(p113=-1)),
   (53, 'SPI 100,001', at_place(p10=100_001)), (53, 'VCI 10,001', at_place(p11=10_001)), (53, 'MAI 100,001', at_place(p12=100_001)), (53, 'the last MAI -2', at_place(p117=-2)), (53, 'sown -2', at_place(p3=-2)), (53, 'usual above', at_place(p4=10 ** 17 + 1)),
   (54, 'least -1', at_place(p5=-1)), (54, 'least 26', at_place(p5=26)), (55, 'top 0', at_place(p6=0)), (55, 'top 23', at_place(p6=23))]),
 'text': ([6, 2, 1, 0, 1, 0, 1, 2], [(60, 'class 0', at_place(p1=0)), (60, 'class 4', at_place(p1=4)), (61, 'dry 2', at_place(p2=2)), (61, 'scanty -1', at_place(p3=-1)), (61, 'SPI 2', at_place(p4=2)), (61, 'no trigger', at_place(p2=0, p4=0)), (62, 'VCI 3', at_place(p5=3)), (62, 'MAI -1', at_place(p6=-1)), (62, 'area 3', at_place(p7=3))]),
}
for kind, (line, faults) in FAULTS.items():
    for i, (why, name, f) in enumerate(faults):
        put(f'{kind}: {name}', with_(line, f), str(why))
        for more, other, g in faults[i + 1:]:
            if more != why: put(f'{kind}: {name} and {other}', with_(line, g, f), str(why))
    put(f'{kind}: a fault of each reason', with_(line, *{why: f for why, _, f in faults[::-1]}.values()), str(faults[0][0]))

# {2 The last numbers that are allowed}  Without an onset nothing is given, but all is looked at. [0] is an answer, 53 to 55 are none.
for i, low, high, why in ((2, 0, 1, 52), (3, -1, 10 ** 17, 53), (4, -1, 10 ** 17, 53), (5, 0, 25, 54), (6, 1, 22, 55), *((8 + 5 * w + j, a, b, y) for w in (0, 21) for j, a, b, y in ((0, 0, 1, 52), (1, 0, 1, 52), (2, -100_000, 100_000, 53), (3, -1, 10_000, 53), (4, -1, 100_000, 53)))):
    for v, good in ((low - 1, False), (low, True), (high, True), (high + 1, False)): put(f'number {i} is {v}', at_place(**{f'p{i}': v})(season({}, onset=-1)), '0' if good else str(why))
for v, good in ((-1_000_001, False), (-1_000_000, True), (-999_999, False)): put(f'SPI {v}', season({4: (0, 0, v, 0, 0)}, onset=-1), '0' if good else '53')
for onset, want in ((-2, '51'), (-1, '0'), (0, '51'), (18, '51'), (19, '0 0 0'), (43, '0 0 0'), (44, '51')): put(f'causes, onset {onset}', season({}, onset=onset), want)
for v, good in ((-1, False), (0, True), (3, True), (4, False)): put(f'the last label is {v}', weeks(-1, 0, 0, [0] * 24 + [v]), '0' if good else '10')
for n in (0, 1, 60, 61): put(f'{n} windows', index(2, 1, 0, *[5001] * n), f'0 2 {n}' if n in (1, 60) else '20'); put(f'{n} marks', [3, n] + [1] * n, f'0 {n}' if n in (1, 60) else '30')

# {2 Values without effect are refused all the same}  Before a known onset, without an onset, and without cropland.
for onset, crop in ((30, 1), (43, 1), (-1, 1), (30, 0), (-1, 0)):
    for place, (w, why) in ((p, x) for p in (0, 10) for x in (((2, 0, 0, 0, 0), 52), ((0, -1, 0, 0, 0), 52), ((0, 0, 100_001, 0, 0), 53), ((0, 0, -100_001, 0, 0), 53), ((0, 0, 0, 10_001, 0), 53), ((0, 0, 0, -2, 0), 53), ((0, 0, 0, 0, 100_001), 53), ((0, 0, 0, 0, -2), 53))): put(f'{w} in window {place}, onset {onset}, crop {crop}', season({place: w}, onset=onset, crop=crop), str(why))
    for more, why in ((dict(sown=-2), 53), (dict(usual=-2), 53), (dict(least=26), 54), (dict(top=0), 55)): put(f'{more}, onset {onset}, crop {crop}', season({}, onset=onset, crop=crop, **more), str(why))
    for v in (-1, 4): put(f'label {v} in week 19, onset {onset}, crop {crop}', weeks(onset, crop, 0, [v] + [0] * 24), '10')

# {2 The percent of the area sown is a fraction or missing}  -1 means missing for an area and an index, and not here.
for p, q, want in ((-1, 1, '0 3'), (-1, -1, '40'), (-2, 1, '0 3'), (0, 1, '0 3'), (-1, 0, '40'), (100, 1, '0 1'), (333, 10, '0 3'), (333 * 10 ** 20 + 1, 10 ** 21, '0 2'), (333 * 10 ** 20 - 1, 10 ** 21, '0 3'), (50 * 10 ** 20, 10 ** 20, '0 2'), (50 * 10 ** 20 + 1, 10 ** 20, '0 1'), (50 * 10 ** 20 - 1, 10 ** 20, '0 2')): put(f'{p} over {q} percent', [4, 1, p, q], want)

# {2 Class and levels}  Severe: two levels are severe and none is normal. Moderate: two are not normal. In the order VCI, MAI, area sown.
VCI, MAI, SOWN = (9000, 5000, 1000), (9000, 6000, 1000), (100, 80, 0); SEVERE = ((2, 2, 1), (2, 1, 2), (1, 2, 2), (2, 2, 2)); MILD = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (0, 2, 0), (0, 0, 2))
for v in range(3):
    for m in range(3):
        for a in range(3): put(f'levels {v}, {m}, {a}', one(VCI[v], MAI[m], SOWN[a]), alone(3 if (v, m, a) in SEVERE else 1 if (v, m, a) in MILD else 2, v, m, a))

# {2 A window and its four weeks}  Weeks as places from 19 on. The window counts from the week of the onset on, and has this week and three more.
for start in (0, 1, 9, 20, 21):
    for later in (-1, 0, 1):
        if 19 <= 19 + start + later <= 43:
            n = 4 if later <= 0 else 0; put(f'a window in week {19 + start}, onset {19 + start + later}', season({start: (1, 0, 0, 1000, 1000)}, onset=19 + start + later, least=0), year(n, [(start, start + 3, 3)] if n else [], (1, 1, S) if n else (0, 0), (0, 0)))
for w, kind in (((1, 0, 0), (1, 0, 0)), ((0, 1, 0), (0, 1, 0)), ((0, 0, -1501), (0, 0, 1)), ((0, 0, -100_000), (0, 0, 1)), ((0, 0, -1500), None), ((0, 0, -1_000_000), None), ((0, 0, 100_000), None)):
    put(f'triggers {w}', season({0: (*w, 1000, 1000)}, least=0), year(4, [(0, 3, 3)], (1, 1, (3, *kind, 2, 2, 1, 1)), (0, 0)) if kind else year(0, [], (0, 0), (0, 0)))

# {2 What comes first in the order}  Two windows that differ in one thing for the first and in all later ones for the second.
def first(name, a, b, n):
    """[a] and [b]: numbers of a window and its cause. Either may come first in the season."""
    for i, j in ((0, 9), (9, 0)): put(f'first {name}, window {i}', season({i: a[0], j: b[0]}, top=1, least=0), year(n, [(i, i + 3, a[1][0]), (j, j + 3, b[1][0])], (2, 2, a[1]), (0, 0)))
first('the class', ((0, 1, 0, 1000, 1000), (3, 0, 1, 0, 2, 2, 1, 1)), ((0, 0, -2000, 5000, 6000), (2, 0, 0, 1, 1, 1, 1, 1)), 8)
first('the triggers', ((0, 0, -2000, 9000, 1000), (2, 0, 0, 1, 0, 2, 1, 1)), ((1, 0, -2000, 5000, 6000), (2, 1, 0, 1, 1, 1, 1, 1)), 8)
first('the level of VCI', ((1, 0, 0, 5000, 9000), (2, 1, 0, 0, 1, 0, 1, 1)), ((1, 0, 0, 9000, 6000), (2, 1, 0, 0, 0, 1, 1, 1)), 8)

# {2 Words}  The class and the levels, each word in each place.
for c, word in ((1, 'mild'), (2, 'moderate'), (3, 'severe')): put('text: ' + word, [6, c, 0, 0, 1, 0, 0, 0], f'0 {word}: SPI; VCI normal, MAI normal, area sown normal')
for i, name in ((5, 'VCI'), (6, 'MAI'), (7, 'area sown')):
    for v, word in ((0, 'normal'), (1, 'moderate'), (2, 'severe')): put(f'text: {name} {word}', at_place(**{f'p{i}': v})([6, 1, 0, 1, 0, 0, 0, 0]), '0 mild: scanty rain; ' + ', '.join(f'{n} {word if n == name else "normal"}' for n in ('VCI', 'MAI', 'area sown')))

# {2 Lines and places}  A blank, a tab and a return stand between numbers, a line feed ends a line, and nothing else does either.
for c, want in ((' ', '0 1'), ('\t', '0 1'), ('\r', '0 1'), ('\x0b', '1'), ('\x0c', '1'), ('\x00', '1'), (',', '1'), ('_', '1')): put(f'{c!r} between', f'4{c}0', want)
for name, q, want in (('a number behind the windows', season({}) + [7], '2'), ('five numbers behind the windows', season({}) + [0] * 5, '2'), ('a number behind the marks', [3, 2, 1, 1, 1], '2'), ('a number behind the text', [6, 1, 1, 0, 0, 0, 0, 0, 0], '2'), ('a level is not there', [6, 1, 1, 0, 0, 0, 0], '2'), ('a number behind the percent', [4, 1, 5, 1, 1], '2'), ('-1 labels', [1, 30, 1, 0, -1], '2'), ('limits -1', index(1, -1, 0, 5), '2'), ('empty -1', index(1, 0, -1, 5), '2'), ('empty 2', index(1, 0, 2, 5), '2')): put(name, q, want)

if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='dry-weeks-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_bytes(''.join(l + '\n' for _, l, _ in E).encode()); subprocess.run([sys.argv[1], a, b], check=True, capture_output=True)
        got = b.read_bytes().decode().split('\n'); bad = int(len(got) != len(E) + 1)
        for (name, l, want), g in zip(E, got):
            if g != want: bad += 1; print(f'WRONG {name}: {g}\n   and not {want}')
            if model(l) != want: bad += 1; print(f'MODEL {name}: {model(l)}\n   and not {want}')
    print(f'{len(E)} examples, {bad} wrong'); sys.exit(bad > 0)
