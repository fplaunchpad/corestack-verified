"""The examples 1 to 11 of the rule and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers
of model.py. examples.py PROGRAM [COUNT SEED] runs them all. Each stands as case(name, question, values, marks) or case(name, question, reason); M is missing."""
import json, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
asked = []; group = ''; M = None; T, G = 10 ** 15, 10 ** 9
def gaps(*rows, low=0, reach='size', tie='mean', a=1, b=1): return {'question': 'gaps', 'cells': [list(r) for r in rows], 'low': low, 'reach': reach, 'tie': tie, 'a': a, 'b': b}
def raw(name, line, answer): asked.append((group, name, line, model.text(answer)))
def case(name, q, *answer): raw(name, model.text(q), {'refused': answer[0]} if isinstance(answer[0], str) else {'values': answer[0], 'marks': answer[1]})
def one(name, row, values, marks, **more): case(name, gaps(row, **more), [values], [marks])

def words():
    global group; group = 'of the rule'
    one('1', [0, M, 9], [0, 5, 9], [0, 1, 0]); one('1 a 10', [0, M, 9], [0, 45, 90], [0, 1, 0], a=10); one('1 an 8', [0, M, 8], [0, 4, 8], [0, 1, 0])
    one('2', [0, M, M, 9], [0, 3, 6, 9], [0, 1, 1, 0]); one('2 below 0', [-9, M, M, 9], [-9, -3, 3, 9], [0, 1, 1, 0], low=-20)
    one('3', [5, -1, 7], [5, 6, 7], [0, 1, 0]); one('3 low -1', [5, -1, 7], [5, -1, 7], [0, 0, 0], low=-1); one('3 a 0', [5, 0, 7], [5, 0, 7], [0, 0, 0])
    corner = [[7, M, M, M, M]] + [[M] * 5] * 4; far = [[7] * 5] * 4 + [[7, 7, 7, 7, M]]; mark = [[0, 1, 1, 1, 1]] + [[1] * 5] * 3 + [[1, 1, 1, 1, 2]]
    case('4', gaps(*corner), far, mark); case('4 reach 6', gaps(*corner, reach=6), [[7] * 5] * 5, [[0, 1, 1, 1, 1]] + [[1] * 5] * 4)
    one('5', [5] + [M] * 6 + [9], [5] * 4 + [9] * 4, [0] + [1] * 6 + [0], reach=3); one('5 seven gaps', [5] + [M] * 7 + [9], [5] * 4 + [M] + [9] * 4, [0, 1, 1, 1, 2, 1, 1, 1, 0], reach=3)
    # Of 6 to 8 the rule works out one gap each.
    for a, w in ((1, 37), (1000, 37279)): at('6', gaps([0, M], [M, M], [M, 90], a=a), 0, 1, w); at('6 mirrored', gaps([M, 0], [M, M], [90, M], a=a), 1, 1, w)
    for tie, w in (('mean', 25), ('column', 10), ('row', 40)):
        at(f'7 {tie}', gaps([M, 10], [40, M], tie=tie), 1, 1, w); at(f'7 {tie}, n = 5', gaps([M, 10, M], [40, M, M], [M, M, M], tie=tie), 2, 2, w)
    at('8', gaps([40, 10, M], [M, M, M], [M, M, 70], a=1000), 1, 1, 34853); at('8 mirrored', gaps([M, 10, 40], [M, M, M], [70, M, M], a=1000), 1, 1, 36360)
    one('9', [M, M], [M, M], [2, 2]); one('9 one cell', [4], [4], [0])
    one('10', [-3, M, 0], [-3, -1, 0], [0, 1, 0], low=-3); one('10 b 3', [3, M, 0], [1, 1, 0], [0, 1, 0], b=3)
    case('11 no row', gaps(), 'Size'); case('11 a row without a cell', gaps([]), 'Size'); case('11 reach 0', gaps([1], reach=0), 'Reach'); case('11 reach 10,001', gaps([1], reach=10_001), 'Reach'); case('11 reach 0 and a number', gaps([T + 1], reach=0), 'Reach')
    case('11 low and a cell', gaps([T + 1], low=T + 1), 'Low'); case('11 a cell', gaps([T + 1]), 'Value'); case('11 b 0', gaps([1], b=0), 'Scale')
def at(name, q, i, j, value):
    """Only the cell in column i and row j is worked out by hand. The others are those of model.py."""
    w = model.answer(q); w['values'][j][i], w['marks'][j][i] = value, 1; raw(name, model.text(q), w)

def refusals():
    """Each reason alone, each pair of them, and each at both ends of its range."""
    global group; group = 'refusals'
    parts = {'Size': [{'cells': []}, {'cells': [[]]}, {'cells': [[], [], []]}, {'cells': [[1] * 4001]}, {'cells': [[1]] * 4001}], 'Reach': [{'reach': r} for r in (0, -1, 10_001, 2 ** 64)], 'Low': [{'low': v} for v in (T + 1, -T - 1, 2 ** 70)],
             'Value': [{'cells': c} for c in ([[T + 1]], [[M, 2, -T - 1]], [[1], [M], [T + 1]], [[T + 1, 1], [1, 1]])], 'Scale': [dict([p]) for p in (('a', 0), ('a', G + 1), ('a', -1), ('b', 0), ('b', G + 1), ('b', -1))]}
    names = list(parts)
    for k, name in enumerate(names):
        for p in parts[name]: case(f'{name} {str(p)[:30]}', gaps([1]) | p, name)
        for other in names[k + 1:]:
            for p in parts[name]:
                for q in parts[other]:
                    if name != 'Size' or other != 'Value': case(f'{name} before {other}', gaps([1]) | q | p, name)
    case('Size before Value', gaps([1] * 4000 + [T + 1]), 'Size'); case('Reach 0, all M', gaps([M, M], reach=0), 'Reach'); case('Low, all M', gaps([M], low=T + 1), 'Low'); case('Scale, all M', gaps([M], b=0), 'Scale')

def ends():
    """The least and the largest of each range, the ones beside them, and an answer that depends on each."""
    global group; group = 'ends of a range'
    one('4,000 columns', [3] + [M] * 3999, [3] * 4000, [0] + [1] * 3999); one('3,999 columns', [M] * 3998 + [3], [3] * 3999, [1] * 3998 + [0])
    case('4,000 rows', gaps([3], *[[M]] * 3999), [[3]] * 4000, [[0]] + [[1]] * 3999); case('3,999 rows', gaps(*[[M]] * 3998, [3]), [[3]] * 3999, [[1]] * 3998 + [[0]])
    for r in (1, 2, 9, 10): one(f'reach {r}', [3] + [M] * 11, [3] * (r + 1) + [M] * (11 - r), [0] + [1] * r + [2] * (11 - r), reach=r)
    for r in (3998, 3999, 4000, 9999, 10_000): one(f'reach {r}', [3] + [M] * 3999, [3] * min(r + 1, 4000) + [M] * max(3999 - r, 0), [0] + [1] * min(r, 3999) + [2] * max(3999 - r, 0), reach=r)
    # A diagonal: 7 columns and 5 rows are 74 away, which is above 8 times 8 and not above 9 times 9.
    for r, w in ((8, M), (9, 6)): case(f'7 and 5 away, reach {r}', gaps([6] + [M] * 7, *[[M] * 8] * 5, reach=r), *circle(8, 6, r, 6)); assert circle(8, 6, r, 6)[0][5][7] == w
    # size is the larger of both numbers, for a wide raster and for a high one.
    case('size, wide', gaps([6, M, M, M, M], [M] * 5, [M] * 5, [M] * 5), *circle(5, 4, 5, 6)); case('size, high', gaps([6, M, M, M], *[[M] * 4] * 4), *circle(4, 5, 5, 6))
    for v in (T, T - 1, 0, 1, -1, 1 - T, -T): one(f'the value {v}', [v, M], [v, v], [0, 1], low=-T); one(f'the value {v}, a 10^9', [v, M], [v * G] * 2, [0, 1], low=-T, a=G); one(f'the value {v}, b 10^9', [v, M], [(2 * v + G) // (2 * G)] * 2, [0, 1], low=-T, b=G)
    for low in (-T, 1 - T, -1, 0, 1, T - 1, T): row = [v for v in (low - 1, low, low + 1) if abs(v) <= T]; good = [v for v in row if v >= low]; one(f'low {low}', row, [good[0], *good][-len(row):], [int(v < low) for v in row], low=low)
    for a in (1, 2, 3, G - 1, G): one(f'a {a}', [7, M], [7 * a] * 2, [0, 1], a=a)
    for b in (1, 2, 3, 13, 14, 15, G - 1, G): one(f'b {b}', [7, M, -7], [(14 + b) // (2 * b), 0, (b - 14) // (2 * b)], [0, 1, 0], b=b, low=-7)
    one('a and b 10^9', [7, M], [7, 7], [0, 1], a=G, b=G)
    # A half in a valid cell and in a gap, above and below 0, and the numbers beside it. 1 / n has the weight of a cell n away in a row.
    for v in range(-9, 10): one(f'{v} / 2', [v, M], [(v + 1) // 2] * 2, [0, 1], b=2, low=-9); one(f'0 and {v}', [0, M, v], [0, (v + 1) // 2, v], [0, 1, 0], low=-9)
    for v, w in ((3, 1), (4, 1), (5, 2), (-4, -1), (-5, -2), (-3, -1)): one(f'a third of {v}', [0, M, M, v], [0, w, round(v * 2 / 3), v], [0, 1, 1, 0], low=-9)
    for v, w in ((T - 1, T // 2), (1 - T, 1 - T // 2)): one(f'half of {v}', [0, M, v], [0, w, v], [0, 1, 0], low=-T)
    # With the same root in all quarters it goes away: four cells at the corners, 2 away, and a mean that is a half.
    for v, w in ((9, 2), (10, 3), (11, 3), (14, 4), (-10, -2), (-14, -3), (-11, -3), (-9, -2)): at(f'four corners {v}', gaps([0, M, 0], [M, M, M], [0, M, v], low=-99), 1, 1, w)
def circle(w, h, r, v):
    """One valid cell in the upper left corner, and a reach."""
    near = [[x * x + y * y <= r * r for x in range(w)] for y in range(h)]; return [[v if n else M for n in l] for l in near], [[0 if x == y == 0 else 1 if near[y][x] else 2 for x in range(w)] for y in range(h)]

def ties():
    """Which cells share a distance, and which of them count: two and three in a quarter, and the edges of the quarters."""
    global group; group = 'ties and quarters'
    def around(cells, n, **more):
        """A square of n on each side of a gap in the middle, with these cells: (column, row) from the middle, and the value."""
        rows = [[M] * (2 * n + 1) for _ in range(2 * n + 1)]
        for (x, y), v in cells.items(): rows[y + n][x + n] = v
        return gaps(*rows, **more), n, n
    # n = 65: (1, 8), (4, 7), (7, 4), (8, 1). n = 25: (0, 5), (3, 4), (4, 3), and (5, 0) in some quarters.
    for sx, sy, name in ((-1, -1, 'upper left'), (-1, 1, 'lower left'), (1, -1, 'upper right'), (1, 1, 'lower right')):
        four = {(sx * x, sy * y): v for (x, y), v in {(1, 8): 100, (4, 7): 20, (7, 4): 3, (8, 1): 41}.items()}; three = dict(list(four.items())[1:]); two = dict(list(four.items())[1:3])
        for tie, w4, w3, w2 in (('mean', 41, 21, 12), ('column', 100, 20, 20), ('row', 41, 41, 3)): at(f'{name}, 4 cells, {tie}', *around(four, 8, tie=tie), w4); at(f'{name}, 3 cells, {tie}', *around(three, 8, tie=tie), w3); at(f'{name}, 2 cells, {tie}', *around(two, 8, tie=tie), w2)
    # The own column counts as left and the own row as upper. A second cell that is further in the same quarter shows it: it is hidden.
    for name, own, hidden, seen in (('above', (0, -1), (-2, 0), (2, 0)), ('below', (0, 1), (-2, 1), (2, 1)), ('left', (-1, 0), (0, -2), (0, 2)), ('right', (1, 0), (1, -2), (1, 2))):
        at(f'own line, {name}, one hidden', *around({own: 10, hidden: 99}, 3), 10); n = seen[0] ** 2 + seen[1] ** 2; w = {4: 30, 5: 31}[n]; at(f'own line, {name}, one more', *around({own: 0, seen: 90}, 3), {4: 30, 5: 28}[n])
    # Four quarters with the distances 1, 1, 1 and 1, and with 1, 4, 9 and 16, whose roots are whole.
    at('four at 1', *around({(0, -1): 1, (0, 1): 2, (1, 0): 4}, 2), 2); at('four whole roots', *around({(-1, 0): 12, (0, 2): 24, (3, 0): 36, (0, 3): 99}, 4), 20)   # (12 + 12 + 12) / (1 + 1/2 + 1/3) = 19.6
    # A half that is met exactly although roots are there: 2 and 8 have one root, and equal values are their mean with any roots.
    for v, w in ((2, 0), (3, 1), (4, 1), (8, 1), (9, 2), (10, 2), (-3, 0), (-4, -1), (-9, -1)): at(f'n = 2 and 8, {v}', *around({(-1, -1): 0, (2, 2): v}, 2, b=2, low=-99), w)
    for v in (1, 3, -1, -3, T - 1, 1 - T): at(f'n = 2, 1, 5 and 13, all {v}', *around({(-1, -1): v, (0, 1): v, (1, -2): v, (2, 3): v}, 3, b=2, low=-T), (v + 1) // 2)
    for v, w in ((T, T // 2), (-T, -T // 2)): at(f'n = 2, 1, 5 and 13, one is one less than {v}', *around({(-1, -1): v, (0, 1): v, (1, -2): v, (2, 3): v - (v > 0) + (v < 0)}, 3, b=2, low=-T), w)
    # A tie beside another quarter. The mean of the tie is used as it is, 1/2 and not 1, and it counts once: (0 + 3) / 2 and not (0 + 0 + 3) / 3.
    at('the mean of a tie is no whole number', gaps([M, 0], [1, M], a=2), 1, 1, 1); at('a tie of 1/2 and a 0 in another quarter', gaps([M, 0, M], [1, M, 0], a=4), 1, 1, 1); at('a tie counts once', gaps([M, 0, M], [0, M, 3]), 1, 1, 2)
    # A mean of three cells is a third, and it is used as it is: 100 / 3 and not 100 times 0.3. n = 325 has six cells in a quarter, and all of them count.
    at('the mean of three is a third', gaps([M, M, M, M, 0], [M, 0, M, M, M], [1, M, M, M, M], [M] * 5, [M] * 5, [M] * 5, a=100), 4, 5, 33)
    six = dict(zip(((1, 18), (6, 17), (10, 15), (15, 10), (17, 6), (18, 1)), (0, 0, 0, 0, 90, 90)))
    for sx, sy in ((-1, -1), (-1, 1), (1, -1), (1, 1)): at(f'six cells, {sx} {sy}', *around({(sx * x, sy * y): v for (x, y), v in six.items()}, 18), 30)
    # The reach holds in each quarter, by columns and by rows together: one cell in a corner, and the gap in the other corner. 2 columns and 3 rows are n = 13, so it is in reach 4 and not in reach 3.
    for name, i, j in (('upper left', 2, 3), ('lower left', 2, 0), ('upper right', 0, 3), ('lower right', 0, 0)):
        for r in (3, 4):
            c = [[M] * 3 for _ in range(4)]; c[3 - j][2 - i] = 6; near = [[(x - 2 + i) ** 2 + (y - 3 + j) ** 2 <= r * r for x in range(3)] for y in range(4)]
            case(f'reach {r}, {name}', gaps(*c, reach=r), [[6 if k else M for k in l] for l in near], [[(0 if (x, y) == (2 - i, 3 - j) else 1) if k else 2 for x, k in enumerate(l)] for y, l in enumerate(near)])
    # size is the larger number, also when the other one is much smaller.
    case('size, 2 columns and 5 rows', gaps([6, M], *[[M, M]] * 4), *circle(2, 5, 5, 6)); case('size, 5 columns and 2 rows', gaps([6, M, M, M, M], [M] * 5), *circle(5, 2, 5, 6))
    case('size, 2 columns and 20 rows', gaps([6, M], *[[M, M]] * 19), *circle(2, 20, 20, 6)); case('size, 20 columns and 2 rows', gaps([6] + [M] * 19, [M] * 20), *circle(20, 2, 20, 6))
    # Two valid cells of one column: the nearer hides the other, above and below, in each direction.
    case('a column', gaps([1], [2], [M], [M], [M], [3], [4]), [[1], [2], [2], [3], [3], [3], [4]], [[0], [0], [1], [1], [1], [0], [0]])  # 2.25, 2.5 and 2.75
    # A filled gap never helps another one: 0, three gaps and 100 give 25, 50 and 75.
    one('gaps are not used', [0, M, M, M, 100], [0, 25, 50, 75, 100], [0, 1, 1, 1, 0])

def lists():
    """Rasters of 0, 1, 2 and 3 columns and rows with 0, 1, 2 and 3 valid cells, with the answers of model.py, and the gaps: M and each number below low."""
    global group; group = 'small'
    for w in range(1, 4):
        for h in range(1, 4):
            n = w * h
            for bits in range(2 ** n) if n < 9 else [b for b in range(512) if b.bit_count() < 4]:
                v = [(7 * k * k - 20 * k + 3 if bits >> k & 1 else (M, -99, -100)[k % 3]) for k in range(n)]; q = gaps(*(v[w * j:w * j + w] for j in range(h)), low=-98, a=10, tie=('mean', 'column', 'row')[bits % 3]); a = model.answer(q); case(f'{w} by {h}, {bits}', q, a['values'], a['marks'])

def forms():
    """How a line says a question: the order of the members, blanks, and lines that are none."""
    global group; group = 'form of a line'
    q = '"question": "gaps"', '"cells": [[0, null, 9], [4, -1, null]]', '"low": 0', '"reach": "size"', '"tie": "mean"', '"a": 10', '"b": 1'; good = {'values': [[0, 44, 90], [40, 61, 90]], 'marks': [[0, 1, 0], [0, 1, 1]]}
    line = lambda *m: '{' + ', '.join(m) + '}'; r = random.Random(1)
    raw('of the form', line(*q), good)
    for k in range(20): m = r.sample(q, 7); raw(f'another order {k}', line(*m), good)
    raw('no blanks', line(*q).replace(' ', ''), good); raw('many blanks', ''.join(f' \t{c}  \t ' if c in '{}[]:,' else c for c in line(*q)), good); raw('a return at the end', line(*q) + '\r', good)
    raw('a form feed', line(*q).replace(' ', '\f', 1), M); raw('-01', line(*q).replace('-1,', '-01,'), M)
    raw('-0', line(*q).replace('[0,', '[-0,'), good)
    for k in range(7): raw(f'without member {k}', line(*q[:k], *q[k + 1:]), M); raw(f'member {k} twice', line(*q, q[k]), M); raw(f'member {k} twice and one missing', line(*(q[k] if j == (k + 1) % 7 else q[j] for j in range(7))), M)
    changes = [('"gaps"', '"gap"'), ('"gaps"', '"size"'), ('"gaps"', 'gaps'), ('"question"', '"Question"'), ('"cells"', '"cell"'), ('"cells"', '"rows"'), ('"size"', '"mean"'), ('"size"', 'null'), ('"size"', '"Size"'), ('"mean"', '"size"'), ('"mean"', '"none"'), ('"mean"', '0'), ('"mean"', '"mean "'), ('"low": 0', '"low": null'), ('"low": 0', '"low": "0"'),
               ('"a": 10', '"a": null'), ('"a": 10', '"a": 10.0'), ('"a": 10', '"a": 1e1'), ('"a": 10', '"a": +10'), ('"a": 10', '"a": 010'), ('"a": 10', '"a": --10'), ('"a": 10', '"a": - 10'), ('"a": 10', '"a": 1 0'), ('"a": 10', '"a": [10]'), ('"a": 10', '"a"'), ('"a": 10', '"a" 10'), ('"a": 10', '"a": true'), ('"b"', "'b'"), ('"b": 1', '"b": 1, "c": 1'), ('"b": 1', '"b": 1,'),
               ('null, 9', 'Null, 9'), ('null, 9', 'nul, 9'), ('null, 9', 'nulll, 9'), ('null, 9', 'NaN, 9'), ('null, 9', '9'), ('null, 9', ', 9'), ('null, 9', 'null 9'), ('null, 9', 'null, 9,'), ('null, 9', '"null", 9'), ('], [', '] ['), ('], [', '], , ['), ('], [', '], [], ['), ('], [', '], 3, ['), ('null]]', 'null]'), ('null]]', 'null]]]'), ('[[0', '[0'), ('null]]', 'null], []]'), ('null]]', 'null, 5]]'), ('null]]', 'null]]}'), ('{', '[{'), ('{', '{{'), ('{', '')]
    for a, b in changes: assert a in line(*q); raw(f'{a} is {b}', line(*q).replace(a, b, 1), M)
    raw('two questions', line(*q) + line(*q), M); raw('something behind', line(*q) + ' 1', M); raw('a pair as in the reference', '[' + line(*q) + ', {}]', M)
    for t in ('', ' ', '{}', '[]', 'null', '{', '}', '"', '"question', '{"question": "gaps"}', '-', '{"a":-}', '\ufeff' + line(*q), line(*q).replace(' ', '\u00a0', 1), line(*q).replace('"', '\u201c'), line(*q)[:-1], line(*q)[1:]): raw(f'none: {t[:20]!r}', t, M)
    raw('two empty rows', model.text(gaps([], [])), {'refused': 'Size'}); raw('an empty row and a full one', model.text(gaps([], [1])), M); raw('a full row and an empty one', model.text(gaps([1], [])), M); raw('three rows, the last too long', model.text(gaps([1], [1], [1, 1])), M)

def chance(n, seed):
    global group; r = random.Random(seed); few = lambda *l: r.choice(l)
    for k in range(n):
        group = 'by chance'; w, h = few((1, 1), (1, 6), (7, 1), (2, 3), (3, 3), (4, 4), (5, 3), (r.randint(1, 8), r.randint(1, 8))); share = few(.05, .15, .3, .6, .9); low = few(0, 0, 0, -T, -3, 5); top = few(1, 2, 9, 1000, T)
        v = lambda: r.randint(max(-top, -T) if low < 0 or r.random() < .1 else 0, top)
        q = gaps(*([v() if r.random() < share else M for _ in range(w)] for _ in range(h)), low=low, reach=few('size', 'size', 1, 2, 3, 5, 10_000), tie=few('mean', 'column', 'row'), a=few(1, 1, 10, 1000, G, r.randint(1, 99)), b=few(1, 1, 2, 3, 7, G, r.randint(1, 99)))
        if r.random() < .03: name = few('low', 'reach', 'a', 'b'); q[name] = few(0, -1, T + 1, G + 1, 10_001, 1); group = 'one member changed'
        asked.append((group, f'{seed}/{k}', model.text(q), model.text(model.answer(q))))

def everything(n=20_000, seed=1): asked.clear(); words(); refusals(); ends(); ties(); lists(); forms(); chance(n, seed); return asked
def check(run, n=20_000, seed=1):
    every = everything(n, seed)
    with tempfile.TemporaryDirectory(prefix='gaps-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, _, q, _ in every)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[3] != g]; count = {}
    # model.py has to agree with the answers that are worked out by hand. It looks at all cells for each gap, so not for a long row.
    mine = [(g, name) for g, name, q, w in every if g in ('of the rule', 'refusals', 'ends of a range', 'ties and quarters') and len(q) < 5000 and model.text(model.answer(json.loads(q))) != w]
    for x in every: count[x[0]] = count.get(x[0], 0) + 1
    for (g, name, q, w), v in bad[:10]: print(f'WRONG {g}, {name}: {q[:200]}\n  {v[:200]}\n  and not {w[:200]}')
    if mine: print('model.py:', mine[:10])
    print('examples: ' + ', '.join(f'{v} {k}' for k, v in count.items()) + f'; {len(bad)} wrong, {len(mine)} wrong in model.py'); return len(bad) + len(mine)
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
