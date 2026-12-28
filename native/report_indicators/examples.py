"""Worked examples: examples.py PROGRAM. Every answer was worked out by hand from the words of the rule. This is a test and no proof, and the only check that
finds a wrong reading that the definition and the second statement share. All lines go through the program in one file."""
import itertools, os, pathlib, subprocess, sys, tempfile
M = -10 ** 12; HA = 10 ** 8; TOP = 10 ** 14
E = []  # name, line, answer

def line(l, listed): return [l[0], *([M] if l[1] is M else [len(l[1]), *l[1]])] if listed else list(l)
def layer(l, listed=False): return [0] if l is None else [1, len(l), *(n for x in l for n in line(x, listed))]
def ask(kind, a, b, w, asked, n, ys, *layers):
    """The words of a question. A layer is None, or its lines; in sections 7, 10 and 12 the first has a list in each line."""
    asked = asked if isinstance(asked, list) else [asked]
    return [kind, a, b, w, len(asked), n, *asked, *ys, *(n for i, l in enumerate(layers) for n in layer(l, i == 0 and kind in (7, 10, 12)))]
def says(name, q, *want): E.append((name, ' '.join(map(str, q)), ' '.join(map(str, want))))
def ok(name, q, *want): says(name, q, 0, *want)
def ha(*l): return [M if x is M else round(x * HA) for x in l]

# {1 Section 2}
L = [(1, 50), (2, M), (3, 7), (3, 8), (4, 6), (4, 6), (9, 1)]
cells = lambda l, asked, w=4: ask(2, 0, 0, w, asked, 0, [], l)
ok('2.1', cells(L, [1, 2, 3, 4]), 50, 0, M, 4, M, 3, 6, 0)
ok('2.1 one alone', cells(L, 3), M, 3); ok('2.1 the other way round', cells(L, [4, 3, 2, 1, 1]), 6, 0, M, 3, M, 4, 50, 0, 50, 0)
ok('2.2', cells([], 1), M, 2); ok('2.3', cells(None, 1), M, 1)
ok('2.4', [21, 2, -1, -9999, 4, 1, 0, 1, -1, 1, -9999, 0, 0], 0, M, M, M)
ok('2.5 a mark', [22, 1, -9999, 2, 0, M], 1, 0, 1, -9999); ok('2.5 none', [22, 0, 0, 2, 0, M], 1, 0, 0, 0)
says('2.6', [22, 1, -1, 2, -1, M], 14); ok('2.7', [21, 1, -1, 2, 1, M, 1, 5], M, 5)
ok('M differs from a known value', cells([(1, M), (1, 5)], 1), M, 3); ok('a known value differs from M', cells([(1, 5), (1, M)], 1), M, 3); ok('0 differs from M', cells([(1, 0), (1, M)], 1), M, 3)
ok('twice blank', cells([(1, M), (1, M)], 1), M, 4); ok('0 is known', cells([(1, 0)], 1), 0, 0); ok('no range', cells([(1, -3), (2, 10 ** 30)], [1, 2]), -3, 0, 10 ** 30, 0)
ok('a number beside M', cells([(1, M + 1), (2, M - 1)], [1, 2]), M + 1, 0, M - 1, 0); ok('only the last of three differs', cells([(1, 5), (1, 5), (1, 6)], 1), M, 3); ok('only the first of three differs', cells([(1, 6), (1, 5), (1, 5)], 1), M, 3)
ok('the one in the middle differs', cells([(1, 5), (2, 1), (1, 6), (1, 5)], 1), M, 3); ok('a key above W is not used', cells([(5, 1), (2, 3)], 2), 3, 0); ok('W itself', cells([(4, 9)], 4), 9, 0)
ok('no marks', [21, 0, 2, 1, 7, 0, 0], 7, M); ok('no values', [21, 1, 5, 0]); ok('no values to write', [22, 0, 0, 0]); ok('a mark of 0', [21, 1, 0, 3, 1, 0, 1, 1, 0, 0], M, 1, M)
ok('a blank is no 0', [21, 1, 5, 1, 0, 0], M); ok('nor the number behind it', [21, 0, 1, 0, 77], M); ok('writing 0 for missing', [22, 1, 0, 2, M, 5], 1, 0, 1, 5); says('writing 0 for missing beside a 0', [22, 1, 0, 2, 0, M], 14)
ok('a mark that nothing needs', [22, 1, 3, 2, 1, 2], 1, 1, 1, 2); says('a clash without a missing value', [22, 1, 3, 2, 1, 3], 14); says('a mark that is M', [21, 2, 5, M, 1, 1, 1], 11); says('writing with M', [22, 1, M, 1, 1], 11)
says('a mark that is no number', [21, 1, 1.5, 1, 1, 1], 11); says('a value that is none', [21, 1, 5, 1, 1, 1.5], 13); says('writing one that is none', [22, 0, 0, 2, 5, 'x'], 13); says('writing with a mark that is none', [22, 1, 'x', 1, 5], 11)
says('range before clash', [22, 1, 5, 2, 5, 'x'], 13); says('argument before range', [22, 1, M, 1, 'x'], 11); says('argument before range in reading', [21, 1, M, 1, 1, 'x'], 11)

# {1 Section 3}
worse = lambda one, two, second=0, limit=30 * HA, w=1: ask(3, second, limit, w, 1, 0, [], one, two)
def s3(name, one, two, area, all_, less):
    f = [(1, *ha(*one))]; c = None if two is None else [(1, *ha(*two))]
    for second, flag in ((0, all_), (1, less)): ok(f'{name}, second {second}', worse(f, c, second), *area, *flag)
s3('3.1', (1, 2), (3, 4, 5, 20), (15 * HA, 0), (0, 0), (0, 0)); s3('3.2', (1, M), (3, 4, 5, 20), (M, 4), (M, 4), (M, 4)); s3('3.3', (10, 20), (31, 0, 0, 31), (61 * HA, 0), (0, 0), (0, 0))
s3('3.4', (10, 20 + 1 / HA), (10, 10, 10, 31), (60 * HA + 1, 0), (1, 0), (0, 0)); s3('3.5', (20, 20), (10, 10, 11, M), (71 * HA, 0), (M, 4), (1, 0)); s3('3.6', (1, 2), None, (M, 1), (M, 1), (M, 1)); s3('3.7', (0, 0), (0, 0, 0, 0), (0, 0), (0, 0), (0, 0))
s3('the second area exactly at the limit', (20, 20), (10, 10, 10, 30), (70 * HA, 0), (0, 0), (0, 0)); s3('and a little above', (20, 20), (10, 10, 10 + 1 / HA, 30 + 1 / HA), (70 * HA + 1, 0), (1, 0), (1, 0))
s3('ds missing', (20, 20), (M, 10, 30, 41), (M, 4), (1, 0), (M, 4)); s3('td missing', (20, 20), (31, M, 0, 41), (M, 4), (1, 0), (M, 4)); s3('ts missing', (20, 20), (31, 0, M, 41), (M, 4), (1, 0), (M, 4)); s3('missing below the limit', (0, 0), (M, 0, 0, M), (M, 4), (M, 4), (M, 4))
s3('each part once', (1, 10), (100, 1000, 10000, 5), (11111 * HA, 0), (0, 0), (0, 0))
ok('the first missing one gives the reason', worse(None, []), M, 1, M, 1); ok('the second layer when the first is known', worse([(1, 1, 1)], []), M, 2, M, 2); ok('fs before ds', worse([(1, 1, M), (1, 1, M)], []), M, 4, M, 4); ok('fb before fs', worse([(1, 1, M), (1, 2, M)], None), M, 3, M, 3)
ok('all differs, second 0', worse([(1, 1, 1)], [(1, 1, 1, 1, 5), (1, 1, 1, 1, 6)], 0), 5, 0, M, 3); ok('all differs, second 1', worse([(1, 1, 1)], [(1, 1, 1, 1, 5), (1, 1, 1, 1, 6)], 1), 5, 0, 0, 0)
ok('a limit of 0', worse([(1, 1, 0)], [(1, 0, 0, 1, 1)], 1, 0), 2, 0, 1, 0); ok('a limit of 0 and areas of 0', worse([(1, 0, 0)], [(1, 0, 0, 1, 1)], 1, 0), 1, 0, 0, 0); ok('the highest limit', worse([(1, TOP, 1)], [(1, TOP, 1, 0, TOP)], 1, TOP), 2 * TOP + 2, 0, 1, 0)

# {1 Section 4}
trees = lambda up, down, part=75, w=1: ask(4, part, 0, w, 1, 0, [], up, down)
ok('4.1', trees([(1, 5)], [(1, 10 * HA, 3)]), 5, 0, 10 * HA, 0, 3, 0, 750000000, 0); ok('4.2', trees([(1, 0)], [(1, 2, 0)]), 0, 0, 2, 0, 0, 0, 2, 0); ok('4.3', trees([(1, 0)], [(1, 0, 0)]), 0, 0, 0, 0, 0, 0, 0, 0)
ok('4.4', trees([(1, 1)], [(1, M, 3 * HA)]), 1, 0, M, 4, 3 * HA, 0, M, 4); ok('a quarter goes down', trees([(1, 1)], [(1, 3, 9)]), 1, 0, 3, 0, 9, 0, 2, 0); ok('0.75 goes up', trees([(1, 1)], [(1, 1, 9)]), 1, 0, 1, 0, 9, 0, 1, 0)
ok('no part', trees(None, [(1, 7, 8)], 0), M, 1, 7, 0, 8, 0, 0, 0); ok('all of it', trees([], [(1, 7, M)], 100), M, 2, 7, 0, M, 4, 7, 0); ok('49 hundredths go down', trees([(1, 1)], [(1, 1, 1)], 49), 1, 0, 1, 0, 1, 0, 0, 0); ok('50 hundredths go up', trees([(1, 1)], [(1, 1, 1)], 50), 1, 0, 1, 0, 1, 0, 1, 0)

# {1 Section 5}
def name(what, table, text, *want): ok(what, [5, table, len(text), *map(ord, text)], *want)
A, G, D, T = 1, 2, 3, 4
name('5.1', A, 'Hard-Rock', 0, 0); name('5.2', G, ' Semi_ Critical ', 1, 0); name('5.3', T, 'SAND', 0, 0); name('5.4', T, 'Clay (heavy)', 3, 0); name('5.4, without the brackets', T, 'Clay heavy', M, 6)
for t in ('', '--', 'No Data', ' ', 'no_data', 'NO-DATA', '\tno \r\n data '): name(f'5.5 {t!r}', A, t, M, 4)
name('5.6', A, 'Basalt', M, 6); name('5.8', A, 'Hard\tRock', 0, 0); name('5.8, a no-break space', A, 'Hard\u00a0Rock', M, 6); name('a long dash', A, 'Hard\u2013Rock', M, 6); name('an accent', T, 'S\u00c1ND', M, 6)
TABLES = {A: {'hard rock': 0, 'alluvium': 1, 'alluvial': 1}, G: {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4},
 D: {'excessively drained': 0, 'somewhat excessively drained': 0, 'well drained': 1, 'moderately well drained': 1, 'poorly drained': 2, 'very poorly drained': 2, 'imperfectly drained': 3},
 T: {'sand': 0, 'loamy sand': 0, 'sandy loam': 0, 'silt': 1, 'silt loam': 1, 'loam': 1, 'sandy clay loam': 2, 'silty clay loam': 2, 'clay loam': 2, 'clay (heavy)': 3, 'silty clay': 3, 'clay': 3, 'sandy clay': 3}}
for t, l in TABLES.items():
    for n, c in l.items():
        name(f'{n}', t, n, c, 0); name(f'{n} in capitals', t, '_' + n.upper().replace(' ', '\r-\n') + '  ', c, 0); name(f'{n} and a letter', t, n + 'x', M, 6); name(f'{n} without its first', t, n[1:], M, 6); name(f'{n} without its last', t, n[:-1], M, 6); name(f'x in front of {n}', t, 'x ' + n, M, 6)
        if ' ' in n: name(f'{n} in one word', t, n.replace(' ', ''), M, 6)
        for u in TABLES:
            if u != t and n not in TABLES[u]: name(f'{n} in table {u}', u, n, M, 6)
for c in range(300):  # which signs stand for a space, and which for a letter
    name(f'sign {c} between', A, 'hard' + chr(c) + 'rock', *((0, 0) if c in (32, 45, 95, 9, 10, 13) else (M, 6))); name(f'sign {c} for an s', G, chr(c) + 'afe', *((0, 0) if c in (ord('s'), ord('S')) else (M, 6)))
name('only a bracket', T, '(', M, 6); name('no data and more', A, 'no data x', M, 6); name('nodata', A, 'nodata', M, 6); ok('signs that are none', [5, 1, 2, -5, 10 ** 20], M, 6)
FORMS = 'Broad Sloppy and Hilly', 'Mostly Plains', 'Mostly Hills and Valleys', 'Broad Plains and Slopes'
for c, n in enumerate(FORMS): ok(f'landform {c}', [51, c], 0, len(n), *map(ord, n))
ok('5.7', [51, -1], 6, M); ok('landform 4', [51, 4], 6, M); ok('landform M', [51, M], 4, M); says('a landform that is no number', [51, 0.5], 13); says('table 0', [5, 0, 0], 11); says('table 5', [5, 5, 0], 11); says('a sign that is no number', [5, 1, 1, 'a'], 13); says('table before sign', [5, 'x', 1, 'a'], 11)

# {1 Section 6}
def share(one, two, gaps=1, n=None, w=1): return ask(6, gaps, 0, w, 1, len(one[0]) - 2 if n is None else n, [], one, two)
A1 = 100 * HA; C1 = [(1, 50 * HA)]; C5 = 5000, 0
for g in (0, 1): ok(f'6.1, {g}', share([(1, A1, *ha(10, 20, 30))], C1, g), 2000, 0, 3, 3, *C5)
ok('6.2 skip', share([(1, A1, *ha(10, M, 30))], C1), 2000, 0, 2, 3, *C5); ok('6.2 strict', share([(1, A1, *ha(10, M, 30))], C1, 0), M, 4, 2, 3, *C5); ok('6.3', share([(1, A1, M, M)], C1), M, 4, 0, 2, *C5); ok('6.3 strict', share([(1, A1, M, M)], C1, 0), M, 4, 0, 2, *C5)
for g in (0, 1): ok(f'6.4, {g}', share([(1, A1)], C1, g), M, 5, 0, 0, *C5); ok(f'6.5, {g}', share([(1, 0, 5, M, 7)], C1, g), M, 5, 2, 3, M, 5); ok(f'6.9, {g}', share([(1, 0, M, M)], [(1, M)], g), M, 5, 0, 2, M, 4)
ok('6.6', share([(1, 3 * HA, 0)], [(1, HA)]), 0, 0, 1, 1, 3333, 0); ok('6.7', share([(1, 200 * HA, 0)], [(1, HA // 100)]), 0, 0, 1, 1, 1, 0); ok('6.7, a little less', share([(1, 200 * HA, 0)], [(1, HA // 100 - 1)]), 0, 0, 1, 1, 0, 0)
ok('6.8', share([(1, 90 * HA, 0)], [(1, M)]), 0, 0, 1, 1, M, 4); ok('6.10', share([(1, M, 10, M)], C1), M, 4, 1, 2, M, 4)
ok('6.11 skip', share([(1, A1, *ha(10, 20)), (1, A1, *ha(10, 30))], C1), 1000, 0, 1, 2, *C5); ok('6.11 strict', share([(1, A1, *ha(10, 20)), (1, A1, *ha(10, 30))], C1, 0), M, 3, 1, 2, *C5)
ok('the layer is absent', share([(1, 1, 1, 1)], C1)[:6] + [1, 0, 1, 1, 1, 50], M, 1, 0, 2, M, 1); ok('no line', share([(2, 1, 1, 1)], C1, w=2), M, 2, 0, 2, M, 2); ok('C has no layer', share([(1, 100, 1, 1)], None), 100, 0, 2, 2, M, 1); ok('above 100 percent', share([(1, 100, 150)], [(1, 300)]), 15000, 0, 1, 1, 30000, 0)
ok('half a hundredth goes up', share([(1, 20000, 1)], [(1, 3)]), 1, 0, 1, 1, 2, 0); ok('the mean is rounded once', share([(1, 60000, 1, 2, 5)], [(1, 0)]), 0, 0, 3, 3, 0, 0); ok('and up', share([(1, 60000, 1, 2, 6)], [(1, 0)]), 1, 0, 3, 3, 0, 0)
ok('100 years', share([(1, 100, *([1] * 99), 2)], [(1, 0)]), 101, 0, 100, 100, 0, 0); says('101 years', share([(1, 100, *([1] * 101))], [(1, 0)]), 12); ok('differ comes first', share([(1, 9, M, 1), (1, 9, M, 2)], C1, 0, w=1)[:-1] + [9], M, 4, 0, 2, 10000, 0); ok('differ is the first', share([(1, 9, 1, M), (1, 9, 2, M)], [(1, 9)], 0), M, 3, 0, 2, 10000, 0)
ok('skip, all missing for two reasons', share([(1, 9, 1, M), (1, 9, 2, M)], [(1, 9)], 1), M, 3, 0, 2, 10000, 0); ok('A differs', share([(1, 9, 1), (1, 8, 1)], [(1, 9)]), M, 3, 1, 1, M, 3); ok('a known year of 0 counts', share([(1, 100, 0, 1)], [(1, 9)]), 50, 0, 2, 2, 900, 0)

# {1 Section 7}
up = lambda one, two=[(1, 5)], quiet=1, w=4: ask(7, quiet, 0, w, 1, 0, [], one, two)
F = 5, 0
ok('7.1', up([(1, [2, 3])]), 2, 0, *F); ok('7.2', up([(1, [2, 2, 1])]), 1, 0, *F); ok('7.3', up([(1, [])]), 0, 0, *F); ok('7.4', up([(1, M)]), M, 4, *F); ok('7.5', up([(1, [])], [(1, 150)]), 0, 0, 150, 0)
ok('7.6 quiet', up([(1, [])], [(1, M)]), 0, 0, 0, 0); ok('7.6', up([(1, [])], [(1, M)], 0), 0, 0, M, 4); ok('7.8', up([(1, [0, -5, 9])]), 3, 0, *F)
for quiet in (0, 1): ok(f'7.7, {quiet}', up([(1, [])], None, quiet), 0, 0, M, 1); ok(f'no line of fires, {quiet}', up(None, [(2, 1)], quiet), M, 1, M, 2); ok(f'fires differ, {quiet}', up([], [(1, 1), (1, M)], quiet), M, 2, M, 3)
ok('an M in the list', up([(1, [2, M, 3])]), M, 4, *F); ok('an M at the end', up([(1, [2, M])]), M, 4, *F); ok('the same list twice', up([(1, [2, 3]), (1, [2, 3])]), 2, 0, *F); ok('another order', up([(1, [2, 3]), (1, [3, 2])]), M, 3, *F); ok('one is longer', up([(1, [2, 3]), (1, [2])]), M, 3, *F); ok('one is shorter', up([(1, [2]), (1, [2, 3])]), M, 3, *F)
ok('empty is not blank', up([(1, []), (1, M)]), M, 3, *F); ok('blank is not empty', up([(1, M), (1, [])]), M, 3, *F); ok('lists with M alike', up([(1, [M]), (1, [M])]), M, 4, *F); ok('only itself', up([(1, [1, 1])]), 0, 0, *F); ok('far apart', up([(1, [7, 8, 7, 9, 8, 7])]), 3, 0, *F); ok('all different', up([(1, [*range(2, 12), 1])]), 10, 0, *F)
ok('1,000 entries', up([(1, list(range(1, 1001)))]), 999, 0, *F); says('1,001 entries', up([(1, list(range(1, 1002)))]), 12); ok('watershed 3 has itself left out', ask(7, 1, 0, 4, [3, 1], 0, [], [(1, [1, 3]), (3, [1, 3])], [(1, 5), (3, 0)]), 1, 0, 0, 0, 1, 0, 5, 0)

# {1 Section 8}
V = [200000 + 10000 * i for i in range(11)]; T8 = 280000; C8 = 100 * HA
soil = lambda v, c=C8, edge=0, t=T8: ask(8, edge, t, 1, 1, 0, [], v if v is None else [(1, *v)], c if c is None else [(1, c)])
def s8(name, v, edge, percent, low, high, area, **more): ok(name, soil(v, edge=edge, **more), percent, 0, low, 0, high, 0, area, 0)
s8('8.1 with', V, 0, 8000, 80, 90, 80 * HA); s8('8.1 below', V, 1, 8000, 70, 80, 80 * HA)
for e in (0, 1): s8(f'8.2, {e}', V, e, 8500, 80, 90, 85 * HA, t=285000); s8(f'8.3, {e}', [v + 81000 for v in V], e, 0, 0, 5, 0)
s8('8.4 with', [T8] * 11, 0, 10000, 95, 100, 100 * HA); s8('8.4 below', [T8] * 11, 1, 0, 0, 5, 0); s8('8.5 with', [v + 80000 for v in V], 0, 500, 5, 10, 5 * HA); s8('8.5 below', [v + 80000 for v in V], 1, 0, 0, 5, 0)
s8('8.6 with', [v - 20000 for v in V], 0, 10000, 95, 100, 100 * HA); s8('8.6 below', [v - 20000 for v in V], 1, 9500, 90, 95, 95 * HA)
ok('8.7', soil([*V[:2], M, *V[3:]]), *[M, 4] * 4); ok('8.8', soil([*V[:2], 205000, *V[3:]]), *[M, 5] * 4); ok('8.9 with', soil(V, M), 8000, 0, 80, 0, 90, 0, M, 4); ok('8.9 below', soil(V, M, 1), 8000, 0, 70, 0, 80, 0, M, 4); ok('8.10', soil([*V[:2], 205000, *V[3:]], M), *[M, 5] * 3, M, 4)
for j, (p, q) in enumerate(zip([0, 5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95], [5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95, 100])):  # half way between two of the eleven
    half = p * 100 if j == 0 else 10000 if j == 11 else (p + q) * 50; s8(f'between {p} and {q}', V, 0, half, p, q, half * HA // 100, t=195000 + 10000 * j)
s8('all but v11', [T8 - 1] * 10 + [T8 + 1], 0, 9250, 90, 95, 9250 * HA // 100); s8('v11 a little below', [T8 - 1] * 11, 1, 10000, 95, 100, 100 * HA); s8('v1 a little above', [T8 + 1] * 11, 0, 0, 0, 5, 0)
s8('a third of a step', [0] * 9 + [3, 3], 0, 8333, 80, 90, 83, t=1, c=100); s8('two thirds', [0] * 9 + [3, 3], 0, 8667, 80, 90, 87, t=2, c=100); s8('the area is not made from the rounded percent', [0] * 9 + [3, 3], 0, 8333, 80, 90, 83333333, t=1, c=10 ** 8); s8('two at the limit', [0] * 5 + [7, 7] + [9] * 4, 0, 6000, 60, 70, 6, t=7, c=10); s8('two at the limit, below', [0] * 5 + [7, 7] + [9] * 4, 1, 5000, 40, 50, 5, t=7, c=10)
s8('half a cm\u00b2 goes up', [0] * 6 + [2] * 5, 0, 5500, 50, 60, 1, t=1, c=1); s8('a little less goes down', V, 0, 4900, 40, 50, 0, t=249000, c=1)
ok('falls at the end', soil([*V[:10], V[9] - 1]), *[M, 5] * 4); ok('falls at the beginning', soil([V[1] + 1, *V[1:]]), *[M, 5] * 4); ok('the last is missing', soil([*V[:10], M], None), *[M, 4] * 4); ok('a missing one before one that falls', soil([M, 5, 4, *V[3:]]), *[M, 4] * 4); ok('C has no layer', soil(V, None, t=0), 0, 0, 0, 0, 5, 0, M, 1); ok('no soil', soil(None, None), *[M, 1] * 4)
ok('no line of C', ask(8, 0, 1, 2, 1, 0, [], [(1, *V)], [(2, 5)]), 0, 0, 0, 0, 5, 0, M, 2)

# {1 Section 9}
loss = lambda years, two, gaps=1: ask(9, gaps, 0, 1, 1, 0, [], years, two)
D9 = [(1, 5 * HA, 0)]
for g in (0, 1): ok(f'9.1, {g}', loss([(1, *ha(30, 60, 90))], D9, g), 60 * HA, 0, 3, 3, 833, 0, 0, 0)
ok('9.2 skip', loss([(1, *ha(30, M, 90))], D9), 60 * HA, 0, 2, 3, 833, 0, 0, 0); ok('9.2 strict', loss([(1, *ha(30, M, 90))], D9, 0), M, 4, 2, 3, M, 4, M, 4); ok('9.3', loss([(1, 0, 0, 0)], D9), 0, 0, 3, 3, M, 5, M, 5); ok('9.4', loss([(1, *ha(30, 60, 90))], [(1, M, 0)]), 60 * HA, 0, 3, 3, M, 4, 0, 0)
ok('9.5', loss([(1, 1, 1, 0)], [(1, 1, 0)]), 1, 0, 3, 3, 15000, 0, 0, 0); ok('the gain', loss([(1, 10, 10, 10)], [(1, 1, 2)]), 10, 0, 3, 3, 1000, 0, 2000, 0); ok('a missing gain with a sum of 0', loss([(1, 0, 0, 0)], [(1, 3, M)]), 0, 0, 3, 3, M, 5, M, 4); ok('no year', loss([(1, M, M, M)], None), M, 4, 0, 3, M, 4, M, 4); ok('absent', loss(None, None, 0), M, 1, 0, 3, M, 1, M, 1)
ok('the mean before its own cell', loss([], None), M, 2, 0, 3, M, 2, M, 2); ok('no layer of change', loss([(1, 3, 3, 3)], None), 3, 0, 3, 3, M, 1, M, 1); ok('half goes up', loss([(1, 1, 2, M)], [(1, 0, 0)]), 2, 0, 2, 3, 0, 0, 0, 0); ok('a third goes down', loss([(1, 1, 1, 2)], [(1, 0, 0)]), 1, 0, 3, 3, 0, 0, 0, 0); ok('years differ', loss([(1, 1, 2, 3), (1, 1, 2, 4)], [(1, 3, 3)]), 2, 0, 2, 3, 20000, 0, 20000, 0); ok('the first missing one, strict', loss([(1, 1, 2, M), (1, 1, 3, M)], None, 0), M, 3, 1, 3, M, 3, M, 3)

# {1 Section 10}
streams = lambda l, w=1: ask(10, 0, 0, w, 1, 0, [], l)
ok('10.1', streams([(1, [1500000, 250000])]), 1750000, 0); ok('10.2', streams([(1, [])]), 0, 0); ok('10.3', streams([(1, [1500000, M])]), M, 4); ok('10.4', streams([(1, M)]), M, 4); ok('no layer', streams(None), M, 1); ok('no line', streams([]), M, 2); ok('differ', streams([(1, [1, 2]), (1, [2, 1])]), M, 3); ok('alike', streams([(1, [1, 2]), (1, [1, 2])]), 3, 0); ok('1,000 lengths', streams([(1, [10 ** 10] * 1000)]), 10 ** 13, 0); says('1,001 lengths', streams([(1, [1] * 1001)]), 12)

# {1 Section 11}  A line is the key, s, and an area for each year.
def ever(ys, lines, latest=1, e=2025, w=1): return ask(11, latest, e, w, 1, len(ys), ys, lines)
both = 0, 1
for g in both:
    ok(f'11.1, {g}', ever([2025], [(1, 10000, 50 * HA)], g), 50 * HA, 0, 2025); ok(f'11.3, {g}', ever([], [(1, 750000)], g), 75 * HA, 0, 0); ok(f'11.4, {g}', ever([2025], [(1, 10000, 0)], g), 0, 0, 2025); ok(f'11.5, {g}', ever([2026], [(1, M, 60 * HA)], g), M, 4, M); ok(f'11.7, {g}', ever([2025], None, g), M, 1, M)
    says(f'11.8, {g}', ever(list(range(2000, 2101)), [(1, M, *[0] * 101)], g), 12); says(f'11.9, {g}', ever([1999], None, g), 13); says(f'11.9 twice, {g}', ever([1999, 1999], None, g), 12); ok(f'no line, {g}', ever([2025], [], g), M, 2, M)
ok('11.2 asked', ever([2024], [(1, M, 40 * HA)], 0), M, 4, M); ok('11.2 latest', ever([2024], [(1, M, 40 * HA)]), 40 * HA, 0, 2024)
two = [(1, M, *ha(40, 50)), (1, M, *ha(40, 60))]; ok('11.6 latest', ever([2024, 2025], two), 40 * HA, 0, 2024); ok('11.6 asked', ever([2024, 2025], two, 0), M, 4, M)
for p in itertools.permutations([(2020, 1), (2023, 2), (2024, M), (2026, 4)]): ok(f'in any order {p}', ever([y for y, _ in p], [(1, 7, *(c for _, c in p))]), 2, 0, 2023)
ok('the year 2000', ever([2000], [(1, 7, 9)]), 9, 0, 2000); ok('asked for 2000', ever([2000, 2001], [(1, 7, 9, 8)], 1, 2000), 9, 0, 2000); ok('the year 2100', ever([2100, 2099], [(1, 7, 9, 8)], 0, 2100), 9, 0, 2100); ok('s comes last', ever([2020], [(1, 7, M)]), 70000, 0, 0); ok('s of 0', ever([2020], [(1, 0, M)]), 0, 0, 0); ok('s differs', ever([2020], [(1, 0, M), (1, 1, M)]), M, 3, M); ok('100 years', ever(list(range(2000, 2100)), [(1, M, *range(100))]), 25, 0, 2025)
says('a year of 1999', ever([1999], [(1, 7, 9)]), 13); says('a year of 2101', ever([2101], [(1, 7, 9)]), 13); says('e of 1999', ever([], [(1, 7)], 1, 1999), 11); says('e of 2101', ever([], [(1, 7)], 1, 2101), 11); says('a year that is no number', ever(['x'], [(1, 7, 9)]), 13); says('two of them are not the same', ever(['x', 'y'], [(1, 7, 9, 9)]), 13); says('a year twice, not beside each other', ever([2001, 2002, 2001], [(1, 7, 9, 9, 9)]), 12)

# {1 Section 12}
weeks = lambda l: ask(12, 0, 0, 1, 1, 0, [], l)
def s12(name, l, *want): ok(name, weeks([(1, l)]), *(n for v in want for n in (v, 0)))
s12('12.1', [0, 1, 2, 3, 3], 1, 1, 1, 2, 0); ok('12.2', weeks([(1, [])]), *[M, 5] * 5); s12('12.3', [0, -1, 2, M], 1, 0, 1, 0, 2); ok('12.4', weeks([(1, M)]), *[M, 4] * 5); ok('no layer', weeks(None), *[M, 1] * 5); ok('no line', weeks([]), *[M, 2] * 5); ok('differ', weeks([(1, [1]), (1, [2])]), *[M, 3] * 5)
s12('4 and more', [4, 3, 5, 10 ** 30], 0, 0, 0, 1, 3); s12('60 weeks', [0] * 10 + [1] * 11 + [2] * 12 + [3] * 13 + [9] * 14, 10, 11, 12, 13, 14); says('61 weeks', weeks([(1, [0] * 61)]), 12); s12('only others', [7], 0, 0, 0, 0, 1)

# {1 Refusals}  For each section a question that is right, and how to spoil it.
R = {2: lambda **k: cells([(1, 5)], **({'asked': 1} | k)), 3: lambda w=4, asked=1, second=0, limit=0, one=[(1, 1, 1)], two=[(1, 1, 1, 1, 1)]: ask(3, second, limit, w, asked, 0, [], one, two), 4: lambda w=4, asked=1, part=1, one=[(1, 1)], two=[(1, 1, 1)]: ask(4, part, 0, w, asked, 0, [], one, two),
 6: lambda w=4, asked=1, gaps=0, one=[(1, 1, 1)], two=[(1, 1)]: ask(6, gaps, 0, w, asked, 1, [], one, two), 7: lambda w=4, asked=1, quiet=0, one=[(1, [1])], two=[(1, 1)]: ask(7, quiet, 0, w, asked, 0, [], one, two), 8: lambda w=4, asked=1, edge=0, t=1, one=[(1, *V)], two=[(1, 1)]: ask(8, edge, t, w, asked, 0, [], one, two),
 9: lambda w=4, asked=1, gaps=0, one=[(1, 1, 1, 1)], two=[(1, 1, 1)]: ask(9, gaps, 0, w, asked, 0, [], one, two), 10: lambda w=4, asked=1, one=[(1, [1])]: ask(10, 0, 0, w, asked, 0, [], one), 11: lambda w=4, asked=1, latest=0, e=2025, ys=[2025], one=[(1, 1, 1)]: ask(11, latest, e, w, asked, len(ys), ys, one), 12: lambda w=4, asked=1, one=[(1, [1])]: ask(12, 0, 0, w, asked, 0, [], one)}
for k, q in R.items():
    for w, asked, why in ((4, 5, 11), (4, 0, 11), (4, -1, 11), (4, M, 11), (4, [1, 5], 11), (4, [5, 1], 11), (0, 1, 11), (-3, 1, 11), (M, 1, 11), ('x', 1, 11), (4, 'x', 11), (4, 1.0, 11), (100001, 1, 12), (200000, 1, 12), (200000, 300000, 11)): says(f'{k}: W = {w}, asked {asked}', q(w=w, asked=asked), why)
    E.append((f'{k}: W = 100,000', ' '.join(map(str, q(w=100000))), None))
def args(k, name, good, bad):
    for v in good: E.append((f'{k}: {name} = {v}', ' '.join(map(str, R[k](**{name: v}))), None))
    for v in bad: says(f'{k}: {name} = {v}', R[k](**{name: v}), 11)
for k, n in ((3, 'second'), (6, 'gaps'), (7, 'quiet'), (8, 'edge'), (9, 'gaps'), (11, 'latest')): args(k, n, (0, 1), (-1, 2, M, 0.5, 'less'))
args(3, 'limit', (0, TOP), (-1, TOP + 1, M, 'x')); args(4, 'part', (0, 100), (-1, 101, M, 75.5)); args(8, 't', (0, 10 ** 9), (-1, 10 ** 9 + 1, M, 'x')); args(11, 'e', (2000, 2100), (1999, 2101, M, 'x'))
# Each field: the lowest and the highest value, and one below and one above. A line for watershed 9, which is not asked for, is looked at as well.
FIELDS = {3: ((TOP,) * 2, (TOP,) * 4), 4: ((TOP,), (TOP,) * 2), 6: ((TOP,) * 2, (TOP,)), 7: (None, (10 ** 9,)), 8: ((10 ** 9,) * 11, (TOP,)), 9: ((TOP,) * 3, (TOP,) * 2), 11: ((10 ** 10, TOP),)}
for k, layers in FIELDS.items():
    for which, tops in zip(('one', 'two'), layers):
        if tops is None: continue
        for key in (1, 9):
            for j, top in enumerate(tops):
                for v in (0, top, M): E.append((f'{k}: {which} field {j} is {v} for {key}', ' '.join(map(str, R[k](**{which: [(key, *(v if i == j else 0 for i in range(len(tops))))]}))), None))
                for v in (-1, top + 1, 'x', 1.5): says(f'{k}: {which} field {j} is {v} for {key}', R[k](**{which: [(key, *(v if i == j else 0 for i in range(len(tops))))]}), 13)
        for key in (0, -1, M, 'x'): says(f'{k}: {which} key {key}', R[k](**{which: [(key, *(0 for _ in tops))]}), 13)
for k, top, most in ((7, None, 1000), (10, 10 ** 10, 1000), (12, None, 60)):
    for key in (1, 9):
        for v in (-1, 10 ** 10, 10 ** 10 + 1, M): (says(f'{k}: an entry {v} for {key}', R[k](one=[(key, [0, v])]), 13) if top and v not in (10 ** 10, M) else E.append((f'{k}: an entry {v} for {key}', ' '.join(map(str, R[k](one=[(key, [0, v])]))), None)))
        says(f'{k}: an entry that is no number for {key}', R[k](one=[(key, [0, 'x'])]), 13); says(f'{k}: {most + 1} entries for {key}', R[k](one=[(key, [0] * (most + 1))]), 12); E.append((f'{k}: {most} entries for {key}', ' '.join(map(str, R[k](one=[(key, [0] * most)]))), None))
    for key in (0, -1, M, 'x'): says(f'{k}: key {key}', R[k](one=[(key, [0])]), 13)
says('2: key 0', cells([(0, 1)], 1), 13); says('2: a value that is no number', cells([(1, 'x')], 1), 13); says('2: key 0 beside a right line', cells([(1, 1), (0, 1)], 1), 13)
# The order: Argument, Size, Range.
says('part 101 and an area of -1', R[4](part=101, one=[(1, -1)]), 11); says('all = -1 with less', R[3](second=1, two=[(1, 1, 1, 1, -1)]), 13); says('fires of -1', R[7](two=[(1, -1)]), 13); says('W and a value', R[4](w=100001, one=[(1, -1)]), 12); says('part and W', R[4](w=100001, part=101), 11)
says('a year twice and an area', R[11](ys=[2001, 2001], one=[(1, 1, -1, 1)]), 12); says('e, a year twice and an area', R[11](e=1, ys=[2001, 2001], one=[(1, 1, -1, 1)]), 11); says('1,001 entries and fires of -1', R[7](one=[(1, [0] * 1001)], two=[(1, -1)]), 12); says('101 years and an area', share([(1, -1, *([1] * 101))], [(1, 0)]), 12)
# {1 Lines that are no question}
for q in ([], [1], [0], [13], [52], [-2], ['x'], [2.0], [M], [5], [5, 1], [5, 1, 1], [5, 1, 2, 65], [5, 1, 0, 65], [5, 1, 'x'], [5, 1, -1], [51], [51, 1, 1], [21], [21, 0], [21, -1, 0], [21, 1, 0], [21, 0, 1, 1], [21, 0, 1, 2, 5], [21, 0, 1, 1, 5, 1, 5], [21, 0, 'x'], [21, 'x', 0], [21, 0, 1, 'x', 5], [22], [22, 0, 0], [22, 2, 0, 0], [22, 0, 1, 0], [22, 0, 'x', 0], [22, 1, 5, 1], [22, 1, 5, 0, 1], [22, 'x', 5, 0], [22, 1, 5, 'x']): says(f'no question: {q}', q, 2)
for k, q in R.items():
    l = q(); says(f'{k}: one number more', l + [0], 2); says(f'{k}: one number less', l[:-1], 2); says(f'{k}: only the head', l[:6], 2)
    for i, v in ((4, 0), (4, 2), (4, 'x'), (4, -1), (5, -1), (5, 'x'), (5, 7)): says(f'{k}: place {i} is {v}', [*l[:i], v, *l[i + 1:]], 2)
    for i in (1, 2):
        if i > {2: 0, 3: 2, 4: 1, 6: 1, 7: 1, 8: 2, 9: 1, 10: 0, 11: 2, 12: 0}[k]:
            for v in (1, M, 'x'): says(f'{k}: place {i} without a meaning is {v}', [*l[:i], v, *l[i + 1:]], 2)
    p = 7 + (k == 11)
    for v in (2, -1, M, 'x'): says(f'{k}: the layer begins with {v}', [*l[:p], v, *l[p + 1:]], 2)
    for v in (0, 3, -1, M, 'x'): says(f'{k}: the layer has {v} lines', [*l[:p + 1], v, *l[p + 2:]], 2)
for v in (-1, 'x', 2, 0): says(f'a list that says it has {v} entries', [10, 0, 0, 1, 1, 0, 1, 1, 1, 1, v, 5], 2)
# {1 Every place that has a limit, a table or a list}
# Names and columns of any length, and more watersheds than W can be.
name('a name of any length', A, 'Hard' + ' ' * 2000 + 'Rock', 0, 0); name('a long name that is none', A, 'x' * 2000, M, 6); name('spaces only, many', A, ' ' * 2000, M, 4)
ok('1,001 marks and 1,001 values', [21, 1001, *range(1001), 1001, *(v for i in range(1001) for v in (1, i + 500))], *[M] * 501, *range(1001, 1501)); ok('1,001 values to write', [22, 1, -1, 1001, *range(1000), M], *(v for i in range(1000) for v in (1, i)), 1, -1)
ok('100,001 watersheds asked for', cells([(1, 5)], [1] * 100001), *[5, 0] * 100001); says('the last of 1,000 is not from 1 to W', cells([(1, 5)], [1] * 999 + [5]), 11); says('one in the middle is not', cells([(1, 5)], [1, 5, 1]), 11)
says('the last of the marks is M', [21, 3, 1, 2, M, 0], 11); says('the last value is the mark', [22, 1, 7, 3, 1, 2, 7], 14); says('the one in the middle is', [22, 1, 7, 3, 1, 7, 2], 14); says('the last value is no number', [22, 1, 7, 3, 1, 2, 'x'], 13); says('the last pair is no number', [21, 0, 2, 1, 5, 1, 'x'], 13); ok('the third mark', [21, 3, 1, 2, 3, 2, 1, 3, 1, 4], M, 4)
ok('beside M in a column', [22, 1, -9999, 3, M - 1, M + 1, M], 1, M - 1, 1, M + 1, 1, -9999); ok('beside M in reading', [21, 0, 3, 1, M - 1, 1, M + 1, 1, M], M - 1, M + 1, M)
# Signs that look like others, from all over Unicode, and names of no table or of a part of one.
for c in (0x85, 0xad, 0x5f0, 0x2000, 0x2003, 0x2007, 0x2009, 0x200b, 0x2010, 0x2011, 0x2012, 0x2013, 0x2014, 0x2015, 0x2028, 0x202f, 0x203f, 0x2212, 0x3000, 0xfe58, 0xfeff, 0xff0d, 0xff3f, 0x1f600, 45 + 256, 32 + 256, 32 + 65536): name(f'sign {c:x} between', A, 'hard' + chr(c) + 'rock', M, 6); name(f'sign {c:x} alone', A, chr(c), M, 6)
for t, a in ((A, 'hard roc\u212a'), (A, 'h\u0430rd rock'), (A, 'alluv\u0131um'), (A, 'alluv\u0130um'), (G, '\u017fafe'), (G, '\u0455afe'), (G, 'saf\u00e9'), (T, '\uff33AND'), (T, 's\u0430nd'), (T, 'clay \uff08heavy\uff09'), (D, 'we\u2113l drained')): name(f'a letter that looks alike, {a}', t, a, M, 6)
for t, l in ((A, ('hard', 'rock', 'none', 'unknown', 'na', '0', '1', 'alluvi', 'soft rock', 'laterite', 'sandstone')), (G, ('saline', 'semi', 'over', 'not', 'semicritical', 'over critical', 'assessed', 'unknown', 'hilly', '-9999')), (D, ('drained', 'well', 'poorly', 'excessively', 'moderately drained', 'somewhat poorly drained', 'very well drained', 'not drained')), (T, ('clay (light)', 'clay (', '(heavy)', 'loamy', 'silty', 'sandy', 'silty loam', 'loamy clay', 'silty sand', 'gravel', 'rocky'))):
    for n in l: name(f'{n} is no name in table {t}', t, n, M, 6)
for t in TABLES:
    for a in ('', ' ', 'No Data', '-no_data-', '\n'): name(f'missing in table {t}: {a!r}', t, a, M, 4)
    for a in ('nodata', 'no', 'data', 'no data no data', 'n o data', 'missing', 'null', 'M'): name(f'{a} in table {t}', t, a, M, 6)
for v in (5, 10, 100, -2, M - 1, M + 1, 2 ** 64): ok(f'landform {v}', [51, v], 6, M)
# Late fields of a long line, later lines, later entries, and both layers.
for j in (1, 2, 11, 12, 50, 99, 100):
    for v in (TOP + 1, -1, 'x'):
        l = [0] * 100; l[j - 1] = v; says(f'6: year {j} is {v}', share([(1, 1, *l)], [(1, 0)]), 13); says(f'11: year {j} is {v}', ever(list(range(2000, 2100)), [(1, 1, *l)]), 13)
    l = [M] * 100; l[j - 1] = 50; ok(f'6: only year {j} is known', share([(1, 100, *l)], [(1, 100)]), 5000, 0, 1, 100, 10000, 0); ok(f'11: only year {j} is known', ever(list(range(2000, 2100)), [(1, 7, *l)], 1, 2100), 50, 0, 1999 + j)
    says(f'11: year {j} is 1999', ever([1999 if i == j - 1 else 2000 + i for i in range(100)], None), 13); j < 100 and says(f'11: the last year is the one at {j}', ever([*range(2000, 2099), 1999 + j], None), 12)
for k, layers in FIELDS.items():
    for which, tops in zip(('one', 'two'), layers):
        if tops:
            for j, top in enumerate(tops): right = [0] * len(tops); wrong = [top + 1 if i == j else 0 for i in range(len(tops))]; says(f'{k}: {which} field {j} of the third line', R[k](**{which: [(1, *right), (2, *right), (3, *wrong), (4, *right)]}), 13)
            says(f'{k}: {which} key of the last line', R[k](**{which: [(1, *[0] * len(tops)), (0, *[0] * len(tops))]}), 13)
for k, most in ((7, 1000), (10, 1000), (12, 60)):
    says(f'{k}: the third list is too long', R[k](one=[(1, [0]), (2, M), (3, [0] * (most + 1)), (4, [0])]), 12); says(f'{k}: the last entry is no number', R[k](one=[(1, [0] * (most - 1) + ['x'])]), 13); says(f'{k}: the last key is 0', R[k](one=[(1, [0]), (0, [0])]), 13)
says('10: the last of 1,000 lengths', R[10](one=[(2, [0] * 999 + [10 ** 10 + 1])]), 13); says('fires of the third line', R[7](two=[(1, 1), (2, 1), (3, -1)]), 13)
# 101 years beside a layer that is absent.
says('6: 101 years, no layer', [6, 1, 0, 1, 1, 101, 1, 0, 1, 1, 1, 0], 12); says('6: 101 years, no layers', [6, 1, 0, 1, 1, 101, 1, 0, 0], 12); ok('6: 100 years, no layer', [6, 1, 0, 1, 1, 100, 1, 0, 1, 1, 1, 0], M, 1, 0, 100, M, 1); says('11: 101 years, no layer', ever(list(range(2000, 2101)), None), 12); ok('11: 100 years, no layer', ever(list(range(2000, 2100)), None), M, 1, M)
# Numbers that could be taken for another thing.
ok('keys above 100,000', cells([(100001, 5), (10 ** 30, 6), (2, 7)], [1, 2]), M, 2, 7, 0); ok('watersheds of another tehsil', up([(1, [100001, 10 ** 30, -10 ** 30, 1])]), 3, 0, *F); ok('beside M in a list', up([(1, [M - 1, M + 1])]), 2, 0, *F); s12('labels beside M', [M - 1, M + 1, -1, 4], 0, 0, 0, 0, 4)
ok('latest, 100 years back', ever([2000], [(1, 7, 9)], 1, 2100), 9, 0, 2000); ok('latest, years on both sides', ever([2100, 2000, 2050], [(1, 7, 9, 8, 6)], 1, 2099), 6, 0, 2050); ok('latest, all years after e', ever([2100, 2050], [(1, 7, 9, 8)], 1, 2049), 70000, 0, 0); ok('asked, others known', ever([2024, 2026], [(1, 7, 9, 8)], 0), 70000, 0, 0)
s8('t of 0 and values of 0, with', [0] * 11, 0, 10000, 95, 100, 100, t=0, c=100); s8('t of 0 and values of 0, below', [0] * 11, 1, 0, 0, 5, 0, t=0, c=100); s8('all low, below', [1] * 11, 1, 10000, 95, 100, 100, t=2, c=100); s8('the highest values', [10 ** 9] * 11, 0, 10000, 95, 100, TOP, t=10 ** 9, c=TOP)
# Each cell missing alone, by each reason, while all others are known: which figures it takes away. The lists hold the figures, the first is 0.
def alone(k, q, one, two, takes, block):
    """`takes[which][j]` are the figures that name field j of that layer. A figure is the place of its value in the answer."""
    base = lambda **c: q(**({'one': [(1, *one)], 'two': [(1, *two)]} | c)); known = {}
    for which, l in (('one', one), ('two', two)):
        for j in range(len(l)):
            blank = [M if i == j else v for i, v in enumerate(l)]; other = [v + 1 if i == j else v for i, v in enumerate(l)]
            for why, lines in ((4, [(1, *blank)]), (3, [(1, *l), (1, *other)]), (3, [(1, *l), (1, *blank)])):
                w = list(block)
                for f in takes[which][j]: w[f], w[f + 1] = M, why
                ok(f'{k}: {which} field {j} alone, reason {why}', base(**{which: lines}), *w)
        for why, lines in ((1, None), (2, []), (2, [(2, *l)])):
            w = list(block)
            for f in sorted({f for t in takes[which] for f in t}): w[f], w[f + 1] = M, why
            ok(f'{k}: {which} alone, reason {why}', base(**{which: lines}), *w)
alone('3 all', lambda **c: R[3](**c), (1, 2), (3, 4, 5, 6), {'one': [(0, 2)] * 2, 'two': [(0,)] * 3 + [(2,)]}, (15, 0, 1, 0)); alone('3 less', lambda **c: R[3](second=1, **c), (1, 2), (3, 4, 5, 6), {'one': [(0, 2)] * 2, 'two': [(0, 2)] * 3 + [()]}, (15, 0, 1, 0))
alone('4', lambda **c: R[4](part=50, **c), (1,), (4, 3), {'one': [(0,)], 'two': [(2, 6), (4,)]}, (1, 0, 4, 0, 3, 0, 2, 0))
alone('8', lambda **c: R[8](t=210000, **c), V, (100,), {'one': [(0, 2, 4, 6)] * 11, 'two': [(6,)]}, (1000, 0, 10, 0, 20, 0, 10, 0))
for why, lines in ((1, None), (2, []), (4, [(1, M, 2)]), (3, [(1, 1, 2), (1, 3, 2)])): ok(f'9: loss missing alone or both, {why}', loss([(1, 10, 10, 10)], lines), 10, 0, 3, 3, M, why, *((M, why) if why < 3 else (2000, 0)))
for why, lines in ((4, [(1, 1, M)]), (3, [(1, 1, 2), (1, 1, 3)])): ok(f'9: gain missing alone, {why}', loss([(1, 10, 10, 10)], lines), 10, 0, 3, 3, 1000, 0, M, why)
for j in range(3):
    for why, lines in ((4, [(1, *(M if i == j else 10 for i in range(3)))]), (3, [(1, 10, 10, 10), (1, *(11 if i == j else 10 for i in range(3)))])): ok(f'9: year {j} missing, strict, {why}', loss(lines, [(1, 1, 2)], 0), M, why, 2, 3, M, why, M, why); ok(f'9: year {j} missing, skip, {why}', loss(lines, [(1, 1, 2)]), 10, 0, 2, 3, 1000, 0, 2000, 0)
for why, lines in ((1, None), (2, []), (4, [(1, M, 10)]), (3, [(1, 100, 10), (1, 101, 10)])): ok(f'6: A missing, {why}', share(lines or [(1, 1, 1)], [(1, 50)])[:7] + layer(lines) + [1, 1, 1, 50], M, why, 1 if why > 2 else 0, 1, M, why)
for why, lines in ((1, None), (2, []), (4, [(1, M)]), (3, [(1, 50), (1, 51)])): ok(f'6: C missing, {why}', share([(1, 100, 10)], lines), 1000, 0, 1, 1, M, why)
# The first missing one of two with different reasons, in both orders.
d = lambda a, b: [(1, *a), (1, *b)]
ok('3: differ, then blank', worse(d((1, M), (2, M)), [(1, 1, 1, 1, 1)]), M, 3, M, 3); ok('3: blank, then differ', worse(d((M, 1), (M, 2)), [(1, 1, 1, 1, 1)]), M, 4, M, 4); ok('3: blank, then absent', worse([(1, 1, M)], None), M, 4, M, 4); ok('3: absent, then blank', worse(None, [(1, M, M, M, M)]), M, 1, M, 1)
ok('6: A blank, C absent', share([(1, M, 1)], None), M, 4, 1, 1, M, 4); ok('6: A absent, C blank', [6, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, M], M, 1, 0, 1, M, 1); ok('8: values differ, C absent', soil(None, None)[:7] + layer(d(V, [*V[:10], V[10] + 1])) + [0], *[M, 3] * 4); ok('8: values absent, C blank', soil(None, M), *[M, 1] * 4)
ok('9: year differs, then blank', loss(d((1, M, 1), (2, M, 1)), [(1, 1, 1)], 0), M, 3, 1, 3, M, 3, M, 3); ok('9: year blank, then differs', loss(d((M, 1, 1), (M, 2, 1)), [(1, 1, 1)], 0), M, 4, 1, 3, M, 4, M, 4); ok('12: no line for one, no labels for the other', ask(12, 0, 0, 3, [1, 2, 3], 0, [], [(2, []), (3, M)]), *[M, 2] * 5, *[M, 5] * 5, *[M, 4] * 5)

# {1 Numbers that other programs take for a mark, and long lists}  Here only M is one, wherever any number may stand.
SIGNS = [-1, -2, -99, -999, -9999, -99999, -32768, -2 ** 31, -2 ** 63, -3, 4, 9, 99, 127, 128, 255, 999, 9999, 32767, 65535, 2 ** 31 - 1, 2 ** 32 - 1, 2 ** 63 - 1, M - 1, M + 1, -M]
for v in SIGNS:
    ok(f'cell {v}', cells([(1, v)], 1), v, 0); ok(f'{v} and M differ', cells([(1, v), (1, M)], 1), M, 3); ok(f'landform {v}', [51, v], 6, M); ok(f'{v} is read', [21, 0, 2, 1, v, 1, 5], v, 5); ok(f'{v} is a mark', [21, 1, v, 3, 1, v, 1, 5, 0, v], M, 5, M)
    ok(f'{v} is written', [22, 0, 0, 2, v, M], 1, v, 0, 0); ok(f'{v} is written for M', [22, 1, v, 2, 5, M], 1, 5, 1, v); ok(f'{v} upstream', ask(7, 0, 0, 1, 1, 0, [], [(1, [v, 7, v])], [(1, 3)]), 2, 0, 3, 0); ok(f'{v} upstream alone', ask(7, 0, 0, 1, 1, 0, [], [(1, [v])], [(1, 3)]), 1, 0, 3, 0)
    ok(f'label {v}', ask(12, 0, 0, 1, 1, 0, [], [(1, [v, 0, v])]), 1, 0, 0, 0, 0, 0, 0, 0, 2, 0)
for n in (100_001, 1_000_001): says(f'a list of {n}, upstream', ask(7, 0, 0, 1, 1, 0, [], [(1, [5] * n)], [(1, 3)]), 12); ok(f'{n} values to write', [22, 0, 0, n, *[5] * n], *[1, 5] * n); ok(f'{n} values to read', [21, 0, n, *[1, 5] * n], *[5] * n); ok(f'{n} lines', cells([(1, 5)] * n, 1), 5, 0); ok(f'{n} lines in a second layer', ask(7, 0, 0, 1, 1, 0, [], [(1, [2])], [(1, 3)] * n), 1, 0, 3, 0)
for n in (100_001, 1_000_001): says(f'a list of {n} labels', ask(12, 0, 0, 1, 1, 0, [], [(1, [1] * n)]), 12); says(f'a list of {n} streams', ask(10, 0, 0, 1, 1, 0, [], [(1, [1] * n)]), 12); ok(f'a name of {n} signs', [5, 1, n, *[97] * n], M, 6); ok(f'{n} marks', [21, n, *[7] * n, 1, 1, 7], M)

# {1 What stands between words}
for c, name in ((' ', 'a blank'), ('\t', 'a tab'), ('\r', 'a return'), (' \t \r', 'several')): E.append((name, '51' + c + '7' + c, '0 6 -1000000000000'))
for c in '\x00\x0b\x0c\x1f,;.\xa0\u2003': E.append((f'sign {ord(c)} between', '51' + c + '7', '2'))

if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='report-indicators-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_bytes('\n'.join(l for _, l, _ in E).encode())
        subprocess.run([str(pathlib.Path(sys.argv[1]).resolve()), i, o], check=True, stdout=subprocess.DEVNULL); got = o.read_text().split('\n')
    if got.pop() != '' or len(got) != len(E): sys.exit('another number of lines')
    # None: the question has to be accepted, and its numbers are not looked at.
    bad = [(n, l[:200], w, g[:200]) for (n, l, w), g in zip(E, got) if g != w and not (w is None and g.startswith('0 '))]
    for n, l, w, g in bad[:int(os.environ.get('SHOW', 10))]: print(f'WRONG {n}: {l}\n  gives {g}\n  and not {w}')
    print(f'examples: {len(E)} questions, {len(bad)} wrong'); sys.exit(bool(bad))
