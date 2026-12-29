"""Worked examples: examples.py PROGRAM. Every answer was worked out by hand from the words of the rule. This is a test and no proof, and the only check that
finds a wrong reading that the definition and the second statement share. All lines go through the program in one file. EVERY=1 lists each that is wrong."""
import os, pathlib, subprocess, sys, tempfile
M = -10 ** 12; HA = 10 ** 8; TOP = 10 ** 14; BIG = 10 ** 18; KEY = 10 ** 9
E = []  # name, line, answer

SHAPE = {3: (0, -1), 4: (0, 10), 51: (1, 0), 52: (-1, -1), 6: (1, 4), 7: (2, 1), 8: (0, 0)}
def table(l, listed): return [0] if l is None else [1, len(l), *(n for x in l for n in ([x[0], len(x) - 1, *x[1:]] if listed else x))]
def ask(kind, args, one, two=None):
    """The words of a question. A table is None, or its lines, each a key and its fields."""
    f, g = SHAPE[kind]; return [kind, *args, *[0] * (4 - len(args)), *table(one, f < 0), *table(two, g < 0)]
def says(name, q, *want): E.append((name, ' '.join(map(str, q)), ' '.join(map(str, want))))
def ok(name, q, *want): says(name, q, 0, *want)
def known(*l): return [n for v in l for n in ((M, v[0]) if isinstance(v, tuple) else (v, 0))]  # (reason,) is a missing figure
NO_LAYER, NO_LINE, DIFFER, BLANK, NONE, NO_NUMBER = (1,), (2,), (3,), (4,), (5,), (7,)

# {1 Section 2}  A cell is asked for as a row of section 3 with one field.
def match(rows, records, F=1): return ask(3, [F], [[r] for r in rows], records)
def cells(name, l, rows, *states):
    """The rows' states and values alone: what stands behind the ten numbers of the matching."""
    q = match(rows, l); E.append((name, ' '.join(map(str, q)), ('cells', ' '.join(map(str, [n for s, v in states for n in [s, *known(v)]])))))
L = [[1, 50], [2, M], [3, 7], [3, 8], [4, 6], [4, 6]]
cells('2.1', L, [1, 2, 3, 4, 5], (0, 50), (0, BLANK), (0, DIFFER), (0, 6), (2, NO_LINE)); cells('2.2', L, [0, M], (7, NO_NUMBER), (7, NO_NUMBER)); cells('2.3', None, [M], (1, NO_LAYER))
cells('M differs from a known value', [[1, M], [1, 5]], [1], (0, DIFFER)); cells('a known value differs from M', [[1, 5], [1, M]], [1], (0, DIFFER)); cells('0 differs from M', [[1, 0], [1, M]], [1], (0, DIFFER))
cells('twice blank', [[1, M], [1, M]], [1], (0, BLANK)); cells('0 is known', [[1, 0]], [1], (0, 0)); cells('numbers beside M', [[1, M + 1], [2, M - 1]], [1, 2], (0, M + 1), (0, M - 1))
cells('no number before no line', [], [0, -1, M, 1], (7, NO_NUMBER), (7, NO_NUMBER), (7, NO_NUMBER), (2, NO_LINE)); cells('no layer before no number and no line', None, [0, 1], (1, NO_LAYER), (1, NO_LAYER))
for w, l in (('last', (5, 5, 6)), ('first', (6, 5, 5)), ('middle', (5, 6, 5))): cells(f'the {w} of three differs', [[1, l[0]], [2, 9], [1, l[1]], [1, l[2]]], [1], (0, DIFFER))
cells('differ before blank: a blank and two values', [[1, M], [1, 5], [1, 6]], [1], (0, DIFFER)); cells('sentinels of others are numbers', [[1, -1], [2, -9999], [3, 65535], [4, 255]], [1, 2, 3, 4], (0, -1), (0, -9999), (0, 65535), (0, 255))
cells('the largest key', [[KEY, 3]], [KEY, KEY - 1], (0, 3), (2, NO_LINE))

# {1 Section 3}
P = [[1, 50], [2, M], [3, 7], [3, 8], [9, 1]]; MIL = 10 ** 6
def s3(name, rows, records, head, *states): ok(name, match(rows, records), *head[:3], *known(head[3]), *head[4:6], *known(head[6]), head[7], *(n for s, v in states for n in [s, *known(v)]))
s3('3.1', [1, 2, 3, 4], P, (4, 0, 3, 750_000, 4, 3, 750_000, 1), (0, 50), (0, BLANK), (0, DIFFER), (2, NO_LINE)); s3('3.2', [1, 1, 4], P, (3, 0, 2, 666_667, 2, 1, 500_000, 3), (0, 50), (0, 50), (2, NO_LINE))
s3('3.3', [1, M, 0, -5], P, (4, 3, 1, 250_000, 1, 1, MIL, 3), (0, 50), *[(7, NO_NUMBER)] * 3); s3('3.4', [M], P, (1, 1, 0, 0, 0, 0, NONE, 4), (7, NO_NUMBER)); s3('3.5', [], P, (0, 0, 0, NONE, 0, 0, NONE, 4))
s3('3.6', [1, M], None, (2, 1, 0, NO_LAYER, 1, 0, NO_LAYER, 0), (1, NO_LAYER), (1, NO_LAYER)); s3('3.7', [1, M], [], (2, 1, 0, 0, 1, 0, 0, 0), (2, NO_LINE), (7, NO_NUMBER)); s3('3.8', [], None, (0, 0, 0, NO_LAYER, 0, 0, NO_LAYER, 0))
s3('a village not next to itself', [1, 4, 1], P, (3, 0, 2, 666_667, 2, 1, 500_000, 3), (0, 50), (2, NO_LINE), (0, 50)); s3('a third goes down', [1, 4, 5], P, (3, 0, 1, 333_333, 3, 1, 333_333, 3), (0, 50), (2, NO_LINE), (2, NO_LINE))
s3('an unused key twice', [1], [[9, 1], [9, 1], [8, 0]], (1, 0, 0, 0, 1, 0, 0, 2), (2, NO_LINE)); s3('no rows and an empty layer', [], [], (0, 0, 0, NONE, 0, 0, NONE, 0))
ok('three fields', match([3, 2], [[3, 1, M, 0], [3, 1, M, 5]], 3), 2, 0, 1, 500_000, 0, 2, 1, 500_000, 0, 0, 0, *known(1, BLANK, DIFFER), 2, *known(NO_LINE, NO_LINE, NO_LINE)); ok('no field', match([1, 2], [[1], [1]], 0), 2, 0, 1, 500_000, 0, 2, 1, 500_000, 0, 0, 0, 2)
ok('the largest number of fields', match([1], [[1, *range(1000)]], 1000), 1, 0, 1, MIL, 0, 1, 1, MIL, 0, 0, 0, *known(*range(1000))); s3('a half goes up', [1, *range(100, 227)], P, (128, 0, 1, 7813, 128, 1, 7813, 3), (0, 50), *[(2, NO_LINE)] * 127)  # 7812.5
s3('values at the ends', [1, 2], [[1, BIG], [2, -BIG]], (2, 0, 2, MIL, 2, 2, MIL, 0), (0, BIG), (0, -BIG))
ok('a row without a number and without fields', match([M], [], 0), 1, 1, 0, 0, 0, 0, 0, M, 5, 0, 7)
# A village has three lines and two rows, and what differs in one field says nothing of the other.
for j in range(3):
    l = [[1, 5, 6], [1, 5, 6], [1, 5, 6]]; l[j] = [1, 5, 7]; ok(f'line {j} differs in the second field', match([1, 2, 1], [*l, [2, M, 0]], 2), 3, 0, 3, MIL, 0, 2, 2, MIL, 0, 0, *(two := (0, 5, 0, M, 3)), 0, M, 4, 0, 0, *two)
    l = [[1, M, 6], [1, M, 6], [1, M, 6]]; l[j] = [1, 0, 6]; ok(f'line {j} differs from a blank in the first', match([1, 2, 1], [*l, [2, M, 0]], 2), 3, 0, 3, MIL, 0, 2, 2, MIL, 0, 0, *(two := (0, M, 3, 6, 0)), 0, M, 4, 0, 0, *two)

# {1 Section 4}
H = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]; HB = [1, M, *H[2:]]; H11 = [*H[:8], 11, 10]; HB11 = [1, M, *H11[2:]]
def s4(name, quiet, lines, want, count, v=1): ok(name, ask(4, [quiet], [[v]], lines), *known(*want), count)
s4('4.1', 0, [[1, *H]], (3, 7, 11, 15, 19, 10, 45, 55), 10); s4('4.1, quiet', 1, [[1, *H]], (3, 7, 11, 15, 19, 10, 45, 55), 10); s4('4.2', 0, [[1, *HB]], (BLANK, 7, 11, 15, 19, BLANK, 45, BLANK), 9); s4('4.3', 1, [[1, *HB]], (1, 7, 11, 15, 19, 8, 45, 53), 9)
s4('4.5', 1, [[1, *[M] * 10]], [0] * 8, 0); s4('4.5, quiet 0', 0, [[1, *[M] * 10]], [BLANK] * 8, 0); s4('4.7', 0, [[1, *HB], [1, *HB11]], (BLANK, 7, 11, 15, DIFFER, BLANK, DIFFER, BLANK), 8); s4('4.7, quiet', 1, [[1, *HB], [1, *HB11]], (1, 7, 11, 15, DIFFER, 8, DIFFER, DIFFER), 8)
for quiet in (0, 1):
    s4(f'4.4, quiet {quiet}', quiet, [[2, *H]], [NO_LINE] * 8, 0); s4(f'4.6, quiet {quiet}', quiet, [[1, *H], [1, *H11]], (3, 7, 11, 15, DIFFER, 10, DIFFER, DIFFER), 9)
    s4(f'4.8, quiet {quiet}', quiet, None, [NO_LAYER] * 8, 0); s4(f'4.9, quiet {quiet}', quiet, [[1, *[0] * 10]], [0] * 8, 10); s4(f'a count M beside another, quiet {quiet}', quiet, [[1, M, *H[1:]], [1, *H]], (DIFFER, 7, 11, 15, 19, DIFFER, 45, DIFFER), 9)
for j in range(10):
    l = [*H]; l[j] = M; g = [3, 7, 11, 15, 19, 10, 45, 55]; g[j // 2] = g[5 if j < 4 else 6] = g[7] = BLANK; s4(f'count {j} is blank', 0, [[1, *l]], g, 9)
    l = [0] * 10; l[j] = 1; g = [0] * 8; g[j // 2] = g[5 if j < 4 else 6] = g[7] = 1; s4(f'count {j} alone', 0, [[1, *l]], g, 10)
s4('differ in front of blank', 0, [[1, 1, M, *H[2:]], [1, 2, M, *H[2:]]], (DIFFER, 7, 11, 15, 19, DIFFER, 45, DIFFER), 8); s4('blank in front of differ', 0, [[1, M, 1, *H[2:]], [1, M, 2, *H[2:]]], (BLANK, 7, 11, 15, 19, BLANK, 45, BLANK), 8)
ok('two villages', ask(4, [0], [[2], [1], [KEY]], [[1, *H]]), *(known(*[NO_LINE] * 8) + [0]), *known(3, 7, 11, 15, 19, 10, 45, 55), 10, *(known(*[NO_LINE] * 8) + [0])); ok('no village', ask(4, [0], [], [[1, *H]])); s4('the largest counts', 0, [[1, *[10 ** 7] * 10]], (*[2 * 10 ** 7] * 5, 4 * 10 ** 7, 6 * 10 ** 7, 10 ** 8), 10)

# {1 Section 5, numbers}
N = 'N'; free = (0, 0)
def entry(v): return [0, 0] if v is M else [2, 0] if v == N else [1, v]
def column(lo, hi, entries): return ask(51, [*(free if lo is None else (1, lo)), *(free if hi is None else (1, hi))], None if entries is None else [entry(v) for v in entries])
def s5(name, lo, hi, entries, good, *want): ok(name, column(lo, hi, entries), good, 0, *want)
s5('5.1', 0, 10 ** 15, [0, 10 ** 15, 10 ** 15 + 1, -1, M, N], 0, 1, 1, 1, 1, 3); s5('5.2', 0, None, [0, BIG, M], 1, 1, 0, 0, 0, 0); s5('5.3', None, None, [], 1, 0, 0, 0, 0, 0); ok('5.4', column(0, 1, None), M, 1)
says('5.5', column(2, 1, [1]), 11); says('5.5, absent', column(2, 1, None), 11); s5('5.5, both 1', 1, 1, [1, 2], 0, 0, 0, 0, 1, 2); s5('5.9', None, None, [N], 0, 0, 1, 0, 0, 1)
ok('5.10', ask(51, [], [[1, M]]), 1, 0, 0, 0, 0, 0, 0); ok('-10^12 below a limit', ask(51, [1, 0], [[1, M]]), 0, 0, 0, 0, 1, 0, 1)
s5('M is not the first', 0, 1, [M, M, 5], 0, 2, 0, 0, 1, 3); s5('N is the first', 0, 1, [1, N, 5], 0, 0, 1, 0, 1, 2); s5('below is the first', 0, 1, [-1, N, 5], 0, 0, 1, 1, 1, 1); s5('only an upper limit', None, 3, [-BIG, 3, 4], 0, 0, 0, 0, 1, 3); s5('limits below 0', -5, -3, [-6, -5, -4, -3, -2], 0, 0, 0, 1, 1, 1)
s5('the limits at the ends', -BIG, BIG, [-BIG, BIG], 1, 0, 0, 0, 0, 0); s5('only missing', 0, 1, [M], 1, 1, 0, 0, 0, 0); s5('a lower limit that is -10^12', -10 ** 12 + 0, None, [-10 ** 12 - 1], 0, 0, 0, 1, 0, 1)

# {1 Section 5, names}
HML = ['HIGH', 'MEDIUM', 'LOW']
def text(t): return [0] if t is M else [1, *map(ord, t)]
def named(allowed, entries): return ask(52, [], [text(t) for t in allowed], None if entries is None else [text(t) for t in entries])
def sn(name, allowed, entries, good, *want): ok(name, named(allowed, entries), good, 0, *want)
sn('5.6', HML, ['high', ' High_', 'LOW', 'Very High', M, '', 'No-Data', 'none'], 0, 2, 0, 1, 3, 2, 4); sn('5.7', HML, ['High\u00a0'], 0, 0, 0, 0, 0, 1, 1); says('5.8', named(['high', 'HIGH'], []), 11); says('5.8, only signs that go', named(['--'], []), 11)
ok('absent', named(HML, None), M, 1); sn('no entries', HML, [], 1, 0, 0, 0, 0, 0, 0); sn('only missing names', HML, [M, ' ', '-_-', 'NO DATA', '\tno_\r\ndata\n'], 1, 0, 0, 0, 5, 0, 0)
for t in ('no', 'data', 'nodata', 'no data x', 'x no data', 'no  dat a', 'nodata ', 'n o data', 'no dat'): sn(f'{t!r} is other', ['a'], [t], 0, 0, 0, 1, 1)
for a, b, same in (('very high', 'Very--High', 1), ('very high', 'veryhigh', 0), ('VERY_high', ' very \t\n high ', 1), ('a b c', 'a b-c', 1), ('a bc', 'ab c', 0), ('ab', 'a', 0), ('a', 'ab', 0), ('a b', 'a', 0), ('x', 'X', 1), ('[', '{', 0), ('@', '`', 0), ('a\x0bb', 'a b', 0), ('a\x0cb', 'a b', 0), ('\u00c9', '\u00e9', 0), ('a\u2013b', 'a-b', 0), ('z', 'Z', 1), ('a', 'A', 1), ('no-data-1', 'NO DATA 1', 1)):
    sn(f'{a!r} and {b!r}', [a], [b], same, same, 0, 1 - same, 1 - same); sn(f'{b!r} and {a!r}', [b], [a], same, same, 0, 1 - same, 1 - same)
# Signs of all Unicode that look like k, s, i or a space, or fold to them, and full-width letters.
for c, plain in ((0x212a, 'k'), (0x17f, 's'), (0x130, 'i'), (0x131, 'i'), (0xa0, ' '), (0x2002, ' '), (0x200b, ' '), (0x3000, ' '), (0x85, ' '), (0x2010, '-'), (0x2011, '-'), (0x2212, '-'), (0xff0d, '-'), (0xff3f, '_'), (0x2028, '\n'), (0x43a, 'k'), (0xff21, 'a'), (0x410, 'a'), (0x1f, ' '), (0x7f, ' ')):
    sn(f'U+{c:04X} is not {plain!r}', [f'x{plain}y'], [f'x{chr(c)}y'], 0, 0, 0, 1, 1)
sn('the numbers in the order of the list', ['b', 'a', 'c'], ['c', 'a', 'c', 'c', 'a', 'b'], 1, 1, 2, 3, 0, 0, 0); sn('100 names', [f'n{i}' for i in range(100)], ['n99', 'n0', 'N0'], 1, 2, *[0] * 98, 1, 0, 0, 0); says('101 names', named([f'n{i}' for i in range(101)], []), 11); says('no names', named([], []), 11)
sn('a text of 1,000 signs', ['a' + ' ' * 999], ['a' + '-' * 999], 1, 1, 0, 0, 0); says('of 1,001', named(['a'], ['a' + '-' * 1000]), 12); says('1,001 spaces as an entry', named(['a'], [' ' * 1001]), 12)

# {1 Section 6}
R = [[1, 10, 200_000, 100, 1], [2, 20, 600_000, 300, 3], [3, M, 900_000, M, M], [4, 5, M, 0, 2]]; ONCE, EACH, STRICT, SKIP, EQUAL, PEOPLE = 0, 1, 0, 1, 0, 1
def s6(name, rows, args, *groups):
    q = ask(6, list(args), [list(r) for r in rows], R if len(groups) and groups[0] != 'none' else None); groups = [g for g in groups if g != 'none']
    ok(name, q, *(n for g, r, n_, m, a, ka, x, kx, *c in groups for n in [g, r, n_, m, *known(a), ka, *known(x), kx, *c]))
T6 = [(1, 7), (3, 7), (8, 7)]
for once in (ONCE, EACH):
    for gaps in (STRICT, SKIP):
        s6(f'6.1 equal, {once} {gaps}', [(1, 7), (2, 7)], (once, gaps, EQUAL), (7, 2, 2, 2, 30, 2, 400_000, 2, 1, 0, 1, 0)); s6(f'6.1 people, {once} {gaps}', [(1, 7), (2, 7)], (once, gaps, PEOPLE), (7, 2, 2, 2, 30, 2, 500_000, 2, 1, 0, 1, 0))
s6('6.2 once', [(1, 7), (1, 7), (2, 7)], (ONCE, SKIP, EQUAL), (7, 3, 2, 2, 30, 2, 400_000, 2, 1, 0, 1, 0)); s6('6.2 each', [(1, 7), (1, 7), (2, 7)], (EACH, SKIP, EQUAL), (7, 3, 3, 3, 40, 3, 333_333, 3, 2, 0, 1, 0)); s6('6.3', T6, (ONCE, SKIP, EQUAL), (7, 3, 3, 2, 10, 1, 550_000, 2, 1, 0, 0, 2))
s6('6.4', T6, (ONCE, STRICT, EQUAL), (7, 3, 3, 2, BLANK, 1, NO_LINE, 2, 1, 0, 0, 2)); s6('6.4 people', T6, (ONCE, STRICT, PEOPLE), (7, 3, 3, 2, BLANK, 1, BLANK, 1, 1, 0, 0, 2)); s6('6.5', [(4, 7)], (ONCE, SKIP, EQUAL), (7, 1, 1, 1, 5, 1, BLANK, 0, 0, 1, 0, 0)); s6('6.5 people', [(4, 7)], (ONCE, SKIP, PEOPLE), (7, 1, 1, 1, 5, 1, BLANK, 0, 0, 1, 0, 0))
s6('6.6', [(M, 7), (0, 7), (1, 7)], (ONCE, SKIP, EQUAL), (7, 3, 3, 1, 10, 1, 200_000, 1, 1, 0, 0, 2)); s6('6.8', [(1, 7)], (ONCE, SKIP, EQUAL), 'none', (7, 1, 1, 0, NO_LAYER, 0, NO_LAYER, 0, 0, 0, 0, 1))
one, two = (1, 1, 1, 10, 1, 200_000, 1, 1, 0, 0, 0), (1, 1, 1, 20, 1, 600_000, 1, 0, 0, 1, 0)
s6('6.7', [(1, M), (1, 9), (2, 7)], (ONCE, SKIP, EQUAL), (7, *two), (9, *one), (M, *one)); ok('6.9', ask(6, [ONCE, SKIP, PEOPLE], [[5, 7]], [[5, 1, 500_000, 0, 1]]), 7, 1, 1, 1, 1, 0, 1, M, 5, 1, 1, 0, 0, 0)
ok('6.9, strict and equal', ask(6, [ONCE, STRICT, EQUAL], [[5, 7]], [[5, 1, 500_000, 0, 1]]), 7, 1, 1, 1, 1, 0, 1, 500_000, 0, 1, 1, 0, 0, 0); ok('no rows', ask(6, [ONCE, SKIP, EQUAL], [], R)); ok('no rows and no layer', ask(6, [ONCE, SKIP, EQUAL], []))
ok('weights of 0 and a gap, strict', ask(6, [ONCE, STRICT, PEOPLE], [[5, 7], [6, 7]], [[5, 1, 500_000, 0, 1]]), 7, 2, 2, 1, M, 2, 1, M, 2, 1, 1, 0, 0, 1); ok('weights of 0 and a gap, skip', ask(6, [ONCE, SKIP, PEOPLE], [[5, 7], [6, 7]], [[5, 1, 500_000, 0, 1]]), 7, 2, 2, 1, 1, 0, 1, M, 5, 1, 1, 0, 0, 1)
ok('a place without people counts nothing', ask(6, [ONCE, SKIP, PEOPLE], [[5, 7], [6, 7]], [[5, 1, 500_000, 0, 1], [6, 1, 3, 1, 1]]), 7, 2, 2, 2, 2, 0, 2, 3, 0, 2, 2, 0, 0, 0); s6('a village twice, not side by side', [(1, 7), (2, 7), (1, 7)], (ONCE, SKIP, EQUAL), (7, 3, 2, 2, 30, 2, 400_000, 2, 1, 0, 1, 0))
s6('once looks at the group', [(1, 7), (1, 9), (1, 7)], (ONCE, SKIP, EQUAL), (7, 2, 1, 1, 10, 1, 200_000, 1, 1, 0, 0, 0), (9, *one)); s6('0 twice stays twice', [(0, 7), (0, 7)], (ONCE, SKIP, EQUAL), (7, 2, 2, 0, NO_NUMBER, 0, NO_NUMBER, 0, 0, 0, 0, 2))
s6('the first gap: no number', [(M, 7), (8, 7)], (ONCE, SKIP, EQUAL), (7, 2, 2, 0, NO_NUMBER, 0, NO_NUMBER, 0, 0, 0, 0, 2)); s6('the first gap: no line', [(8, 7), (M, 7)], (ONCE, SKIP, EQUAL), (7, 2, 2, 0, NO_LINE, 0, NO_LINE, 0, 0, 0, 0, 2)); s6('groups in their order', [(2, KEY), (2, 10), (2, 9), (2, M), (2, 1)], (ONCE, SKIP, EQUAL), *((g, *two) for g in (1, 9, 10, KEY, M)))
ok('a half goes up in a mean', ask(6, [EACH, SKIP, EQUAL], [[1, 7], [2, 7]], [[1, 0, 1, 1, 1], [2, 0, 2, 1, 2]]), 7, 2, 2, 2, 0, 0, 2, 2, 0, 2, 1, 1, 0, 0); ok('x before p', ask(6, [ONCE, STRICT, PEOPLE], [[1, 7]], [[1, 0, M, 1, 1], [1, 0, M, 2, 1]]), 7, 1, 1, 1, 0, 0, 1, M, 4, 0, 1, 0, 0, 0)
ok('p differs', ask(6, [ONCE, STRICT, PEOPLE], [[1, 7]], [[1, 0, 5, 1, 1], [1, 0, 5, 2, 2]]), 7, 1, 1, 1, 0, 0, 1, M, 3, 0, 0, 0, 0, 1); ok('a group far away', ask(6, [ONCE, SKIP, EQUAL], [[-KEY, KEY]], []), KEY, 1, 1, 0, M, 7, 0, M, 7, 0, 0, 0, 0, 1)

# Village 1 has all four numbers, and village 5 lacks one of them, as a blank or by two lines that differ. A place counts for a figure with all that the
# figure names, or not at all: without an index its people are in no divisor.
ok('people of a place without an index', ask(6, [ONCE, SKIP, PEOPLE], [[1, 7], [5, 7]], [[1, 10, 200_000, 100, 1], [5, 20, M, 300, 1]]), 7, 2, 2, 2, 30, 0, 2, 200_000, 0, 1, 2, 0, 0, 0)
for j, field in enumerate(('animals', 'an index', 'people', 'a class')):
    for why, l in ((4, [[5, *[M if i == j else v for i, v in enumerate((20, 600_000, 300, 3))]]]), (3, [[5, 20, 600_000, 300, 3], [5, *[v - 1 if i == j else v for i, v in enumerate((20, 600_000, 300, 3))]]])):
        for gaps in (STRICT, SKIP):
            for weigh in (EQUAL, PEOPLE):
                herd = (30, 0, 2) if j != 0 else (10, 0, 1) if gaps == SKIP else (M, why, 1); mean = (400_000 if weigh == EQUAL else 500_000, 0, 2) if j not in ((1,) if weigh == EQUAL else (1, 2)) else (200_000, 0, 1) if gaps == SKIP else (M, why, 1)
                ok(f'a place without {field}, reason {why}, gaps {gaps}, weigh {weigh}', ask(6, [ONCE, gaps, weigh], [[1, 7], [5, 7]], [[1, 10, 200_000, 100, 1], *l]), 7, 2, 2, 2, *herd, *mean, *((1, 0, 1, 0) if j != 3 else (1, 0, 0, 1)))

# {1 Section 7}
OWN, SHAPED, BY_EACH, COLUMN = 0, 1, 2, 3
def ha(v): return v if v is M else round(v * HA)
def s7(name, from_, areas, labels, *want, W=None, least=400): ok(name, ask(7, [W or len(want), from_, ha(least)], None if areas is None else [[k, ha(a), ha(b)] for k, a, b in areas], labels), *(n for a, p, s in want for n in known(ha(a) if a != tuple(a if isinstance(a, tuple) else ()) else a, p, s)))
A7 = [(1, 500, 480), (2, M, 450), (3, 400, 401)]; B7 = [[1, 0], [2, 1], [3, 2], [4, 3]]; gone = (NO_LINE,) * 3
s7('7.1', BY_EACH, A7, B7, (500, 1, 1), (450, 1, 0), (400, 0, 0), gone); s7('7.2', COLUMN, A7, B7, (500, 1, 1), (BLANK,) * 3, (400, 0, 0), gone); s7('7.3', SHAPED, A7, B7, (480, 1, 1), (450, 1, 0), (401, 0, 0), gone); s7('own', OWN, A7, B7, (500, 1, 1), (BLANK,) * 3, (400, 0, 0), gone)
s7('7.4', COLUMN, [(1, M, 480), (2, M, 450), (3, M, 401)], B7, (480, 1, 1), (450, 1, 0), (401, 0, 0), gone); s7('7.5', OWN, [(1, 400 + 1 / HA, M)], [[1, 3]], (400 + 1 / HA, 1, 1)); s7('7.6', OWN, [(1, 300, M), (2, 500, M)], None, (300, 0, 0), (500, NO_LAYER, NO_LAYER)); s7('7.7', OWN, [(1, 500, M)], [[1, M]], (500, BLANK, BLANK))
for f in (BY_EACH, COLUMN): s7(f'7.8, {f}', f, [(1, 500, 480), (1, 600, 480)], [[1, 2]], (480, 0, 0))
s7('7.9', OWN, [(1, 400, M)], [[1, 3]], (400, 0, 0)); s7('a small one without a label', SHAPED, [(1, M, 0)], [[1, M]], (0, 0, 0)); s7('both missing: the reason of shape', BY_EACH, [(1, M, 5), (1, M, 6)], B7, (DIFFER,) * 3); s7('no areas', BY_EACH, None, B7, (NO_LAYER,) * 3); s7('own is missing and shape is not looked at', OWN, [(1, M, 480)], B7, (BLANK,) * 3)
s7('shape is missing and own is not looked at', SHAPED, [(1, 480, M)], B7, (BLANK,) * 3); s7('own is known above W only', COLUMN, [(1, M, 480), (2, 500, 1)], B7, (480, 1, 1)); s7('own is known in the last', COLUMN, [(1, M, 480), (2, 500, 1)], B7, (BLANK,) * 3, (500, 1, 0)); s7('the terrain has no line', OWN, [(1, 500, 1)], [], (500, NO_LINE, NO_LINE)); s7('labels differ', OWN, [(1, 500, 1)], [[1, 0], [1, 3]], (500, DIFFER, DIFFER))
s7('label 2 on a large one', OWN, [(1, 500, 1)], [[1, 2]], (500, 0, 0)); s7('a limit of 0', OWN, [(1, 1, 1), (2, 0, 1)], B7, (1, 1, 1), (0, 0, 0), least=0); s7('a known own of 0', COLUMN, [(1, 0, 480), (2, M, 450)], B7, (0, 0, 0), (BLANK,) * 3)
ok('the highest limit and area', ask(7, [1, OWN, TOP], [[1, TOP, TOP]], [[1, 0]]), TOP, 0, 0, 0, 0, 0)
# Watershed 2 has all three numbers, and watershed 1 lacks one, in each way that a cell can be missing.
for f in (OWN, SHAPED, BY_EACH, COLUMN):
    for why, own, shape in ((BLANK, [(1, M, 480)], [(1, 500, M)]), (DIFFER, [(1, 500, 480), (1, 501, 480)], [(1, 500, 480), (1, 500, 481)])):
        s7(f'without own, reason {why[0]}, from {f}', f, [*own, (2, 500, 480)], [[1, 3], [2, 3]], (why,) * 3 if f in (OWN, COLUMN) else (480, 1, 1), (480 if f == SHAPED else 500, 1, 1)); s7(f'without shape, reason {why[0]}, from {f}', f, [*shape, (2, 500, 480)], [[1, 3], [2, 3]], (why,) * 3 if f == SHAPED else (500, 1, 1), (480 if f == SHAPED else 500, 1, 1))
    for why, l in ((BLANK, [[1, M]]), (DIFFER, [[1, 3], [1, 1]]), (NO_LINE, [])): v = 480 if f == SHAPED else 500; s7(f'without a label, reason {why[0]}, from {f}', f, [(1, 500, 480), (2, 500, 480)], [*l, [2, 3]], (v, why, why), (v, 1, 1))

# {1 Section 8}
def s8(name, gaps, l, low, high, mean, k, n): ok(name, ask(8, [gaps], None if l is None else [[h] for h in l]), *known(low, high, mean), k, n)
G = [70_025, 70_075, M, 71_050]
s8('8.1', SKIP, G, 700_250, 710_500, 703_833, 3, 4); s8('8.1 strict', STRICT, G, BLANK, BLANK, BLANK, 3, 4); s8('8.2', SKIP, [], NONE, NONE, NONE, 0, 0); s8('8.2 strict', STRICT, [], NONE, NONE, NONE, 0, 0); s8('8.3', SKIP, [M, M], BLANK, BLANK, BLANK, 0, 2); s8('8.4', SKIP, [-5, 4], -50, 40, -5, 2, 2)
s8('8.5', SKIP, [0] * 19 + [1], 0, 10, 1, 20, 20); s8('8.5 below 0', SKIP, [-1] + [0] * 19, -10, 0, 0, 20, 20); s8('8.6', SKIP, None, NO_LAYER, NO_LAYER, NO_LAYER, 0, 0); s8('8.6 strict', STRICT, None, NO_LAYER, NO_LAYER, NO_LAYER, 0, 0)
s8('one pixel', STRICT, [0], 0, 0, 0, 1, 1); s8('all below 0', STRICT, [-3, -2, -7], -70, -20, -40, 3, 3); s8('the ends', STRICT, [-100_000, 1_000_000], -10 ** 6, 10 ** 7, 4_500_000, 2, 2); s8('the lowest in the middle', STRICT, [5, 1, 9, 4], 10, 90, 48, 4, 4); s8('only the last is known', SKIP, [M, M, 7], 70, 70, 70, 1, 3)
for j, want in enumerate(((10, 90, 47), (40, 90, 60), (10, 50, 33), (10, 90, 50))): l = [5, 1, 9, 4]; l[j] = M; s8(f'pixel {j} is missing', SKIP, l, *want, 3, 4); s8(f'pixel {j} is missing, strict', STRICT, l, BLANK, BLANK, BLANK, 3, 4)

# {1 Section 9}  Each limit is taken, and one more or less is refused, in each place that has it.
AREA = lambda a, b=1, from_=OWN, least=5: ask(7, [1, from_, least], [[1, a, b]], [[1, 0]])
ok('an area of 10^14', AREA(TOP), TOP, 0, 1, 0, 1, 0); says('10^14 + 1', AREA(TOP + 1), 13); says('an area of -1', AREA(-1), 13); says('own above, from shape', AREA(TOP + 1, 5, SHAPED), 13); says('shape above, from own', AREA(5, TOP + 1), 13); says('least -1 and an area of -1', AREA(-1, 1, OWN, -1), 11)
says('a count of -1 for another village', ask(4, [0], [[1]], [[1, *H], [2, *H[:9], -1]]), 13); says('people of -1 with equal', ask(6, [0, 0, EQUAL], [[1, 7]], [[1, 1, 1, -1, 1]]), 13); says('a group 0', ask(6, [0, 0, 0], [[1, 0]], R), 13); s6('a village 0', [(0, 7)], (0, 0, 0), (7, 1, 1, 0, NO_NUMBER, 0, NO_NUMBER, 0, 0, 0, 0, 1))
says('gaps none', ask(8, ['none'], []), 11); says('W 0', ask(7, [0, 0, 0], [], []), 11); says('hi 10^18 + 1', column(None, BIG + 1, []), 11); says('an entry of 10^18 + 1', column(None, None, [BIG + 1]), 13); says('lo above hi and an entry out of range', column(2, 1, [BIG + 1]), 11); says('an allowed name of 1,001 spaces', named([' ' * 1001], []), 11); says('of 1,001 letters', named(['a' * 1001], []), 12)
for key in (0, -1, M, KEY + 1):
    says(f'a key {key} in section 3', match([1], [[1, 5], [key, 5]]), 13); says(f'a key {key} in section 4', ask(4, [0], [[1]], [[key, *H]]), 13); says(f'a key {key} in section 6', ask(6, [0, 0, 0], [], [[key, 1, 1, 1, 1]]), 13)
    says(f'a key {key} in the areas', ask(7, [1, 0, 0], [[key, 1, 1]]), 13); says(f'a key {key} in the terrain', ask(7, [1, 0, 0], None, [[key, 1]]), 13); says(f'village {key} is asked for', ask(4, [0], [[1], [key]], None), 11)
def edges(what, q, low, high, blank=True, below=True):
    """The place is filled by [q]: both ends and M are taken, and one more is refused."""
    for v in (low, high, *([M] if blank else [])): E.append((f'{what} {v}', ' '.join(map(str, q(v))), ('taken',)))
    for v in (low - 1, high + 1, *([M - 1] if low > M else []), 2.5, 'x'): says(f'{what} {v}', q(v), 13)
edges('a row', lambda v: match([1, v], P), -KEY, KEY); edges('a row of a group', lambda v: ask(6, [0, 0, 0], [[1, 1], [v, 1]], R), -KEY, KEY); edges('a group', lambda v: ask(6, [0, 0, 0], [[1, 1], [1, v]], R), 1, KEY)
for j in range(3): edges(f'field {j} of a record', lambda v: match([1], [[1, 1, 1, 1], [2, *[5] * j, v, *[5] * (2 - j)]], 3), -BIG, BIG)
for j in range(10): edges(f'count {j}', lambda v: ask(4, [0], [[1]], [[1, *H], [3, *[5] * j, v, *[5] * (9 - j)]]), 0, 10 ** 7)
for j, name, low, high in ((1, 'a', 0, 10 ** 8), (2, 'x', 0, 10 ** 6), (3, 'p', 0, 10 ** 8), (4, 'c', 1, 3)): edges(name, lambda v: ask(6, [0, 0, 0], [[1, 1]], [R[0], [9, *[1] * (j - 1), v, *[1] * (4 - j)]]), low, high)
edges('own', lambda v: ask(7, [1, 1, 5], [[1, 5, 5], [7, v, 5]]), 0, TOP); edges('shape', lambda v: ask(7, [1, 0, 5], [[1, 5, 5], [7, 5, v]]), 0, TOP); edges('a label', lambda v: ask(7, [1, 0, 5], None, [[1, 1], [7, v]]), 0, 3); edges('a height', lambda v: ask(8, [0], [[1], [v]]), -100_000, 1_000_000)
for v in (-BIG, BIG): E.append((f'an entry {v}', ' '.join(map(str, column(None, None, [v]))), ('taken',)))
for v in (-BIG - 1, 1.5, '1,200'): says(f'an entry {v}', ask(51, [], [[1, 1], [1, v]]), 13)
def arguments(what, q, taken, refused):
    for v in taken: E.append((f'{what} {v}', ' '.join(map(str, q(v))), ('taken',)))
    for v in refused: says(f'{what} {v}', q(v), 11)
arguments('F', lambda v: match([1], [], v), (0, 1000), (-1, 1001, M, 'x')); arguments('quiet', lambda v: ask(4, [v], []), (0, 1), (-1, 2, 'x')); arguments('a village', lambda v: ask(4, [0], [[v]]), (1, KEY), (0, KEY + 1, M, 'x', 1.5))
for j in range(3): arguments(f'choice {j} of section 6', lambda v: ask(6, [*[0] * j, v, *[0] * (2 - j)], []), (0, 1), (-1, 2, M, 'x'))
arguments('W', lambda v: ask(7, [v, 0, 0], []), (1, 100_000), (0, 100_001, -1, 'x')); arguments('from', lambda v: ask(7, [1, v, 0], []), (0, 3), (-1, 4, 'x')); arguments('least', lambda v: ask(7, [1, 0, v], []), (0, TOP), (-1, TOP + 1, 'x', 0.5)); arguments('gaps', lambda v: ask(8, [v], []), (0, 1), (-1, 2, M, 'x'))
arguments('lo', lambda v: ask(51, [1, v], []), (-BIG, BIG), (-BIG - 1, BIG + 1, 'x')); arguments('hi', lambda v: ask(51, [0, 0, 1, v], []), (-BIG, BIG), (-BIG - 1, BIG + 1, 'x')); arguments('is there a lo', lambda v: ask(51, [v, 0], []), (0, 1), (2, -1, 'x')); arguments('no lo, and a number', lambda v: ask(51, [0, v], []), (0,), (1, M)); arguments('no hi, and a number', lambda v: ask(51, [0, 0, 0, v], []), (0,), (1, M))
arguments('a sign of an allowed name', lambda v: ask(52, [], [[1, 97, v]], []), (0, 1_114_111, -5, 10 ** 30), ('x', 1.5)); says('a sign of an entry', ask(52, [], [text('a')], [[1, 97, 'x']]), 13)
says('an allowed name that is M', named(['a', M], []), 11); says('an allowed name that is no data', named(['a', 'No_Data'], []), 11); says('an empty allowed name', named([''], []), 11); says('the first and the last name are equal', named(['a b', 'c', 'A-B'], []), 11)
says('a line of section 3 with a field less', match([1], [[1, 5, 5], [2, 5]], 2), 12); says('with a field more', match([1], [[1, 5, 5], [2, 5, 5, 5]], 2), 12); says('F 0 and a field', match([1], [[1, 5]], 0), 12)
# Two reasons in one question: each pair of neighbours, for each section that has both.
says('argument before size, 3', match([1], [[1, 5]], 1001), 11); says('size before range, 3', match([KEY + 1], [[0, 5, 5]], 1), 12); says('argument before range, 3', match([KEY + 1], [[1]], -1), 11); says('argument before range, 4', ask(4, [2], [[1]], [[0, *H]]), 11); says('argument before range, 6', ask(6, [0, 0, 2], [[1, 0]], R), 11)
says('argument before size, 52', named(['a', 'a'], ['b' * 1001]), 11); says('size before range, 52', ask(52, [], [text('a')], [[1, 'x', *[97] * 1000]]), 12); says('argument before range, 7', ask(7, [1, 9, 0], [[0, -1, 1]]), 11); says('argument before range, 8', ask(8, [2], [[KEY]]), 11); says('a village that is asked for before a key', ask(4, [0], [[0]], [[0, *H]]), 11)

# One table absent, and the fault in the other, both ways round.
says('no areas, a wrong label', ask(7, [1, 0, 0], None, [[1, 4]]), 13); says('no terrain, a wrong area', ask(7, [1, 0, 0], [[1, -1, 1]]), 13); says('no records, a wrong row', match([KEY + 1], None), 13); says('no records, a wrong group', ask(6, [0, 0, 0], [[1, 0]]), 13); says('no column, a name twice', named(['a', 'a'], None), 11); says('no column, a long name', named(['a' * 1001], None), 12)

# {1 Numbers that other programs take for a mark, and long lists}  Here only M is one.
SIGNS = [-1, -2, -99, -999, -9999, -32768, -2 ** 31, -2 ** 59, 99, 127, 128, 255, 999, 9999, 32767, 65535, 2 ** 31 - 1, 2 ** 32 - 1, 2 ** 59, M - 1, M + 1, -M]
for v in SIGNS:
    cells(f'cell {v}', [[1, v]], [1], (0, v)); cells(f'{v} and M differ', [[1, v], [1, M]], [1], (0, DIFFER)); s5(f'entry {v}', None, None, [v], 1, 0, 0, 0, 0, 0); s5(f'the limits are {v}', v, v, [v, v - 1, v + 1], 0, 0, 0, 1, 1, 2)
    if -100_000 <= v <= 1_000_000: s8(f'height {v}', STRICT, [v], 10 * v, 10 * v, 10 * v, 1, 1)
for v in (99, 999, 9999, 65535): ok(f'village {v}', ask(4, [0], [[v]], [[v, *H]]), *known(3, 7, 11, 15, 19, 10, 45, 55), 10); ok(f'group {v}', ask(6, [0, 0, 0], [[v, v]], [[v, v, v, v, 1]]), v, 1, 1, 1, v, 0, 1, v, 0, 1, 1, 0, 0, 0)
# {2 No number, name or length is special}  Texts that other programs take for a missing one are names like others. Numbers of villages and groups that
# could be marks are those of a village and a group. A gap, a difference or a first wrong entry can be far behind, and a half can have any divisor.
for t in ('NA', 'N/A', 'n.a.', 'NaN', 'null', 'none', 'nil', 'unknown', 'missing', 'M', '0', '999', '9999', 'data', 'nodata', 'no_dat', 'no data.', '?', '*', '.'):
    sn(f'the entry {t}', ['a'], [t], 0, 0, 0, 1, 1); sn(f'the allowed name {t}', [t], [t, M, t], 1, 2, 1, 0, 0)
for v in (9, 99, 127, 255, 999, 9999, 32767, 65535, 99_999, 999_999, 1_000_000, 9_999_999, 99_999_999, 999_999_999, KEY):
    ok(f'once: village {v} twice', ask(6, [ONCE, SKIP, EQUAL], [[v, 7], [v, 7]], [[v, 10, 5, 1, 1]]), 7, 2, 1, 1, 10, 0, 1, 5, 0, 1, 1, 0, 0, 0); ok(f'each: village {v} twice', ask(6, [EACH, SKIP, EQUAL], [[v, 7], [v, 7]], [[v, 10, 5, 1, 1]]), 7, 2, 2, 2, 20, 0, 2, 5, 0, 2, 2, 0, 0, 0)
    ok(f'two rows of village {v}', match([v, v], [[v, 5], [v, 5]]), 2, 0, 2, MIL, 0, 1, 1, MIL, 0, 0, 0, 5, 0, 0, 5, 0); ok(f'village {v} in no row', match([1], [[v, 5], [v, 5]]), 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, M, 2); ok(f'group {v} beside others', ask(6, [ONCE, SKIP, EQUAL], [[2, M], [2, v], [2, 1]], R[:2]), *(n for g in (1, v, M) for n in (g, 1, 1, 1, 20, 0, 1, 600_000, 0, 1, 0, 0, 1, 0)))
ok('each: a stated area of 0 is known', ask(7, [1, BY_EACH, 10], [[1, 0, 500]], [[1, 0]]), 0, 0, 0, 0, 0, 0)
for f, a in ((OWN, 0), (SHAPED, 500), (BY_EACH, 0), (COLUMN, 0)): ok(f'an own area of 0, from {f}', ask(7, [1, f, 10], [[1, 0, 500]], [[1, 0]]), *known(a, *(1, 1) if a else (0, 0))); ok(f'an outline of 0, from {f}', ask(7, [1, f, 10], [[1, 500, 0]], [[1, 0]]), *known(500 - a, *(1, 1) if a == 0 else (0, 0)))
ok('zeros are known in each field of a group', ask(6, [ONCE, SKIP, EQUAL], [[1, 7], [5, 7]], [R[0], [5, 0, 0, 0, 1]]), 7, 2, 2, 2, 10, 0, 2, 100_000, 0, 2, 2, 0, 0, 0); ok('an index of 0 counts by its people', ask(6, [ONCE, SKIP, PEOPLE], [[1, 7], [5, 7]], [R[0], [5, 0, 0, 300, 1]]), 7, 2, 2, 2, 10, 0, 2, 50_000, 0, 2, 2, 0, 0, 0)
for n in (11, 101, 1001, 20_001):
    for i in (0, n - 1):
        l = [M] * n; l[i] = 5; s8(f'one of {n} is known, place {i}', SKIP, l, 50, 50, 50, 1, n); l = [5] * n; l[i] = M; s8(f'one of {n} is missing, place {i}', STRICT, l, BLANK, BLANK, BLANK, n - 1, n); s8(f'one of {n} is missing and passed over, place {i}', SKIP, l, 50, 50, 50, n - 1, n)
        rows = [[8, 7]] * n; rows[i] = [1, 7]; ok(f'one of {n} places has a record, place {i}', ask(6, [EACH, SKIP, PEOPLE], rows, R), 7, n, n, 1, 10, 0, 1, 200_000, 0, 1, 1, 0, 0, n - 1)
        rows = [[1, 7]] * n; rows[i] = [8, 7]; ok(f'one of {n} places has none, place {i}', ask(6, [EACH, STRICT, PEOPLE], rows, R), 7, n, n, n - 1, M, 2, n - 1, M, 2, n - 1, n - 1, 0, 0, 1)
        lines = [[1, 5]] * n; lines[i] = [1, 6]; ok(f'line {i} of {n} differs', match([1], lines), 1, 0, 1, MIL, 0, 1, 1, MIL, 0, 0, 0, M, 3)
        l = [1] * n; l[i] = 9; s5(f'entry {i} of {n} is above', 0, 5, l, 0, 0, 0, 0, 1, i + 1); l = ['a'] * n; l[i] = 'b'; sn(f'entry {i} of {n} is another', ['a'], l, 0, n - 1, 0, 1, i + 1)
for n in (20, 100, 1000, 1020, 10_000, 100_000):
    s8(f'a half with the divisor {n}', STRICT, [n // 20] + [0] * (n - 1), 0, n // 2, 1, n, n); s8(f'less than a half with {n}', STRICT, [n // 20 - 1] + [0] * (n - 1), 0, n // 2 - 10, 0, n, n); s8(f'a half below 0 with {n}', STRICT, [-(n // 20)] + [0] * (n - 1), -(n // 2), 0, 0, n, n)
    ok(f'a mean over {n} places with a half', ask(6, [EACH, SKIP, EQUAL], [[1, 7], [2, 7]] * (n // 2), [[1, 0, 1, 1, 1], [2, 0, 0, 1, 2]]), 7, n, n, n, 0, 0, n, 1, 0, n, n // 2, n // 2, 0, 0); ok(f'a mean over {n} people with a half', ask(6, [ONCE, SKIP, PEOPLE], [[1, 7], [2, 7]], [[1, 0, 1, n // 2, 1], [2, 0, 0, n // 2, 2]]), 7, 2, 2, 2, 0, 0, 2, 1, 0, 2, 1, 1, 0, 0)
for n, share in ((64, 15_625), (128, 7_813), (3_200, 313), (16_000, 63), (80_000, 13)): ok(f'one of {n} villages', match(range(1, n + 1), [[n]], 0), n, 0, 1, share, 0, n, 1, share, 0, 0, *[2] * (n - 1), 0)
for n in (100_001, 1_000_001):
    ok(f'{n} heights', ask(8, [0], [[7]] * n), 70, 0, 70, 0, 70, 0, n, n); ok(f'{n} entries', ask(51, [0, 0, 1, 5], [[1, 5]] * n), 1, 0, 0, 0, 0, 0, 0); ok(f'{n} names', ask(52, [], [text('a')], [text('A')] * n), 1, 0, n, 0, 0, 0)
    k = n // 4; v = [-1, 0, M, 7] * k + [-1]; ok(f'{n} heights of four kinds', ask(8, [SKIP], [[h] for h in v]), -10, 0, 70, 0, 20, 0, 3 * k + 1, n); ok(f'{n} entries of four kinds', ask(51, [1, 0, 1, 6], [entry(h) for h in v]), 0, 0, k, 0, k + 1, k, 1)
    ok(f'{n} lines of one village', ask(4, [0], [[1]], [[1, *H]] * (n // 10)), *known(3, 7, 11, 15, 19, 10, 45, 55), 10); ok(f'{n} rows of one village', ask(6, [EACH, 0, 0], [[1, 7]] * n, [[1, 2, 3, 4, 1]]), 7, n, n, n, 2 * n, 0, n, 3, 0, n, n, 0, 0, 0); ok(f'{n} rows, once', ask(6, [ONCE, 0, 0], [[1, 7]] * n, [[1, 2, 3, 4, 1]]), 7, n, 1, 1, 2, 0, 1, 3, 0, 1, 1, 0, 0, 0)
    ok(f'{n} rows without a number', match([M] * n, [], 0), n, n, 0, 0, 0, 0, 0, M, 5, 0, *[7] * n)

# {1 Which lines are a question}
for name, l in (('nothing', ''), ('a word', 'x'), ('no such section', '5 0 0 0 0 0 0'), ('section 9', '9 0 0 0 0 0 0'), ('a section that is no number', '3.0 0 0 0 0 1 0 0'), ('too short', '8 0 0 0 0 0'), ('a word more', '8 0 0 0 0 0 0 0'), ('no second table', '3 0 0 0 0 1 0'), ('an argument too many', '8 0 1 0 0 0 0'), ('the third argument in section 4', '4 0 0 1 0 1 0 0'),
                ('the fourth in section 6', '6 0 0 0 1 1 0 0'), ('an argument in section 52', '52 1 0 0 0 1 1 1 1 97 0'), ('a second table in section 8', '8 0 0 0 0 0 1 0'), ('and in section 51', '51 0 0 0 0 0 1 0'), ('rows that are absent', '3 0 0 0 0 0 0'), ('villages that are absent', '4 0 0 0 0 0 0'), ('names that are absent', '52 0 0 0 0 0 0'), ('rows of groups that are absent', '6 0 0 0 0 0 0'),
                ('neither absent nor there', '8 0 0 0 0 2 0'), ('a count of lines below 0', '8 0 0 0 0 1 -1 0'), ('a count that is M', f'8 0 0 0 0 1 {M} 0'), ('a count that is no number', '8 0 0 0 0 1 x 0'), ('a line too few', '8 0 0 0 0 1 2 5 0'), ('a count of fields below 0', '3 1 0 0 0 1 0 1 1 5 -1'), ('a count of fields that is M', f'3 1 0 0 0 1 0 1 1 5 {M}'), ('a count of fields that is no number', '3 1 0 0 0 1 0 1 1 5 x 1'),
                ('an entry of another kind', '51 0 0 0 0 1 1 3 0 0'), ('M with a number', '51 0 0 0 0 1 1 0 5 0'), ('N with a number', '51 0 0 0 0 1 1 2 5 0'), ('M with a sign', '52 0 0 0 0 1 1 1 1 97 1 1 0 1 97'), ('N among names', '52 0 0 0 0 1 1 1 1 97 1 1 2 0'), ('the kind of an entry is no number', '51 0 0 0 0 1 1 x 5 0')): says(name, [l], 2)

def check(run):
    with tempfile.TemporaryDirectory(prefix='village-records-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(l + '\n' for _, l, _ in E)); r = subprocess.run([run, a, b], capture_output=True)
        if r.returncode: sys.exit(f'examples: the program ended with {r.returncode}')
        got = b.read_text().split('\n')[:-1]; bad = 0
        if len(got) != len(E): sys.exit('examples: another number of lines')
        for (name, l, want), g in zip(E, got):
            if isinstance(want, tuple): good = g.split()[0] == '0' if want[0] == 'taken' else ' '.join(g.split()[11:]) == want[1]
            else: good = g == want
            if not good:
                bad += 1
                if bad < 9 or os.environ.get('EVERY'): print(f'WRONG {name}: {l[:200]}\n  gives {g[:200]}\n  and not {want}'[:700])
    print(f'{len(E) - bad} of {len(E)} examples as worked out by hand'); return bad
if __name__ == '__main__': sys.exit(check(str(pathlib.Path(sys.argv[1]).resolve())) > 0)
