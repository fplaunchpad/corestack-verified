"""Worked examples: examples.py PROGRAM. Every answer was worked out by hand from the words of the rule, and for
the ends of the ranges by a line of Python that says the same words. This is a test and no proof, and the only check that
finds a wrong reading that the definition and the second statement share. All lines go through the program in one file. EVERY=1 lists each that is wrong."""
import os, pathlib, subprocess, sys, tempfile
M = -10 ** 12; KEY = 10 ** 9
E = []  # name, line, answer
NO_LAYER, NO_LINE, DIFFER, BLANK, NONE, NO_NAME = (1,), (2,), (3,), (4,), (5,), (6,)  # (reason,) is a missing figure
STRICT, SKIP = 0, 1

class W(str):
    """A word that is no whole number, in the place of a number."""
def text(t):
    """A bag: a text, a list of numbers, or M."""
    return [M] if t is M else [len(t), *(map(ord, t) if isinstance(t, str) else t)]
def flat(l):
    out = []
    for v in l: out += text(v) if isinstance(v, (str, list)) and not isinstance(v, W) else [v]
    return out
def table(lines): return [0] if lines is None else [1, len(lines), *(n for l in lines for n in flat(l))]
def ask(kind, args, one, two=None, three=None):
    """The words of a question. A table is None or its lines, and a line has numbers, and texts or lists."""
    return [kind, *args, *[0] * (5 - len(args)), *table(one), *table(two), *table(three)]
def says(name, q, *want): E.append((name, ' '.join(map(str, q)), ' '.join(map(str, want))))
def known(*l): return [n for v in l for n in ((M, v[0]) if isinstance(v, tuple) else (v, 0))]
def ok(name, q, *want): says(name, q, 0, *want)
def raw(kind, args, *words): return [kind, *args, *[0] * (5 - len(args)), *words]
def bag(t): return text(t)

# {1 Section 3}
KINDS = ['swc landscape level impact', 'agri impact hh, community', 'plantation', 'irrigation site level impact', 'irrigation site level non rwh', 'household livelihood', 'others hh, community']
def works(l): return raw(3, [], 1, len(l), *(n for s, k in l for n in bag(s) + bag(k)), 0, 0)
def s3(name, stamps, *years): ok(name, works([(s, M) for s in stamps]), *(n for y in years for n in [*known(y), 0]))
s3('3.1', ['2019-07-05 12:04:33.44', '05-Jul-19 12:04:33', '5-7-2019', '2019/7/5', ' 2019-07-05T10:48:10.5 '], *[2019] * 5)
s3('3.2', [M, '', '   '], *[BLANK] * 3); s3('3.3', ['29-02-2020', '29-02-2019', '29-02-1900'], 2020, NO_NAME, NO_NAME); s3('3.4', ['2200-12-31', '2201-01-01', '1899-12-31', '1900-1-1'], 2200, NO_NAME, NO_NAME, 1900)
s3('3.5', ['05-Jul-2019T10:00', '2019-07-055', '19/07/05', '05-July-19', '2019', '05-13-2019'], *[NO_NAME] * 6); s3('3.6', ['01-01-99'], 2099)
ok('3.7', works([(M, k) for k in ('Agri Impact - HH,  Community', 'PLANTATION ', 'Un Identified', M, 'Agri Impact - HH,Community')]), *(n for k in (2, 3, 0, 0, 0) for n in [M, 4, k]))
s3('two digits first are a day', ['19-07-05', '1-2-03', '01-02-00', '31-12-2199'], 2005, 2003, 2000, 2199)
s3('a tab is no space', ['\t', '\t2019-07-05', '2019-07-05\t', '2019-07-05 \t', '\n', '2019-07-05\n', '2019-07-05\r'], NO_NAME, NO_NAME, NO_NAME, 2019, NO_NAME, NO_NAME, NO_NAME)
s3('what follows a space or a T is not looked at', ['2019-07-05 x', '2019-07-05Tx', '2019/7/5T', '2019-07-05t', '2019-07-05x', '5-7-2019 x', '5-7-2019T', '5-Jul-19 ', '5-Jul-19T', '2019-07-05  2020-01-01'], 2019, 2019, 2019, NO_NAME, NO_NAME, 2019, NO_NAME, 2019, NO_NAME, 2019)
s3('numbers of digits', ['2019-7-5', '2019-07-005', '2019-007-05', '019-07-05', '20190-07-05', '5-7-019', '5-7-9', '5-7-20190', '005-7-2019', '5-007-2019', '5-7-201 9', '-7-2019', '5--2019', '5-7-', '2019--5', '2019-7-', '2019-7'], 2019, *[NO_NAME] * 16)
s3('signs between', ['2019/07-05', '2019-07/05', '2019/07/05', '5/7/2019', '5-7/2019', '5/7-2019', '5/Jul/2019', '5-Jul/2019', '2019-Jul-05', '2019 07 05', '2019.07.05', '05 07 2019', '5- 7-2019', '2019_07_05', '5\u20137\u20132019'], NO_NAME, NO_NAME, 2019, *[NO_NAME] * 12)
for m, name in enumerate(('jan', 'feb', 'mar', 'apr', 'may', 'jun', 'jul', 'aug', 'sep', 'oct', 'nov', 'dec'), 1):
    days = (31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[m - 1]
    s3(f'days of {name}', [f'{days}-{name}-2020', f'{days + 1}-{name.upper()}-2020', f'{days}-{name.title()}-20', f'{days}-{m}-2020', f'{days + 1}-{m}-2020', f'2020-{m}-{days}', f'2020/{m}/{days + 1}', f'1-{name[:2]}{name[2].upper()}-01', f'0-{name}-2020', f'1-{name[:2]}-2020', f'1-{name}x-2020'], 2020, NO_NAME, 2020, 2020, NO_NAME, 2020, NO_NAME, 2001, NO_NAME, NO_NAME, NO_NAME)
    for i in range(3):
        for c in ('`{@[' if name[i] not in 'az' else '@{'): s3(f'{name} with {c}', [f'1-{name[:i]}{c}{name[i + 1:]}-2020'], NO_NAME)
s3('names of other tables', ['1-mai-2020', '1-okt-2020', '1-dez-2020', '1-sept-2020', '1-july-2020', '1-j\u0131n-2020', '1-\u017fep-2020', '1-a\u1e57r-2020', '1-m\u00e4r-2020', '1-jan 2020', '1-001-2020', '1-xxx-2020'], *[NO_NAME] * 12)
s3('leap years', ['29-2-1904', '29-2-2000', '29-2-2100', '29-2-2200', '29-2-2196', '29-2-00', '29-2-01', '28-2-2100', '29-feb-24', '2024-02-29', '2023-02-29', '2024-02-30'], 1904, 2000, NO_NAME, NO_NAME, 2196, 2000, NO_NAME, 2100, 2024, 2024, NO_NAME, NO_NAME)
s3('month and day 0 and too large', ['2019-0-5', '2019-13-5', '2019-1-0', '2019-1-32', '2019-1-99', '2019-99-1', '0-1-2019', '1-0-2019', '99-1-2019', '1-13-19'], *[NO_NAME] * 10)
s3('years at the ends', ['1-1-1899', '31-12-1899', '1-1-1900', '31-12-2200', '1-1-2201', '0000-01-01', '9999-12-31', '1-1-0000', '1-jan-1900', '1-jan-1899'], NO_NAME, NO_NAME, 1900, 2200, *[NO_NAME] * 4, 1900, NO_NAME)
s3('a day before a month where both could be', ['5-7-2019', '7-5-2019', '13-1-2019', '1-13-2019'], 2019, 2019, 2019, NO_NAME)
s3('digits of other scripts are none', ['\u0662\u0660\u0661\u0669-07-05', '\uff12\uff10\uff11\uff19-07-05', '\u0967-1-2019', '2019-07-0\u0665', '\u00b9-1-2019', '2\u00a0019-1-1'], *[NO_NAME] * 6)
s3('other spaces are none', ['\u00a02019-07-05', '2019-07-05\u00a0', '2019-07-05\u3000x', '\u00a0', '\u200b', '\x0b', '\ufeff2019-07-05'], *[NO_NAME] * 7)
s3('many spaces', [' ' * 990 + '2019-07-05', '2019-07-05' + ' ' * 990, ' ' * 1000, ' ' * 495 + '5-7-2019' + ' ' * 497, '2019-07-05 ' + 'x' * 989], 2019, 2019, BLANK, 2019, 2019)
s3('words', ['x', '-', '5', '05', '0', 'NA', 'no data', 'null', 'yesterday', '2019-07-05', '+5-7-2019', '-5-7-2019', '1.5-7-2019'], *[NO_NAME] * 9, 2019, *[NO_NAME] * 3)
def kinds(name, l, *want): ok(name, works([('1-1-2019', k) for k in l]), *(n for k in want for n in [2019, 0, k]))
kinds('each kind', KINDS, 1, 2, 3, 4, 5, 6, 7); kinds('each kind in capitals', [k.upper() for k in KINDS], 1, 2, 3, 4, 5, 6, 7); kinds('each kind with signs that go', ['--' + k.replace(' ', '_-\t') + '\r\n' for k in KINDS], 1, 2, 3, 4, 5, 6, 7)
kinds('each kind without its last sign', [k[:-1] for k in KINDS], *[0] * 7); kinds('each kind without its first', [k[1:] for k in KINDS], *[0] * 7); kinds('each kind with one more', [k + 's' for k in KINDS], *[0] * 7); kinds('each kind with one in front', ['a ' + k for k in KINDS], *[0] * 7)
kinds('each kind without a space', [k.replace(' ', '', 1) for k in KINDS], 0, 0, 3, 0, 0, 0, 0); kinds('other words', ['', ' ', 'na', 'no data', '3', 'irrigation', 'plantation plantation', 'community', 'livelihood household', 'hh, community'], *[0] * 10)
for i, k in enumerate(KINDS, 1):
    for j, c in enumerate(k):
        if c == ' ': kinds(f'kind {i}, sign {j} is a no-break space', [k[:j] + '\u00a0' + k[j + 1:], k[:j] + '\u2013' + k[j + 1:], k[:j] + '-' + k[j + 1:]], 0, 0, i)
        else: kinds(f'kind {i}, sign {j} is another', [k[:j] + chr(ord(c) + 1) + k[j + 1:], k[:j] + chr(ord(c) - 1) + k[j + 1:], k[:j] + ' ' + k[j + 1:] if 0 < j < len(k) - 1 else 'x', k[:j] + '\u0130' + k[j + 1:], k[:j] + '\u212a' + k[j + 1:]], *[0] * 5)
ok('a year and a kind of each work', works([('2019-07-05', 'Plantation'), (M, 'household livelihood'), ('x', M), ('', 'x')]), 2019, 0, 3, M, 4, 6, M, 6, 0, M, 4, 0); ok('no works', works([]))

# {1 Section 4}  A period is the year, the month and the day of its first day, its length and its value.
START, DAYS, SUM, LAST = 0, 1, 0, 1
def season(name, years, args, periods, want):
    """[want]: for (year, season) the figure, k, n and the days; the others are no answer, 0 of 0 with 0 days, and K, R, Z are the seasons."""
    a, b = years; out = []
    for y in range(a, b + 1):
        for s in 'KRZ':
            leap = (y + 1) % 4 == 0 and ((y + 1) % 100 != 0 or (y + 1) % 400 == 0); f, k, n, d = want.get((y, s), (NONE, 0, 0, 0)); out += [*known(f), k, n, d, {'K': 123, 'R': 121 if leap else 120, 'Z': 122}[s]]
    ok(name, ask(4, [a, b, *args], periods), *out)
P = [[2020, 6, 30, 14, 140], [2020, 7, 14, 14, 14], [2020, 10, 25, 14, M]]
season('4.1', (2019, 2020), (START, SUM, SKIP), P, {(2019, 'Z'): (140, 1, 1, 1), (2020, 'K'): (14, 1, 2, 27)}); season('4.2', (2019, 2020), (DAYS, SUM, SKIP), P, {(2019, 'Z'): (10, 1, 1, 1), (2020, 'K'): (144, 2, 3, 27), (2020, 'R'): (BLANK, 0, 1, 0)})
season('4.3', (2019, 2020), (DAYS, SUM, STRICT), P, {(2019, 'Z'): (10, 1, 1, 1), (2020, 'K'): (BLANK, 2, 3, 27), (2020, 'R'): (BLANK, 0, 1, 0)})
for put in (START, DAYS):
    season(f'4.4 skip, put {put}', (2019, 2020), (put, LAST, SKIP), P, {(2019, 'Z'): (140, 1, 1, 1), (2020, 'K'): (14, 1, 2, 27)}); season(f'4.4 strict, put {put}', (2019, 2020), (put, LAST, STRICT), P, {(2019, 'Z'): (140, 1, 1, 1), (2020, 'K'): (BLANK, 1, 2, 27)})
season('4.5', (2019, 2019), (DAYS, SUM, STRICT), [[2020, 2, 28, 3, 1]], {(2019, 'R'): (1, 1, 1, 2), (2019, 'Z'): (0, 1, 1, 1)}); season('4.6', (2019, 2020), (DAYS, SUM, STRICT), [[2020, 6, 30, 2, -1]], {(2019, 'Z'): (0, 1, 1, 1), (2020, 'K'): (0, 1, 1, 1)})
says('4.7', ask(4, [2019, 2020, 0, 0, 0], [[2020, 6, 30, 14, 1], [2020, 7, 13, 14, 1]]), 13); season('4.7, the day after', (2020, 2020), (START, SUM, STRICT), [[2020, 6, 30, 14, 1], [2020, 7, 14, 14, 5]], {(2020, 'K'): (5, 1, 1, 27)}); season('4.8', (2019, 2021), (DAYS, SUM, SKIP), [], {})
season('4.9', (2020, 2020), (START, SUM, SKIP), [[2020, 6, 30, 14, 7]], {(2020, 'K'): (NONE, 0, 0, 13)})
# The first and the last day of each season; a value M gives a place and no day.
for (m, d), s, y in (((7, 1), 'K', 2020), ((10, 31), 'K', 2020), ((11, 1), 'R', 2020), ((12, 31), 'R', 2020), ((1, 1), 'R', 2019), ((2, 28), 'R', 2019), ((2, 29), 'R', 2019), ((3, 1), 'Z', 2019), ((6, 30), 'Z', 2019)):
    for put in (START, DAYS):
        season(f'one day, {m}-{d}, put {put}', (2018, 2021), (put, SUM, STRICT), [[2020, m, d, 1, 9]], {(y, s): (9, 1, 1, 1)}); season(f'{m}-{d} without a value, put {put}', (2018, 2021), (put, LAST, SKIP), [[2020, m, d, 1, M]], {(y, s): (BLANK, 0, 1, 0)})
season('the last day of February', (2020, 2020), (START, SUM, STRICT), [[2021, 2, 28, 2, 6]], {(2020, 'R'): (6, 1, 1, 1), (2020, 'Z'): (NONE, 0, 0, 1)})
season('two thirds and a third', (2019, 2019), (DAYS, SUM, STRICT), [[2020, 2, 28, 3, 3], [2020, 3, 2, 31, 31]], {(2019, 'R'): (2, 1, 1, 2), (2019, 'Z'): (32, 2, 2, 32)})
season('rounded once', (2020, 2020), (DAYS, SUM, STRICT), [[2020, 6, 30, 3, 1], [2020, 10, 31, 3, 1]], {(2020, 'K'): (1, 2, 2, 3), (2020, 'R'): (1, 1, 1, 2)})  # 2/3 + 1/3; 2/3
season('a half below 0 goes up', (2020, 2020), (DAYS, SUM, STRICT), [[2020, 6, 30, 2, -3], [2020, 10, 31, 2, -5]], {(2020, 'K'): (-4, 2, 2, 2), (2020, 'R'): (-2, 1, 1, 1)})  # -1.5 - 2.5; -2.5
season('last takes the last that is known', (2020, 2020), (START, LAST, SKIP), [[2020, 7, 1, 5, 4], [2020, 7, 6, 5, -9], [2020, 7, 11, 5, M]], {(2020, 'K'): (-9, 2, 3, 10)}); season('last may be 0', (2020, 2020), (DAYS, LAST, SKIP), [[2020, 7, 1, 5, 4], [2020, 7, 6, 5, 0]], {(2020, 'K'): (0, 2, 2, 10)})
season('a year without days beside one with', (1900, 1901), (START, SUM, STRICT), [[1900, 1, 1, 31, 5], [1900, 7, 1, 31, 6]], {(1900, 'K'): (6, 1, 1, 31)}); season('the last year', (2200, 2200), (START, SUM, STRICT), [[2201, 6, 30, 31, 5]], {(2200, 'Z'): (5, 1, 1, 1)})
season('1900 is no leap year', (1900, 1900), (DAYS, SUM, STRICT), [[1901, 2, 28, 2, 2]], {(1900, 'R'): (1, 1, 1, 1), (1900, 'Z'): (1, 1, 1, 1)}); season('2100 is none', (2099, 2099), (DAYS, SUM, STRICT), [[2100, 2, 28, 2, 2]], {(2099, 'R'): (1, 1, 1, 1), (2099, 'Z'): (1, 1, 1, 1)}); season('2000 is one', (1999, 1999), (DAYS, SUM, STRICT), [[2000, 2, 28, 2, 2]], {(1999, 'R'): (2, 1, 1, 2)})
season('the largest values', (2020, 2020), (START, SUM, STRICT), [[2020, 7, 1 + i, 1, KEY] for i in range(31)], {(2020, 'K'): (31 * KEY, 31, 31, 31)}); season('and the smallest', (2020, 2020), (DAYS, SUM, STRICT), [[2020, 7, 1 + i, 1, -KEY] for i in range(31)], {(2020, 'K'): (-31 * KEY, 31, 31, 31)})
for n in range(1, 32): season(f'a period of {n} days', (2020, 2020), (DAYS, SUM, STRICT), [[2020, 7, 1, n, 1000 + n]], {(2020, 'K'): (1000 + n, 1, 1, n)}); season(f'one day of {n}', (2020, 2020), (DAYS, SUM, STRICT), [[2020, 10, 31, n, 10 * n]], {(2020, 'K'): (10, 1, 1, 1), **({(2020, 'R'): (10 * n - 10, 1, 1, n - 1)} if n > 1 else {})})
says('100 years', ask(4, [2101, 2200, 0, 0, 0], []), 0, *(n for y in range(2101, 2201) for d in (123, 121 if (y + 1) % 4 == 0 and y != 2199 else 120, 122) for n in (M, 5, 0, 0, 0, d)))

# {1 Section 5}
C = [[1, 1000, 170, 330], [2, 1000, 171, 331], [3, 1000, 400, 0], [4, 0, 0, 0], [5, 1000, M, 400], [6, 100, 60, 50]]; BOTH, ONE = 0, 1
def s5(name, rows, need, gaps, out, figures, k, n, levels, census=C, la=1700, lb=3300): ok(name, ask(5, [la, lb, need, gaps], [[r] for r in rows], census), out, *known(*figures), k, n, *(x for v, l in levels for x in [v, *known(l)]))
s5('5.1 both', [1, 2, 3], BOTH, SKIP, 0, (1, 1000, 171, 331, 498), 3, 3, [(1, 0), (2, 2), (3, 1)]); s5('5.1 one', [1, 2, 3], ONE, SKIP, 0, (2, 2000, 571, 331, 1098), 3, 3, [(1, 0), (2, 2), (3, 1)]); s5('5.2', [2, 2, M, 0, 4], BOTH, SKIP, 2, (1, 1000, 171, 331, 498), 1, 2, [(2, 2), (4, NONE)])
s5('5.3', [5, 6, 7], BOTH, SKIP, 0, [BLANK] * 5, 0, 3, [(5, BLANK), (6, NONE), (7, NO_LINE)]); s5('5.4', [1], BOTH, SKIP, 0, [0] * 5, 1, 1, [(1, 0)]); s5('5.5', [2, 6], BOTH, STRICT, 0, [NONE] * 5, 1, 2, [(2, 2), (6, NONE)]); s5('5.6', [], BOTH, SKIP, 0, [NONE] * 5, 0, 0, []); s5('5.6, only M', [M], BOTH, SKIP, 1, [NONE] * 5, 0, 0, [])
s5('5.7', [1], BOTH, SKIP, 0, [BLANK] * 5, 0, 1, [(1, BLANK)], [[1, 0, 0, M]]); s5('5.8', [8], BOTH, SKIP, 0, (1, 1000, 400, 400, 200), 1, 1, [(8, 2)], [[8, 1000, 400, 400]] * 2); s5('5.8, 401', [8], BOTH, SKIP, 0, [DIFFER] * 5, 0, 1, [(8, DIFFER)], [[8, 1000, 400, 400], [8, 1000, 401, 400]])
s5('5.9', [1], BOTH, SKIP, 0, [NO_LAYER] * 5, 0, 1, [(1, NO_LAYER)], None); s5('5.10', [1], ONE, SKIP, 0, (0, 0, 0, 0, 0), 1, 1, [(1, 0)], [[1, 10, 0, 0]], 0, 0); s5('5.10, one person', [1], ONE, SKIP, 0, (1, 10, 1, 0, 9), 1, 1, [(1, 1)], [[1, 10, 1, 0]], 0, 0); s5('5.10, 10,000', [1], ONE, SKIP, 0, [0] * 5, 1, 1, [(1, 0)], [[1, 10, 10, 0]], 10_000, 10_000)
s5('the first village and again', [3, 1, 3, 2, 1, 3], ONE, SKIP, 0, (2, 2000, 571, 331, 1098), 3, 3, [(3, 1), (1, 0), (2, 2)])
for j, field in enumerate(('p', 'a', 'b')):
    line = [9, 1000, 400, 400]; line[j + 1] = M; other = [9, 1000, 400, 400]; other[j + 1] += 1
    for gaps in (STRICT, SKIP):
        s5(f'{field} is missing, gaps {gaps}', [2, 9], BOTH, gaps, 0, (1, 1000, 171, 331, 498) if gaps else [BLANK] * 5, 1, 2, [(2, 2), (9, BLANK)], [*C, line]); s5(f'{field} differs, gaps {gaps}', [2, 9], BOTH, gaps, 0, (1, 1000, 171, 331, 498) if gaps else [DIFFER] * 5, 1, 2, [(2, 2), (9, DIFFER)], [*C, other, [9, 1000, 400, 400]])
s5('the first of two reasons', [9], BOTH, SKIP, 0, [DIFFER] * 5, 0, 1, [(9, DIFFER)], [[9, 5, M, 1], [9, 6, M, 1]]); s5('and the other way', [9], BOTH, SKIP, 0, [BLANK] * 5, 0, 1, [(9, BLANK)], [[9, 5, M, 1], [9, 5, M, 2]]); s5('a and b together just p', [1], BOTH, STRICT, 0, (1, 100, 60, 40, 0), 1, 1, [(1, 2)], [[1, 100, 60, 40]])
s5('one person too many', [1], BOTH, STRICT, 0, [NONE] * 5, 0, 1, [(1, NONE)], [[1, 100, 60, 41]]); s5('gaps first in their order', [7, 5], BOTH, STRICT, 0, [NO_LINE] * 5, 0, 2, [(7, NO_LINE), (5, BLANK)]); s5('and the other order', [5, 7], BOTH, STRICT, 0, [BLANK] * 5, 0, 2, [(5, BLANK), (7, NO_LINE)])
s5('only the second group is above', [1], ONE, SKIP, 0, (1, 1000, 170, 331, 499), 1, 1, [(1, 1)], [[1, 1000, 170, 331]]); s5('only the first', [1], ONE, SKIP, 0, (1, 1000, 171, 330, 499), 1, 1, [(1, 1)], [[1, 1000, 171, 330]]); s5('the largest numbers', [KEY], BOTH, SKIP, 0, (1, 10 ** 8, 17_000_001, 33_000_001, 49_999_998), 1, 1, [(KEY, 2)], [[KEY, 10 ** 8, 17_000_001, 33_000_001]])
s5('the limits are for one group each', [1], ONE, SKIP, 0, (1, 100, 40, 20, 40), 1, 1, [(1, 1)], [[1, 100, 40, 20]]); s5('and not the other way', [1], ONE, SKIP, 0, (0, 0, 0, 0, 0), 1, 1, [(1, 0)], [[1, 100, 17, 33]]); s5('rows below 0', [-1, -KEY, 0, M], BOTH, SKIP, 4, [NONE] * 5, 0, 0, [])

# {1 Section 6}
LISTS = [(1, [11, 12]), (2, [12, 12, 0]), (3, [13, 99])]; MARKS = [[1, 1], [2, 0]]
def s6(name, W, gaps, lists, marks, villages, numbers, *want):
    q = raw(6, [W, gaps], 1, len(villages), *villages, *([0] if lists is None else [1, len(lists), *(n for w, l in lists for n in [w, *bag(l)])]), *table(marks)); ok(name, q, *numbers, *(n for f, k, m in want for n in [*known(f), k, m]))
V = [11, 12, 13, 14]
s6('6.1', 4, SKIP, LISTS, MARKS, V, (2, 0, 2, 1), (1, 1, 1), (1, 2, 2), (NO_LINE, 0, 1), (NONE, 0, 0)); s6('6.2 skip', 4, SKIP, LISTS, [[1, 1], [2, M]], V, (2, 0, 2, 1), (1, 1, 1), (1, 1, 2), (NO_LINE, 0, 1), (NONE, 0, 0)); s6('6.2 strict', 4, STRICT, LISTS, [[1, 1], [2, M]], V, (1, 0, 3, 1), (1, 1, 1), (BLANK, 1, 2), (NO_LINE, 0, 1), (NONE, 0, 0))
s6('6.3', 4, SKIP, None, MARKS, V, (0, 0, 4, 4), *[(NONE, 0, 0)] * 4); s6('6.4', 4, SKIP, LISTS, None, V, (0, 0, 4, 1), (NO_LAYER, 0, 1), (NO_LAYER, 0, 2), (NO_LAYER, 0, 1), (NONE, 0, 0)); s6('6.5', 4, SKIP, [*LISTS, (1, [12, 11])], MARKS, V, (0, 1, 3, 2), (NONE, 0, 0), (0, 1, 1), (NO_LINE, 0, 1), (NONE, 0, 0))
s6('6.6', 2, STRICT, [(1, [11])], [[1, 1]], [11], (1, 0, 0, 1), (1, 1, 1)); s6('the same list twice', 1, SKIP, [(1, [11, 12]), (1, [11, 12])], MARKS, [11], (1, 0, 0, 0), (1, 1, 1)); s6('lists that differ in an entry below 1', 1, SKIP, [(1, [11]), (1, [11, 0])], MARKS, [11], (0, 0, 1, 1), (NONE, 0, 0)); s6('a list beside M', 1, SKIP, [(1, [11]), (1, M)], MARKS, [11], (0, 0, 1, 1), (NONE, 0, 0))
s6('a list M', 2, STRICT, [(1, M), (2, [11])], MARKS, [11], (0, 1, 0, 1), (0, 1, 1)); s6('an empty list is known', 2, STRICT, [(1, []), (2, [11])], MARKS, [11], (0, 1, 0, 0), (0, 1, 1)); s6('a watershed above W', 1, SKIP, [(1, [11]), (2, [11]), (10 ** 30, [12])], [[1, 0], [2, 1], [10 ** 30, 1]], [11, 12], (0, 1, 1, 0), (0, 1, 1), (NONE, 0, 0))
s6('marks that differ', 2, SKIP, [(1, [11]), (2, [11])], [[1, 1], [1, 0], [2, 0]], [11], (0, 1, 0, 0), (0, 1, 2)); s6('marks that differ, strict', 2, STRICT, [(1, [11]), (2, [11])], [[1, 1], [1, 0], [2, 1]], [11], (0, 0, 1, 0), (DIFFER, 1, 2)); s6('the largest mark is the last', 3, STRICT, [(1, [11]), (2, [11]), (3, [11])], [[1, 0], [2, 0], [3, 1]], [11], (1, 0, 0, 0), (1, 3, 3))
s6('the first gap by the number of the watershed', 2, STRICT, [(2, [11]), (1, [11])], [[1, M]], [11], (0, 0, 1, 0), (BLANK, 0, 2)); s6('and not of the other', 2, SKIP, [(2, [11]), (1, [11])], [[2, M]], [11], (0, 0, 1, 0), (NO_LINE, 0, 2)); s6('entries of all sizes', 1, SKIP, [(1, [-5, M, 0, 10 ** 40, KEY, -10 ** 40])], [[1, 1]], [KEY, 1], (1, 0, 1, 0), (1, 1, 1), (NONE, 0, 0))
s6('no village', 3, SKIP, LISTS, MARKS, [], (0, 0, 0, 0)); s6('villages in the order that is asked for', 2, SKIP, LISTS, MARKS, [12, 14, 11], (2, 0, 1, 0), (1, 2, 2), (NONE, 0, 0), (1, 1, 1)); s6('a village first, in the middle and last in a list', 1, SKIP, [(1, [1, 2, 3])], MARKS, [3, 1, 2], (3, 0, 0, 0), *[(1, 1, 1)] * 3)
s6('a village again with others between', 1, SKIP, [(1, [5, 6, 5, 6, 5])], MARKS, [5, 6], (2, 0, 0, 0), *[(1, 1, 1)] * 2)
for o in (1, -1):
    s6(f'a mark M beside a known one, {o}', 1, SKIP, [(1, [11])], [[1, M], [1, 1]][::o], [11], (0, 0, 1, 0), (DIFFER, 0, 1)); s6(f'a list M beside a known one, {o}', 1, SKIP, [(1, M), (1, [11])][::o], MARKS, [11], (0, 0, 1, 1), (NONE, 0, 0))
    for j in range(3): s5(f'{"pab"[j]} is M in one line and known in another, {o}', [9], BOTH, SKIP, 0, [DIFFER] * 5, 0, 1, [(9, DIFFER)], [[9, *[M if i == j else 100 for i in range(3)]], [9, 100, 100, 100]][::o])

# {1 Section 7}
def s7(name, l, lines, *want): ok(name, ask(7, [l], lines), *(n for w in want for n in known(*w)))
B = (BLANK, BLANK); S = 300_001; L = 300_000
s7('7.1', L, [[S, S, 0]], (100, 1)); s7('7.2', L, [[L, S, 1]], (66, 0)); s7('7.3', L, [[S, L, 0]], (67, 0)); s7('7.4', L, [[S, S, -1]], (67, 0)); s7('7.5', L, [[0, 0, -1]], (0, 0)); s7('7.6', L, [[M, 0, -1], [0, M, -1], [0, 0, M]], B, B, B); s7('7.7', 10 ** 6, [[10 ** 6, 10 ** 6, 0]], (33, 0))
s7('each alone', L, [[S, L, -1], [L, S, -1], [L, L, 1], [S, S, 1], [L, L, 0]], (34, 0), (33, 0), (33, 0), (100, 1), (33, 0)); s7('a limit of 0', 0, [[0, 1, 0], [1, 1, 1], [1, 0, -1]], (66, 0), (100, 1), (34, 0)); s7('all missing', L, [[M, M, M]], B); s7('no watershed', L, []); s7('each missing beside good ones', L, [[M, S, 1], [S, M, 1], [S, S, M]], B, B, B)

# {1 Section 8}
NAME, NUMBER, EITHER, IN, OUT = 0, 1, 2, 0, 1; POINTS = {1: 100, 2: 66, 3: 33}
def classes(args, lines): return raw(8, args, 1, len(lines), *(n for t, v in lines for n in [v, *bag(t)]), 0, 0)
def s8(name, args, lines, *want): ok(name, classes(args, lines), *(n for c in want for n in [*known(c), M if isinstance(c, tuple) else POINTS[c]]))
s8('8.1', (NAME, 0, 0, IN), [(t, 5) for t in ('HIGH', ' high_', 'Medium', 'LOW', 'Very High', M, 'No-Data', '')], 1, 1, 2, 3, NO_NAME, BLANK, BLANK, BLANK); s8('8.2', (EITHER, 330_000, 660_000, OUT), [(M, v) for v in (329_999, 330_000, 660_000, 660_001)], 3, 2, 2, 1); s8('8.3', (NUMBER, 100, 300, IN), [(M, v) for v in (99, 100, 299, 300, 0, M)], 3, 2, 2, 1, 3, BLANK)
s8('8.4', (EITHER, 330_000, 660_000, OUT), [('HIGH', 0), (M, M), ('Good', 900_000)], 1, BLANK, NO_NAME); s8('8.5 in', (NUMBER, 5, 5, IN), [(M, 5), (M, 4), (M, 6)], 1, 3, 1); s8('8.5 out', (NUMBER, 5, 5, OUT), [(M, 5), (M, 4), (M, 6)], 2, 3, 1); s8('8.6 name', (NAME, 0, 10, IN), [(M, 900_000)], BLANK); s8('8.6 number', (NUMBER, 0, 10, IN), [('HIGH', M)], BLANK)
s8('either with a blank name', (EITHER, 5, 9, IN), [('', 5), ('no_DATA', 9), ('-', M), ('low', M), ('NA', 9), ('n/a', 9)], 2, 1, BLANK, 3, NO_NAME, NO_NAME); s8('NA is a wrong name', (NAME, 0, 0, IN), [('NA', 1), ('na', 1), ('n/a', 1), ('none', 1)], *[NO_NAME] * 4); s8('no line', (NAME, 0, 0, IN), [])
for i, t in enumerate(('high', 'medium', 'low'), 1):
    for j in range(len(t)):
        for c in (chr(ord(t[j]) + 1), chr(ord(t[j]) - 1), ' ', '', t[j] * 2, '\u0130', '\uff48', '\u0261'): s8(f'{t} with {c!r} at {j}', (EITHER, 0, 0, IN), [(t[:j] + c + t[j + 1:], 5)], NO_NAME)
    s8(f'{t} in other spellings', (EITHER, 0, KEY, OUT), [(f, 0) for f in (t.title(), f'\t{t}\r\n', f'-_{t.upper()}--', f'{t}\u00a0', f'{t}\x0b', f'{t} {t}', f'{t}.', f'"{t}"')], i, i, i, *[NO_NAME] * 5)
for t in ('no data', 'NO  DATA', 'no-data-', '_No_Data', 'no\tdata'): s8(f'{t!r} is blank', (NAME, 0, 0, IN), [(t, 7)], BLANK)
for t in ('nodata', 'no dat', 'no datas', 'n o data', 'data', 'no', 'no\u00a0data', 'no\u2013data', '0', 'green'): s8(f'{t!r} is a wrong name', (NAME, 0, 0, IN), [(t, 7)], NO_NAME)
s8('the limits at the ends', (NUMBER, 0, KEY, OUT), [(M, 0), (M, KEY)], 2, 2); s8('and in', (NUMBER, 0, KEY, IN), [(M, 0), (M, KEY), (M, KEY - 1)], 2, 1, 2); s8('0 as both limits', (NUMBER, 0, 0, OUT), [(M, 0), (M, 1)], 2, 1)

# {1 Section 9}
def s9(name, le, lh, lines, *want): ok(name, ask(9, [le, lh], lines), *(n for c in want for n in [*known(c), M if isinstance(c, tuple) else POINTS[c]]))
s9('9.1', 2000, 8000, [[1999, 7999]], 1); s9('9.2', 2000, 8000, [[2000, 7999], [1999, 8000], [2000, 8000]], 2, 2, 2); s9('9.3', 2000, 8000, [[2001, 8001]], 3); s9('9.4', 2000, 8000, [[2001, 8000], [2000, 8001], [0, 20_000], [5000, 0]], *[2] * 4); s9('9.5', 2000, 8000, [[M, 3000], [5000, M], [M, M]], *[BLANK] * 3); s9('9.6', 0, 0, [[0, 0], [1, 1]], 2, 3)
s9('the largest', 20_015_114, 20_015_114, [[20_015_114, 20_015_114], [20_015_113, 20_015_113]], 2, 1); s9('999 km', 2000, 8000, [[999_000, 0], [999_000, 999_000]], 2, 3); s9('each limit is for its own', 5, 10, [[7, 7], [4, 11], [4, 9], [6, 11]], 2, 2, 1, 3); s9('no village', 0, 0, [])

# {1 Section 10}
def records(l): return raw(10, [], 1, len(l), *(n for s, t in l for n in bag(s) + bag(t)), 0, 0)
def s10(name, l, numbers, firsts): ok(name, records(l), len(firsts), *numbers, *firsts)
s10('10.1', [('Asha', M), ('NA', M), ('asha ', M), ('Aba', M), (M, M)], (2, 3, 2, 1, 3), (4, 1, 2)); s10('10.2', [('Asha', 'Pond'), ('Asha', M), ('Asha', 'check-dam'), (M, 'Pond'), ('Asha Nagar', 'Pond')], (2, 3, 1, 5, 4), (3, 1, 2, 5, 4)); s10('10.3', [], (), ()); s10('10.4', [('Asha1', M), ('Asha', M)], (2, 1), (2, 1))
s10('without a name', [('', M), ('n/a', M), ('N/A', M), ('No Data', M), (' - ', M), (M, M), ('na', M), ('no_data', M)], [1] * 8, (1,)); s10('names that are near', [('nan', M), ('n a', M), ('n/a/', M), ('nodata', M), ('none', M), ('n\\a', M), ('na', M)], (4, 1, 2, 5, 6, 3, 7), (2, 3, 6, 1, 4, 5, 7))
s10('types without a name', [('a', 'na'), ('a', 'b'), ('a', ''), ('a', 'No-Data'), ('b', M)], (2, 1, 2, 2, 3), (2, 1, 5)); s10('settlement before type', [('a', 'z'), ('b', 'a'), ('a', 'b'), ('b', M)], (2, 3, 1, 4), (3, 1, 2, 4)); s10('a name and a type are not run together', [('ab', 'c'), ('a', 'bc'), ('a', 'b c'), ('a b', 'c')], (4, 2, 1, 3), (3, 2, 4, 1))
s10('A, B, A', [('A', M), ('B', M), ('A', M), ('B', M)], (1, 2, 1, 2), (1, 2)); s10('B, A, B', [('B', M), ('A', M), ('B', M)], (2, 1, 2), (2, 1)); s10('the longer one first', [('a b', M), ('a', M), ('a-', M), ('ab', M), ('a!', M)], (2, 1, 1, 4, 3), (2, 1, 5, 4))
s10('numbers of Unicode', [('\U00010000', M), ('\uffff', M), ('\ue000', M), ('\ud7ff', M), ('\u00e9', M), ('e\u0301', M), ('z', M), ('\u00c9', M), ('{', M), ('\U0010ffff', M), (M, M)], (9, 8, 7, 6, 5, 1, 2, 4, 3, 10, 11), (6, 7, 9, 8, 5, 4, 3, 2, 1, 10, 11))
s10('the smallest signs', [('\x01', M), ('\x00', M), ('', M), ('\x00\x00', M), ('a\x00', M), ('a', M)], (3, 1, 6, 2, 5, 4), (2, 4, 1, 6, 5, 3)); s10('digits by their signs', [('10', M), ('9', M), ('1', M), ('01', M)], (3, 4, 2, 1), (4, 3, 1, 2)); s10('one record', [('x', 'y')], (1,), (1,))
s10('a type M with a settlement M', [(M, M), (M, 'a'), ('a', M), ('a', 'a')], (4, 3, 2, 1), (4, 3, 2, 1)); s10('letters of other scripts keep their size', [('\u0410', M), ('\u0430', M), ('\uff21', M), ('\uff41', M), ('\u0130', M), ('i', M), ('\u212a', M), ('k', M)], (4, 5, 7, 8, 3, 1, 6, 2), (6, 8, 5, 1, 2, 7, 3, 4))
for a, b, same in (('very high', 'Very--High', 1), ('very high', 'veryhigh', 0), (' x \t\n y ', 'X_Y', 1), ('x\u00a0y', 'x y', 0), ('x\u2013y', 'x-y', 0), ('x\x0by', 'x y', 0), ('x\x0cy', 'x y', 0), ('x\x85y', 'x y', 0), ('x\u2028y', 'x y', 0), ('[', '{', 0), ('@', '`', 0), ('Z', 'z', 1), ('A', 'a', 1), ('\u0391', '\u03b1', 0)):
    q = records([(a, M), (b, M)]); E.append((f'{a!r} and {b!r}', ' '.join(map(str, q)), ('starts', '0 1 1 1 1' if same else '0 2')))

# {1 Section 11}
def s11(name, least, shares, rest, *lines): ok(name, ask(11, [least], [[v] for v in shares]), *known(*rest), *(n for l in lines for n in l))
s11('11.1', 5000, [300_000, 500_000, 150_000], (500, 1, 0), (2, 5000), (1, 3000), (3, 1500)); s11('11.2', 5000, [500_000, 495_000], (50, 0, 0), (1, 5000), (2, 4950)); s11('11.2, 494,999', 5000, [500_000, 494_999], (50, 1, 0), (1, 5000), (2, 4950)); s11('11.3', 5000, [200_000, 400_000, 200_000, 200_000], (0, 0, 0), (2, 4000), (1, 2000), (3, 2000), (4, 2000))
s11('11.4', 5000, [600_000, 405_000], (-50, 0, 0), (1, 6000), (2, 4050)); s11('11.4, 405,001', 5000, [600_000, 405_001], (-50, 0, 1), (1, 6000), (2, 4050)); s11('11.5', 5000, [M, 400_000, M], (BLANK, BLANK, BLANK), (2, 4000), (1, M), (3, M)); s11('11.6', 5000, [], (NONE, NONE, NONE)); s11('11.7', 5000, [10 ** 6], (0, 0, 0), (1, 10_000)); s11('11.7, 50', 5000, [50], (10_000, 1, 0), (1, 1))
s11('49 goes down', 0, [49], (10_000, 1, 0), (1, 0)); s11('0 in front of M', 0, [M, 0], (BLANK, BLANK, BLANK), (2, 0), (1, M)); s11('a half below 0 goes up', 0, [10 ** 6, 50], (0, 0, 1), (1, 10_000), (2, 1)); s11('more than a half', 0, [10 ** 6, 51], (-1, 0, 1), (1, 10_000), (2, 1)); s11('a rest of one', 0, [999_999], (0, 1, 0), (1, 10_000)); s11('least at its largest', 10 ** 6, [0], (10_000, 0, 0), (1, 0)); s11('and over it', 10 ** 6, [10 ** 6] * 3, (-20_000, 0, 1), (1, 10_000), (2, 10_000), (3, 10_000))
s11('1,000 shares', 0, [*range(1000)], (5005, 1, 0), *((i + 1, (i + 50) // 100) for i in range(999, -1, -1))); s11('1,000 equal shares', 0, [1000] * 1000, (0, 0, 0), *((i + 1, 10) for i in range(1000))); s11('rising by one', 0, [1, 2, 3, 2, 1], (10_000, 1, 0), (3, 0), (2, 0), (4, 0), (1, 0), (5, 0))

# {1 Section 12}
def patterns(W, l): return raw(12, [W], *([0] if l is None else [1, len(l), *(n for p, k, ws in l for n in [p, k, *bag(ws)])]), 0, 0)
def s12(name, W, l, *want): ok(name, patterns(W, l), *known(*want))
PS = [(5, 1, [1, 2]), (7, 0, [1]), (5, 1, [1, 3]), (9, 1, [1, 1])]
s12('12.1', 3, PS, 2, 2, 1, 1); s12('12.2', 3, [*PS, (7, 1, [])], 3, 2, 1, 1); s12('12.3', 3, [], 0, 0, 0, 0); s12('12.4', 3, None, *[NO_LAYER] * 4); s12('a kind 0 line of a stress lists nothing', 2, [(5, 1, [1]), (5, 0, [2])], 1, 1, 0); s12('A, B, A', 2, [(1, 1, [1]), (2, 1, [1]), (1, 1, [1, 2, 1])], 2, 2, 1); s12('the largest numbers', 1, [(KEY, 1, [1]), (1, 1, [1]), (KEY, 1, [1])], 2, 2)

# {1 Section 13}
def s13(name, groups, c): ok(name, ask(13, [], [groups]), *known(c), *(M if v == M else int(v > 0) for v in groups))
s13('13.1', [5, 0, 0, 0], 1); s13('13.2', [5, 1, 0, 0], 2); s13('13.3', [5, 1, M, 0], 2); s13('13.4', [5, M, 0, 0], BLANK); s13('13.5', [0] * 4, NONE); s13('13.6', [0, M, 0, 0], BLANK); s13('13.6, four times', [M] * 4, BLANK); s13('13.7', [1] * 4, 2)
import itertools
for g in itertools.product((0, 3, M), repeat=4): s13(f'groups {g}', list(g), 2 if g.count(3) >= 2 else BLANK if M in g else 1 if 3 in g else NONE)
ok('three settlements', ask(13, [], [[1, 0, 0, 0], [0, 0, 0, 10 ** 7], [0, 2, 2, M]]), 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 1, 1, M); ok('no settlement', ask(13, [], []))

# {1 Section 14}
def s14(name, *l): ok(name, ask(14, [], [[a] for a, _, _ in l]), *(n for a, e, k in l for n in known(e, k)))
s14('14.1', (10_000, 24_711, 1)); s14('14.2', (0, 0, 0)); s14('14.3', (10 ** 7, 24_710_538, 1000)); s14('14.4', (4047, 10_000, 0)); s14('14.5', (5000, 12_355, 1), (4999, 12_353, 0)); s14('14.6', (M, BLANK, BLANK)); s14('no area'); s14('the largest', (10 ** 11, 247_105_381_467, 10 ** 7)); s14('one square metre', (1, 2, 0), (2, 5, 0), (3, 7, 0)); s14('a half of a km2', (14_999, 37_063, 1), (15_000, 37_066, 2), (M, BLANK, BLANK), (15_001, 37_068, 2))

# {1 Section 15}
ALONE, APPROVED, LATER = 0, 1, 2; W15 = [[1, s, 0] for s in (1, 2, 2, 2, 3, 3, 5, M)] + [[1, 2, 1]]; Z6 = [0] * 6
def s15(name, as_, l, one, two, out): ok(name, ask(15, [as_], l), *one, *two, out)
s15('15.1 alone', ALONE, W15, (1, 3, 2, 0, 1, 1), Z6, 1); s15('15.1 approved', APPROVED, W15, (1, 5, 2, 0, 1, 1), Z6, 1); s15('15.1 later', LATER, W15, (1, 6, 2, 0, 1, 1), Z6, 1); s15('15.2', ALONE, [], Z6, Z6, 0); s15('15.3', APPROVED, [[2, 3, 0]], Z6, (0, 1, 1, 0, 0, 0), 0)
for w in (ALONE, APPROVED, LATER):
    for side in (1, 2):
        for s in (1, 2, 3, 4, 5, M):
            six = [int(s == t) for t in (1, 2, 3, 4, 5, M)]; six[1] = int(s in ((2,), (2, 3), (2, 3, 4, 5))[w]); s15(f'one of side {side} with {s}, with {w}', w, [[side, s, 0]], *((six, Z6) if side == 1 else (Z6, six)), 0); s15(f'one of side {side} with {s} that is out, with {w}', w, [[side, s, 1]], Z6, Z6, 1)
s15('both sides', LATER, [[1, 4, 0], [2, 1, 0], [1, 4, 1], [2, 5, 0], [2, 4, 0]], (0, 1, 0, 1, 0, 0), (1, 2, 0, 1, 1, 0), 1)

# {1 Section 16}  The examples of the rule.
F0 = [[1], [2]]
says('16, la and people', ask(5, [10_001, 3300, 0, 0], F0, [[1, -1, 0, 0]]), 11); says('16, a group of -1 for another village', ask(5, [1700, 3300, 0, 0], F0, [[1, 1, 1, 1], [77, 5, -1, 0]]), 13); s5('16, a village 0 as a row', [0], 0, 0, 1, [NONE] * 5, 0, 0, []); says('16, a village 0 as a key', ask(5, [1700, 3300, 0, 0], F0, [[0, 1, 1, 1]]), 13)
def q6(villages, lists=LISTS, marks=MARKS, W=4, gaps=0): return raw(6, [W, gaps], 1, len(villages), *villages, *([0] if lists is None else [1, len(lists), *(n for w, l in lists for n in [w, *bag(l)])]), *table(marks))
says('16, 11 twice and a mark of 2', q6([11, 11], marks=[[1, 2]]), 12); says('16, a village 0', q6([0]), 13); says('16, 0 and 0', q6([0, 0]), 12); says('16, r of 1,000,001', ask(7, [L], [[1_000_001, 0, 0]]), 13); says('16, also when z is M', ask(7, [L], [[1_000_001, M, 0]]), 13); s7('16, r of 1,000,000', L, [[10 ** 6, 0, -1]], (34, 0))
says('16, low above high with names', classes((NAME, 5, 4, 0), []), 11); says('16, v of -1 with names', classes((NAME, 0, 0, 0), [('high', -1)]), 13); says('16, 1,001 shares', ask(11, [0], [[5]] * 1000 + [[-1]]), 12); says('16, watershed 4 of 3', patterns(3, [(1, 1, [4])]), 13); says('16, also of an opportunity', patterns(3, [(1, 0, [4])]), 13)
says('16, 10^11 + 1', ask(14, [], [[10 ** 11 + 1]]), 13); says('16, last and a word for put', ask(4, [2019, 2020, 'x', LAST, 0], []), 11); says('16, a period of 0 days', ask(4, [2019, 2020, 0, 0, 0], [[2020, 1, 1, 0, 5]]), 13); says('16, of 32', ask(4, [2019, 2020, 0, 0, 0], [[2020, 1, 1, 32, 5]]), 13); says('16, 30 February', ask(4, [2019, 2020, 0, 0, 0], [[2020, 2, 30, 1, 5]]), 13)

# {2 Limits, on both sides}  A word that is no whole number is Argument in the place of an argument and Range in that of a value.
def edges(what, q, low, high, blank, no=13):
    for v in (low, high, *([M] if blank else [])): E.append((f'{what} {v}', ' '.join(map(str, q(v))), ('taken',)))
    for v in ({low - 1, high + 1, M - 1, *([] if blank else [M]), W('x'), W('2.5'), W('23/2')} - {M if blank else None}): says(f'{what} {v}', q(v), no)
Y = [[2020, 1, 1, 5, 5]]
edges('from', lambda v: ask(4, [v, v if v in (1900, 2200) else 2200, 0, 0, 0], []), 1900, 2200, 0, 11); edges('to', lambda v: ask(4, [v if v in (1900, 2200) else 1900, v, 0, 0, 0], []), 1900, 2200, 0, 11); says('from above to', ask(4, [2001, 2000, 0, 0, 0], []), 11); says('101 years', ask(4, [2000, 2100, 0, 0, 0], []), 11); E.append(('100 years', ' '.join(map(str, ask(4, [2001, 2100, 0, 0, 0], []))), ('taken',)))
for i, what in enumerate(('put', 'take', 'gaps')): edges(what + ' of 4', lambda v: ask(4, [2000, 2001, *[0] * i, v, *[0] * (2 - i)], []), 0, 1, 0, 11)
edges('la', lambda v: ask(5, [v, 0, 0, 0], []), 0, 10_000, 0, 11); edges('lb', lambda v: ask(5, [0, v, 0, 0], []), 0, 10_000, 0, 11); edges('need', lambda v: ask(5, [0, 0, v, 0], []), 0, 1, 0, 11); edges('gaps of 5', lambda v: ask(5, [0, 0, 0, v], []), 0, 1, 0, 11)
edges('W of 6', lambda v: ask(6, [v, 0], []), 1, 100_000, 0, 11); edges('gaps of 6', lambda v: ask(6, [1, v], []), 0, 1, 0, 11); edges('l', lambda v: ask(7, [v], []), 0, 10 ** 6, 0, 11); edges('use', lambda v: ask(8, [v, 0, 0, 0], []), 0, 2, 0, 11); edges('low', lambda v: ask(8, [0, v, KEY, 0], []), 0, KEY, 0, 11); edges('high', lambda v: ask(8, [0, 0, v, 0], []), 0, KEY, 0, 11)
edges('top', lambda v: ask(8, [0, 0, 0, v], []), 0, 1, 0, 11); edges('le', lambda v: ask(9, [v, 0], []), 0, 20_015_114, 0, 11); edges('lh', lambda v: ask(9, [0, v], []), 0, 20_015_114, 0, 11); edges('least', lambda v: ask(11, [v], []), 0, 10 ** 6, 0, 11); edges('W of 12', lambda v: ask(12, [v], []), 1, 100_000, 0, 11); edges('with', lambda v: ask(15, [v], []), 0, 2, 0, 11)
edges('year of a period', lambda v: ask(4, [2000, 2001, 0, 0, 0], [[v, 12, 31, 1, 5]]), 1900, 2201, 0); edges('month', lambda v: ask(4, [2000, 2001, 0, 0, 0], [[2020, v, 1, 1, 5]]), 1, 12, 0); edges('day', lambda v: ask(4, [2000, 2001, 0, 0, 0], [[2020, 1, v, 1, 5]]), 1, 31, 0); edges('length', lambda v: ask(4, [2000, 2001, 0, 0, 0], [*Y, [2020, 2, 1, v, 5]]), 1, 31, 0)
edges('value', lambda v: ask(4, [2000, 2001, 0, 0, 0], [*Y, [2020, 2, 1, 1, v]]), -KEY, KEY, 1); edges('row', lambda v: ask(5, [0, 0, 0, 0], [[1], [v]]), -KEY, KEY, 1); edges('key of the census', lambda v: ask(5, [0, 0, 0, 0], [[1]], [[1, 1, 1, 1], [v, 1, 1, 1]]), 1, KEY, 0)
for j, f in enumerate('pab'): edges(f, lambda v: ask(5, [0, 0, 0, 0], [[1]], [[1, 1, 1, 1], [2, *[5] * j, v, *[5] * (2 - j)]]), 0, 10 ** 8, 1)
edges('village of 6', lambda v: q6([5, v]), 1, KEY, 0); edges('mark', lambda v: q6([5], marks=[[1, 1], [2, v]]), 0, 1, 1);
for what, q in (('a list', lambda v: q6([5], [(1, [5]), (v, [5])])), ('a mark', lambda v: q6([5], marks=[[1, 1], [v, 1]]))):
    for v in (1, 100_001, 10 ** 9 + 1, 10 ** 30): E.append((f'key {v} of {what}', ' '.join(map(str, q(v))), ('taken',)))
    for v in (0, -1, M, W('x'), W('1.5')): says(f'key {v} of {what}', q(v), 13)
for v in (0, -1, M, 10 ** 30, -10 ** 30): E.append((f'entry {v} of a list', ' '.join(map(str, q6([5], [(1, [5, v])]))), ('taken',)))
for v in ('x', '23/2', '1.0'): says(f'entry {v} of a list', q6([5], [(1, [5, v])]), 13); says(f'entry {v} of a pattern', patterns(3, [(1, 1, [1, v])]), 13)
edges('r', lambda v: ask(7, [0], [[v, 1, 1]]), 0, 10 ** 6, 1); edges('z', lambda v: ask(7, [0], [[1, v, 1]]), 0, 10 ** 6, 1); edges('t', lambda v: ask(7, [0], [[1, 1, 1], [1, 1, v]]), -1, 1, 1); edges('v', lambda v: classes((0, 0, 0, 0), [('x', 1), ('y', v)]), 0, KEY, 1); edges('e', lambda v: ask(9, [0, 0], [[v, 1]]), 0, 20_015_114, 1); edges('h', lambda v: ask(9, [0, 0], [[1, v]]), 0, 20_015_114, 1)
edges('share', lambda v: ask(11, [0], [[1], [v]]), 0, 10 ** 6, 1); edges('number of a pattern', lambda v: patterns(3, [(1, 1, [1]), (v, 1, [1])]), 1, KEY, 0); edges('kind of a pattern', lambda v: patterns(3, [(1, 1, [1]), (2, v, [1])]), 0, 1, 0); edges('watershed of a pattern', lambda v: patterns(3, [(1, 1, [1]), (2, 0, [1, v])]), 1, 3, 0)
for j in range(4): edges(f'group {j}', lambda v: ask(13, [], [[1, 1, 1, 1], [*[1] * j, v, *[1] * (3 - j)]]), 0, 10 ** 7, 1)
edges('area', lambda v: ask(14, [], [[1], [v]]), 0, 10 ** 11, 1); edges('side', lambda v: ask(15, [0], [[1, 1, 0], [v, 1, 0]]), 1, 2, 0); edges('status', lambda v: ask(15, [0], [[1, 1, 0], [1, v, 0]]), 1, 5, 1); edges('out', lambda v: ask(15, [0], [[1, 1, 0], [1, 1, v]]), 0, 1, 0)
says('a pattern without a list', patterns(3, [(1, 1, M)]), 13)
for y, m, d in ((2020, 2, 30), (2019, 2, 29), (1900, 2, 29), (2100, 2, 29), (2020, 4, 31), (2020, 6, 31), (2020, 9, 31), (2020, 11, 31)): says(f'no date {y}-{m}-{d}', ask(4, [2019, 2020, 0, 0, 0], [[y, m, d, 1, 5]]), 13); E.append((f'the day before {y}-{m}-{d}', ' '.join(map(str, ask(4, [2019, 2020, 0, 0, 0], [[y, m, d - 1, 1, 5]]))), ('taken',)))
for a, n, b in (((2020, 12, 31), 1, (2021, 1, 1)), ((2020, 2, 28), 2, (2020, 3, 1)), ((2019, 2, 28), 1, (2019, 3, 1)), ((2020, 1, 31), 31, (2020, 3, 2)), ((2019, 12, 15), 31, (2020, 1, 15)), ((2020, 4, 30), 1, (2020, 5, 1))):
    E.append((f'{n} days from {a}, then {b}', ' '.join(map(str, ask(4, [2019, 2020, 0, 0, 0], [[*a, n, 1], [*b, 1, 1]]))), ('taken',))); says(f'{n} days from {a} and the same day', ask(4, [2019, 2020, 0, 0, 0], [[*a, n + 1, 1], [*b, 1, 1]]), 13) if n < 31 else None
says('the later period first', ask(4, [2019, 2020, 0, 0, 0], [[2020, 5, 1, 1, 1], [2020, 4, 1, 1, 1]]), 13); says('the third too early', ask(4, [2019, 2020, 0, 0, 0], [[2020, 1, 1, 1, 1], [2020, 4, 1, 1, 1], [2020, 3, 1, 1, 1]]), 13)
# Sizes. What is longer than a list of 10,000 or 1,000, a text of 1,000 signs, or a bag of 100,000.
ten = [[1900 + i // 372, 1 + i // 31 % 12, 1 + i % 31, 1, 1] for i in range(12_000)]; ten = [p for p in ten if p[2] <= 28][:10_001]
E.append(('10,000 periods', ' '.join(map(str, ask(4, [1900, 1900, 0, 0, 0], ten[:10_000]))), ('taken',))); says('10,001 periods', ask(4, [1900, 1900, 0, 0, 0], ten), 12); says('and one of them wrong', ask(4, [1900, 1900, 0, 0, 0], [*ten[:10_000], [0, 0, 0, 0, 0]]), 12)
s3('a stamp of 1,000 signs', ['5-7-2019' + ' ' * 992], 2019); says('of 1,001', works([('5-7-2019' + ' ' * 993, M)]), 12); says('a kind of 1,001', works([(M, 'x'), (M, ' ' * 1001)]), 12); says('a name of 1,001', classes((1, 0, 0, 0), [('x' * 1001, 1)]), 12); s8('a name of 1,000', (0, 0, 0, 0), [('high' + '-' * 996, 1)], 1)
says('a settlement of 1,001', records([('x' * 1001, M)]), 12); says('a type of 1,001', records([('x', M), ('x', 'y' * 1001)]), 12); s10('texts of 1,000', [('x' * 1000, 'y' * 1000), ('x' * 999, M)], (2, 1), (2, 1)); s10('1,000 signs of more than one byte', [('\U0001f600' * 1000, M)], (1,), (1,))
s6('a list of 100,000', 1, SKIP, [(1, [*range(1, 100_001)])], MARKS, [100_000], (1, 0, 0, 0), (1, 1, 1)); says('of 100,001', q6([1], [(1, [1] * 100_001)]), 12); s12('a pattern in 100,000', 2, [(1, 1, [1] * 99_999 + [2])], 1, 1, 1); says('in 100,001', patterns(2, [(1, 1, [1] * 100_001)]), 12)
says('a village asked for twice, far apart', q6([5, *range(6, 5000), 5]), 12); says('M asked for twice', q6([M, M]), 12); says('M asked for once', q6([M]), 13); says('two words that are no numbers', q6(['x', 'x']), 13)
# {2 Two reasons}  Each pair of neighbours in the order of the refusals.
says('argument before size, 3 has none; 4', ask(4, [2001, 2000, 0, 0, 0], ten), 11); says('argument before size, 6', q6([5, 5], W=0), 11); says('argument before size, 8', classes((3, 0, 0, 0), [('x' * 1001, 1)]), 11); says('argument before size, 11', ask(11, [-1], [[1]] * 1001), 11); says('argument before size, 12', patterns(0, [(1, 1, [1] * 100_001)]), 11)
says('size before range, 6', q6([0, 0]), 12); says('size before range, 8', classes((0, 0, 0, 0), [('x' * 1001, -1)]), 12); says('size before range, 11', ask(11, [0], [[-1]] * 1001), 12); says('size before range, 12', patterns(1, [(0, 5, [7] * 100_001)]), 12); says('argument before range, 5', ask(5, [0, 0, 2, 0], [[KEY + 1]]), 11); says('argument before range, 7', ask(7, [-1], [[-1, 0, 0]]), 11)
says('argument before range, 9', ask(9, [0, -1], [[-1, 0]]), 11); says('argument before range, 14 has none; 15', ask(15, [3], [[0, 0, 0]]), 11); says('argument before range, 4', ask(4, [1899, 1900, 0, 0, 0], [[0, 0, 0, 0, 0]]), 11)
# {2 One share missing alone}
for i, rest in enumerate(((3, 50, 2, 30, 1, M), (3, 50, 1, 20, 2, M), (2, 30, 1, 20, 3, M))): ok(f'share {i + 1} of 3 missing alone', ask(11, [0], [[M if j == i else v] for j, v in enumerate((200_000, 300_000, 500_000))]), M, 4, M, 4, M, 4, *(v * 100 if j % 2 and v != M else v for j, v in enumerate(rest)))
# {2 A fault in one table, beside an absent one}
says('no census, a wrong row', ask(5, [0, 0, 0, 0], [[KEY + 1]]), 13); says('no lists, a wrong mark', q6([5], None, [[1, 7]]), 13); says('no marks, a wrong key of a list', q6([5], [(0, [5])], None), 13); says('no villages, a wrong mark', q6([], LISTS, [[1, 7]]), 13)

# {1 Which lines are a question}
for name, l in (('nothing', ''), ('a word', 'x'), ('no such section', '2 0 0 0 0 0 1 0 0 0'), ('section 16', '16 0 0 0 0 0 1 0 0 0'), ('section 1', '1 0 0 0 0 0 1 0 0 0'), ('a section that is no number', '3.0 0 0 0 0 0 1 0 0 0'), ('too short', '3 0 0 0 0 0 1 0 0'), ('a word more', '3 0 0 0 0 0 1 0 0 0 0'),
                ('an argument in section 3', '3 1 0 0 0 0 1 0 0 0'), ('in section 10', '10 1 0 0 0 0 1 0 0 0'), ('in section 13', '13 1 0 0 0 0 1 0 0 0'), ('in section 14', '14 0 0 0 0 1 1 0 0 0'), ('a fifth in section 5', '5 0 0 0 0 1 1 0 0 0'), ('a third in section 6', '6 1 0 1 0 0 1 0 0 0'), ('a second in section 7', '7 0 1 0 0 0 1 0 0 0'),
                ('a fifth in section 8', '8 0 0 0 0 1 1 0 0 0'), ('a third in section 9', '9 0 0 1 0 0 1 0 0 0'), ('a second in section 11', '11 0 1 0 0 0 1 0 0 0'), ('in section 12', '12 1 1 0 0 0 1 0 0 0'), ('in section 15', '15 0 1 0 0 0 1 0 0 0'), ('an unused argument that is a word', '7 0 x 0 0 0 1 0 0 0'),
                *((f'no table 1 in section {k}', f'{k} {2000 if k == 4 else 1} {2000 if k == 4 else 0} 0 0 0 0 0 0' if k not in (3, 10, 13, 14) else f'{k} 0 0 0 0 0 0 0 0') for k in (3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15)), ('a table 2 in section 7', '7 0 0 0 0 0 1 0 1 0 0'), ('a table 3 in section 5', '5 0 0 0 0 0 1 0 0 1 0'), ('a table 3 in section 12', '12 1 0 0 0 0 1 0 0 1 0'),
                ('a table that is 2', '7 0 0 0 0 0 2 0 0 0'), ('a count below 0', '7 0 0 0 0 0 1 -1 0 0'), ('a count that is M', f'7 0 0 0 0 0 1 {M} 0 0'), ('a count that is a word', '7 0 0 0 0 0 1 x 0 0'), ('a line too few', '7 0 0 0 0 0 1 2 1 1 1 0 0'), ('a line too many', '7 0 0 0 0 0 1 1 1 1 1 1 1 1 0 0'), ('a count that is far too large', f'7 0 0 0 0 0 1 {10 ** 30} 0 0'),
                ('a text too short', '3 0 0 0 0 0 1 1 5 97 97 0 0 0'), ('a length below 0', f'3 0 0 0 0 0 1 1 -1 {M} 0 0'), ('a length of M - 1', f'3 0 0 0 0 0 1 1 {M - 1} {M} 0 0'), ('a length that is a word', f'3 0 0 0 0 0 1 1 x {M} 0 0'), ('bytes that are no ASCII', '\u0663 0 0 0 0 0 1 0 0 0'), ('a plus sign', '+3 0 0 0 0 0 1 0 0 0'), ('a comma', '3,0 0 0 0 0 1 0 0 0')): E.append((name, l, '2'))
for c in (0, 0xd7ff, 0xe000, 0x10ffff): E.append((f'the sign {c}', f'3 0 0 0 0 0 1 1 1 {c} {M} 0 0', f'0 {M} 6 0')); E.append((f'the sign {c} in a type', f'10 0 0 0 0 0 1 1 {M} 1 {c} 0 0', '0 1 1 1'))
for c in (-1, 0xd800, 0xdfff, 0x110000, M, 'x', 10 ** 30): E.append((f'no sign {c}', f'3 0 0 0 0 0 1 1 1 {c} {M} 0 0', '2')); E.append((f'no sign {c} in a kind', f'3 0 0 0 0 0 1 1 {M} 2 97 {c} 0 0', '2')); E.append((f'no sign {c} in a name', f'8 0 0 0 0 0 1 1 5 1 {c} 0 0', '2')); E.append((f'no sign {c} in a type', f'10 0 0 0 0 0 1 2 {M} {M} {M} 1 {c} 0 0', '2'))
for name, l in (('tabs and many blanks', '\t13  0 0 0\t0 0 1 1  5 0 0 0 0 0 '), ('zeros in front', '013 -0 0 00 0 0 01 1 05 0 0 0 0 0'), ('a return at the end', '13 0 0 0 0 0 1 1 5 0 0 0 0 0\r')): E.append((name, l, '0 1 0 1 0 0 0'))

# {1 Words that are near those of the rule}  Only the words of the rule mean something: in section 3 the names of months and kinds, in section 8 three classes and
# "no data", in section 10 "na", "n/a" and "no data". No other word stands for a missing one, for a class or for a kind.
NEAR = ['null', 'NULL', 'nil', 'none', 'None', 'unknown', 'undefined', 'others', 'other', 'n.a.', 'n.a', 'n a', 'nan', 'NaN', '#N/A', '#na', 'n/k', 'nk', 'n\\a', 'nna', 'naa', 'n//a', 'not available', 'not applicable', 'not known', 'not specified',
        'missing', 'blank', 'empty', 'void', 'default', 'no', 'no name', 'no value', 'no info', 'no-date', 'nodata', 'no datas', 'data', 'nothing', '?', '.', '0', '-1', '-9999', '--1', 'x', 'xx', 'tbd', 'test', 'false', 'inf', 'unidentified', 'Un Identified',
        'no answer', "don't know", 'nahi', '\u2013', '\u2014', '\u2212', '"', "''", '()', '[]', '{}', '/', ',', '*', 'high low', '\u0928\u0939\u0940\u0902']
CLASSES = ['h', 'm', 'l', 'hi', 'med', 'mid', 'lo', 'higher', 'highest', 'lower', 'lowest', 'very high', 'very low', 'moderate', 'average', 'good', 'bad', 'poor', 'fair', 'excellent', 'green', 'yellow', 'red', 'normal', 'severe', '1', '2', '3', '100', '66', '33', 'a', 'b', 'c', 'yes', 'no', 'medium high', 'medium-low', 'low medium', 'high.', 'high (1)', 'highly', 'medium/high']
WORKS = ['soil and water conservation', 'land restoration', 'plantations', 'irrigation on farms', 'other farm works', 'off-farm livelihood', 'community assets', 'swc', 'agri', 'agri impact', 'agri impact hh', 'agri impact community', 'agri impact hh community', 'agri impact hh , community', 'agriculture impact hh, community',
         'plantation works', 'tree plantation', 'afforestation', 'irrigation', 'irrigation site level', 'irrigation site level rwh', 'irrigation site level non-rwhs', 'livelihood', 'household livelihoods', 'households livelihood', 'house hold livelihood', 'hh livelihood', 'others hh', 'others', 'other hh, community', 'others community', 'others hh community', 'swc landscape', 'swc landscape level', 'swc landscape level impacts', '1', '2', '7']
s3('near words as a stamp', [*NEAR, 'today', 'now', 'tomorrow', 'yesterday', 'epoch', 'jan', '2019', '19', '1-2019', 'jan-2019', '2019-jan', '43651', '1562300000', '20190705', '2019-W27-5', '2019-186'], *[NO_NAME] * (len(NEAR) + 16)); kinds('near words as a kind', NEAR, *[0] * len(NEAR)); kinds('words like a kind', WORKS, *[0] * len(WORKS))
for w in [*NEAR, *CLASSES]:
    s8(f'{w!r} is no class', (NAME, 0, 0, IN), [(w, 5), (w, M)], NO_NAME, NO_NAME); s8(f'{w!r} does not lead to the number', (EITHER, 0, 0, IN), [(w, 5)], NO_NAME)
for w in [*NEAR, 'na na', 'na.', 'n/a.', '(na)', 'no data.', 'no data found', 'data no', 'nadata', 'high', 'low', 'settlement', 'unnamed', 'anonymous']:
    if w not in ('nodata', 'no data'): s10(f'{w!r} is a name', [(w, M), (M, M), (w.upper(), M)], (1, 2, 1), (1, 2)); s10(f'{w!r} is a type', [('a', M), ('a', w), ('a', 'na')], (2, 1, 2), (2, 1))
for w in ('-', '--', ' - - ', '_', '\t', '\r\n', '-NA-', 'Na', 'nA ', 'N/a', '-n/A', 'No_data', 'NO\nDATA', 'no--data'): s10(f'{w!r} is none', [(w, M), (M, M), ('a', w), ('a', M)], (2, 2, 1, 1), (3, 1))
for w in ('-', '--', ' _ ', '\t', 'no_data', 'NO--DATA'): s8(f'{w!r} is blank', (EITHER, 0, 9, OUT), [(w, 5), (w, M)], 2, BLANK)
for w in ('na', 'n/a', '-na', 'N/A '): s8(f'{w!r} is a wrong name', (EITHER, 0, 9, OUT), [(w, 5)], NO_NAME); s3(f'{w!r} is no date', [w], NO_NAME)
s3('each two digits', [f'1-1-{y:02}' for y in range(100)], *range(2000, 2100)); s3('and with a name', [f'1-Jan-{y:02}' for y in range(100)], *range(2000, 2100))
Y4 = [1899, 1900, 1901, 1904, 1950, 1960, 1968, 1969, 1970, 1971, 1980, 1999, 2000, 2001, 2005, 2006, 2019, 2037, 2038, 2039, 2049, 2050, 2068, 2069, 2070, 2099, 2100, 2101, 2199, 2200, 2201, 2999, 3000, 9999, 0, 1, 19, 70, 99, 1000, 1582, 1752, 1800]
for f in ('{:04}-1-1', '{:04}/12/31', '1-1-{:04}', '31-dec-{:04}'): s3(f'years that a computer likes, {f}', [f.format(y) for y in Y4], *[y if 1900 <= y <= 2200 else NO_NAME for y in Y4])
s3('days that a computer likes', ['1970-01-01', '1969-12-31', '2038-01-19', '1904-01-01', '1900-01-00', '1899-12-30', '2000-01-01', '1-1-1', '11-11-11', '01-01-1970', '0-0-0', '00-00-0000', '1-1-1900'], 1970, 1969, 2038, 1904, NO_NAME, NO_NAME, 2000, NO_NAME, 2011, 1970, NO_NAME, NO_NAME, 1900)

# {1 Numbers that other programs take for a mark, and long lists that are not all alike}  Here only M is one.
SIGNS = [-1, -99, -999, -9999, -32768, -2 ** 29, 99, 127, 128, 255, 999, 9999, 32767, 65535, 65536, 99_999, 100_000, 123_456, 888_888, 999_998, 999_999, 1_000_000, 9_999_999, 12_345_678, 99_999_999, 2 ** 29, 999_999_998]
for v in SIGNS:
    season(f'a value {v}', (2020, 2020), (START, SUM, STRICT), [[2020, 7, 1, 3, v]], {(2020, 'K'): (v, 1, 1, 3)}); season(f'a last value {v}', (2020, 2020), (START, LAST, SKIP), [[2020, 7, 1, 3, v], [2020, 7, 5, 3, M]], {(2020, 'K'): (v, 1, 2, 3)})
    if 0 < v <= 10 ** 8: s5(f'village {v}', [v, M, v], ONE, SKIP, 1, (1, v, v, 0, 0), 1, 1, [(v, 1)], [[v, v, v, 0]])
    if v > 0: s6(f'village {v} in a list', 1, SKIP, [(1, [v])], MARKS, [v], (1, 0, 0, 0), (1, 1, 1)); s8(f'number {v}', (NUMBER, v, v, OUT), [(M, v), (M, v - 1), (M, v + 1)], 2, 3, 1); s12(f'pattern {v}', 1, [(v, 1, [1]), (v, 1, [1])], 1, 1); s14(f'area {v}', (v, (v * 390_625_000 * 2 + 158_080_329) // (2 * 158_080_329), (v + 5000) // 10_000))
for n in (101, 1001, 100_001):
    for i in (0, n // 2, n - 1):
        l = [[1, 100, 5, 5]] * n; l[i] = [1, 100, 5, 6]; s5(f'line {i} of {n} differs', [1], BOTH, SKIP, 0, [DIFFER] * 5, 0, 1, [(1, DIFFER)], l); rows = [M] * n; rows[i] = 2; s5(f'row {i} of {n} has a number', rows, BOTH, SKIP, n - 1, (1, 1000, 171, 331, 498), 1, 1, [(2, 2)])
        s12(f'line {i} of {n} is a stress', 2, [(1 + j % 7, int(j == i), [1 + j % 2]) for j in range(n)], 1, *([1, 0] if i % 2 == 0 else [0, 1])); g = [[0, 0, 0, 0]] * n; g[i] = [0, 0, 1, 0]; ok(f'settlement {i} of {n}', ask(13, [], g), *(x for j in range(n) for x in ((1, 0, 0, 0, 1, 0) if j == i else (M, 5, 0, 0, 0, 0))))
        st = [[1 + j % 2, (1, 2, 3, 4, 5, M)[j % 6], int(j == i)] for j in range(n)]; c = lambda s, *t: sum(a == s and b in t and not o for a, b, o in st); s15(f'record {i} of {n} is out', APPROVED, st, [c(1, 1), c(1, 2, 3), c(1, 3), c(1, 4), c(1, 5), c(1, M)], [c(2, 1), c(2, 2, 3), c(2, 3), c(2, 4), c(2, 5), c(2, M)], 1)
    names = [f's {j * 7919 % n:06d}' for j in range(n)]; s10(f'{n} settlements', [(x, M) for x in names], [j * 7919 % n + 1 for j in range(n)], [next_ + 1 for next_ in sorted(range(n), key=lambda j: j * 7919 % n)]); s10(f'{n} records of three', [('abc'[j % 3], M) for j in range(n)], [j % 3 + 1 for j in range(n)], (1, 2, 3))
    far = [1000 + j * 3 for j in range(n)]; one = far[n // 2]; full = [1000, 171, 331]
    for gaps in (SKIP, STRICT):
        s5(f'one village of {n} is known, gaps {gaps}', far, BOTH, gaps, 0, (1, 1000, 171, 331, 498) if gaps else [NO_LINE] * 5, 1, n, [(v, 2 if v == one else NO_LINE) for v in far], [[one, *full]])
        s5(f'one village of {n} is missing, gaps {gaps}', far, BOTH, gaps, 0, [(n - 1) * f for f in (1, 1000, 171, 331, 498)] if gaps else [BLANK] * 5, n - 1, n, [(v, BLANK if v == one else 2) for v in far], [[v, *full[:2], M if v == one else 331] for v in far])

# {1 The ends of each range, with an answer that depends on the number}  The least number, the next one, the one before the largest and the largest; and for large
# ranges each power of ten with its neighbours, so that a slip that begins at some size shows. A first day before 1 July 1900 or after 30 June 2201 is in no season
# that can be asked for, so there the ends of the dates have no such answer.
def ends(low, high): return sorted({low, low + 1, high - 1, high})
def sizes(low, high): return sorted({v for v in (*ends(low, high), *(s * 10 ** k + j for k in range(18) for j in (-1, 0, 1) for s in (1, -1))) if low <= v <= high})
def near(low, high, *l): return sorted({v for v in (*ends(low, high), *(u + j for u in l for j in (-1, 0, 1))) if low <= v <= high})
def r_(a, b): return (2 * a + b) // (2 * b)  # a / b + 1/2, and the largest whole number that is not above it
# Section 3: a year, and texts of 1,000 characters where the last one counts.
for y in ends(1900, 2200): s3(f'the year {y} in each form', [f'{y}-6-15', f'{y}/06/15', f'15-6-{y}', f'15-JUN-{y}', f'{y}-06-15T1'], *[y] * 5)
for n in (999, 1000):
    s3(f'the last of {n} signs is a digit', [' ' * (n - 8) + '5-7-2019', ' ' * (n - 8) + '5-7-201x', ' ' * (n - 6) + '5-7-19'], 2019, NO_NAME, 2019)
    for i, k in enumerate(KINDS, 1): kinds(f'kind {i} with {n} signs', [' ' * (n - len(k)) + k, k + '-' * (n - len(k)), k + ' ' * (n - len(k) - 1) + 'x', ' ' * (n - len(k)) + k[:-1] + '.'], i, i, 0, 0)
    for i, k in enumerate(('high', 'medium', 'low'), 1): s8(f'{k} with {n} signs', (NAME, 0, 0, IN), [(' ' * (n - len(k)) + k, 5), (k + '-' * (n - len(k)), 5), (k + ' ' * (n - len(k) - 1) + 'x', 5)], i, i, NO_NAME)
    s10(f'the last of {n} signs decides', [('a' * (n - 1) + 'c', M), ('a' * (n - 1) + 'b', M), ('a' * (n - 1), M), ('b', 'a' * (n - 1) + 'c'), ('b', 'a' * (n - 1) + 'b')], (3, 2, 1, 5, 4), (3, 2, 1, 5, 4))
SIGNS_ = [0, 1, 0xD7FE, 0xD7FF, 0xE000, 0xE001, 0x10FFFE, 0x10FFFF]
for v in SIGNS_: s3(f'the sign {v}', [chr(v), '5-7-2019' + chr(v), '5-7-2019 ' + chr(v)], NO_NAME, NO_NAME, 2019); s8(f'the sign {v} in a class', (EITHER, 0, 0, IN), [(chr(v), 5), ('high' + chr(v), 5)], NO_NAME, NO_NAME); kinds(f'the sign {v} in a kind', [chr(v), 'plantation' + chr(v)], 0, 0)
s10('the signs at the ends as settlements', [(chr(v), M) for v in reversed(SIGNS_)], range(8, 0, -1), range(8, 0, -1)); s10('and as types', [('a', chr(v)) for v in reversed(SIGNS_)], range(8, 0, -1), range(8, 0, -1))
# Section 4.
def of_day(y, m): return (y, 'K') if 7 <= m <= 10 else (y, 'R') if m >= 11 else (y - 1, 'R') if m <= 2 else (y - 1, 'Z')
for y in ends(1900, 2200):
    for m, d in ((7, 1), (10, 31), (11, 1), (12, 31), (1, 1), (2, 28), (3, 1), (6, 30)):
        at = y if m >= 7 else y + 1
        for put in (START, DAYS): season(f'only the year {y}, with {at}-{m}-{d}, put {put}', (y, y), (put, SUM, STRICT), [[at, m, d, 1, 7]], {of_day(at, m): (7, 1, 1, 1)})
for a, b in ((1900, 1901), (1900, 1998), (1900, 1999), (1901, 2000), (2101, 2200), (2102, 2200), (2199, 2200)): season(f'from {a} to {b}', (a, b), (START, SUM, STRICT), [[a, 7, 1, 31, 5], [b, 7, 1, 31, 6], [b + 1, 6, 30, 1, 8]], {(a, 'K'): (5, 1, 1, 31), (b, 'K'): (6, 1, 1, 31), (b, 'Z'): (8, 1, 1, 1)})
for m in range(1, 13):
    long = (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[m - 1]
    for d in (1, 2, long - 1, long): season(f'the day 2021-{m}-{d}', (2020, 2021), (START, SUM, STRICT), [[2021, m, d, 1, 9]], {of_day(2021, m): (9, 1, 1, 1)})
for v in sizes(-KEY, KEY):
    season(f'the value {v}', (2020, 2020), (START, SUM, STRICT), [[2020, 7, 1, 3, v]], {(2020, 'K'): (v, 1, 1, 3)}); season(f'the last value {v}', (2020, 2020), (START, LAST, STRICT), [[2020, 7, 1, 3, 4], [2020, 7, 4, 3, v]], {(2020, 'K'): (v, 2, 2, 6)})
    season(f'a third and two thirds of {v}', (2020, 2020), (DAYS, SUM, STRICT), [[2020, 10, 31, 3, v]], {(2020, 'K'): (r_(v, 3), 1, 1, 1), (2020, 'R'): (r_(2 * v, 3), 1, 1, 2)}); season(f'{v} over 31 days', (2020, 2020), (DAYS, SUM, STRICT), [[2020, 10, 31, 31, v]], {(2020, 'K'): (r_(v, 31), 1, 1, 1), (2020, 'R'): (r_(30 * v, 31), 1, 1, 30)})
for n in (1, 2, 9999, 10_000):
    days = [(1900 + i // 336, 1 + i // 28 % 12, 1 + i % 28) for i in range(186, 186 + n)]; last = days[-1][0]; where = [of_day(y, m) for y, m, _ in days]
    season(f'{n} periods', (max(1900, last - 1), last), (START, SUM, STRICT), [[*d, 1, 1 + i % 5] for i, d in enumerate(days)], {s: (sum(1 + i % 5 for i, t in enumerate(where) if t == s), *[where.count(s)] * 3) for s in set(where)})
# Section 5: people of villages of each size, just above the limits and not; the limits themselves; numbers of villages.
def small_villages():
    for p in range(1, 13):
        for a in range(p + 1):
            for b in range(p - a + 1):
                level = int(100 * a > 17 * p) + int(100 * b > 33 * p)
                s5(f'{p} people, {a} and {b}', [1], BOTH, SKIP, 0, (1, p, a, b, p - a - b) if level == 2 else (0, 0, 0, 0, 0), 1, 1, [(1, level)], [[1, p, a, b]]); s5(f'{p} people, {a} and {b}, one', [1], ONE, STRICT, 0, (1, p, a, b, p - a - b) if level else (0, 0, 0, 0, 0), 1, 1, [(1, level)], [[1, p, a, b]])
small_villages()
def village(p, a, b, la=1700, lb=3300):
    level = int(10_000 * a > la * p) + int(10_000 * b > lb * p); good = 0 < p and a + b <= p
    for need in (BOTH, ONE): s5(f'{p} people, {a} and {b}, limits {la} and {lb}, need {need}', [1], need, SKIP, 0, [NONE] * 5 if not good else (1, p, a, b, p - a - b) if level == 2 or level == 1 and need == ONE else [0] * 5, int(good), 1, [(1, level if good else NONE)], [[1, p, a, b]], la, lb)
for p in sizes(0, 10 ** 8):
    a, b = 17 * p // 100, 33 * p // 100  # the most that are not above the limits
    for i, j in {(a, b), (a + 1, b), (a, b + 1), (a + 1, b + 1), (p, 0), (0, p), (p - 1, 1), (1, p - 1), (p, 1), (0, 0), (p // 2, p - p // 2)}:
        if 0 <= i <= 10 ** 8 and 0 <= j <= 10 ** 8: village(p, i, j)
for v in ends(0, 10_000):
    for s in near(0, 10_000, v): village(10_000, s, 0, v, 10_000); village(10_000, 0, s, 10_000, v)
    village(10 ** 8, v * 10_000, 0, v, 10_000); village(10 ** 8, 0, v * 10_000, 10_000, v)
    if v < 10_000: village(10 ** 8, v * 10_000 + 1, 0, v, 10_000); village(10 ** 8, 0, v * 10_000 + 1, 10_000, v)
for v in sizes(-KEY, KEY): s5(f'the row {v}', [v, 7], BOTH, SKIP, int(v < 1), *(((2, 2000, 342, 662, 996), 2, 2, [(v, 2), (7, 2)]) if v > 0 and v != 7 else ((1, 1000, 171, 331, 498), 1, 1, [(7, 2)])), [[7, 1000, 171, 331], *([[v, 1000, 171, 331]] if v > 0 else [])])
# Section 6: watersheds up to W, and villages.
for w in near(1, 100_000, 10, 100, 1000, 10_000):
    s6(f'the last of {w} watersheds', w, SKIP, [(w, [5]), (w + 1, [6])], [[w, 1], [w + 1, 1]], [5, 6], (1, 0, 1, w - 1), (1, 1, 1), (NONE, 0, 0)); s6(f'the last of {w} watersheds has 0', w, STRICT, [(w, [5])], [[w, 0]], [5], (0, 1, 0, w - 1), (0, 1, 1)); s12(f'the last of {w} watersheds in a list', w, [(3, 1, [w]), (4, 1, [1, w])], 2, *([2] if w == 1 else [1, *[0] * (w - 2), 2]))
for v in sizes(1, KEY): s6(f'the village {v}', 2, STRICT, [(1, [v, v + 1]), (2, [v])], MARKS, [v, *([v - 1] if v > 1 else [])], (1, 0, int(v > 1), 0), (1, 2, 2), *([(NONE, 0, 0)] if v > 1 else []))
s6('a list of 0', 1, STRICT, [(1, [])], MARKS, [1], (0, 0, 1, 0), (NONE, 0, 0))
for n in (0, 1, 2, 99_999, 100_000):
    if n: s6(f'a list of {n}', 1, STRICT, [(1, [*range(1, n + 1)])], MARKS, [n, n + 1], (1, 0, 1, 0), (1, 1, 1), (NONE, 0, 0))
    s12(f'the last of {n} in a pattern', 2, [(1, 1, [1] * (n - 1) + [2] if n else [])], 1, int(n > 1), int(n > 0))
# Sections 7, 8 and 9: the limits and the numbers at their ends, each with its neighbours.
def fish(l, r, z, t): return (34 * (r > l) + 33 * (z > l) + 33 * (t >= 0), int(r > l and z > l and t >= 0))
for l in near(0, 10 ** 6, 300_000):
    q = [[r, z, t] for r in near(0, 10 ** 6, l) for z in near(0, 10 ** 6, l) for t in (-1, 0, 1)]; s7(f'fish with the limit {l}', l, q, *(fish(l, *x) for x in q))
q = [[r, z, t] for v in sizes(0, 10 ** 6) for r, z in ((v, v), (v, 10 ** 6), (10 ** 6, v), (v, 0), (0, v)) for t in (-1, 0, 1)]; s7('fish with shares of each size', L, q, *(fish(L, *x) for x in q))
def by_number(v, low, high, top): return 3 if v < low else 1 if v > high or v == high and top == IN else 2
for low in sizes(0, KEY):
    for high in (h for h in (*ends(0, KEY), low, low + 1) if low <= h <= KEY):
        for top in (IN, OUT): l = near(0, KEY, low, high); s8(f'numbers with {low}, {high} and top {top}', (NUMBER, low, high, top), [(M, v) for v in l], *(by_number(v, low, high, top) for v in l)); s8(f'and without a name, {low}, {high}, {top}', (EITHER, low, high, top), [('', v) for v in l], *(by_number(v, low, high, top) for v in l))
FAR = 20_015_114
def schools(le, lh, e, h): return 3 if e > le and h > lh else 1 if e < le and h < lh else 2
for le in near(0, FAR, 2000):
    for lh in near(0, FAR, 8000): l = [[e, h] for e in near(0, FAR, le) for h in near(0, FAR, lh)]; s9(f'distances with {le} and {lh}', le, lh, l, *(schools(le, lh, *x) for x in l))
l = [x for d in (*sizes(0, FAR), 999_000) for x in ([d, d], [d, 0], [0, d], [d, FAR], [FAR, d])]; s9('distances of each size', 2000, 8000, l, *(schools(2000, 8000, *x) for x in l))
# Section 11: a share, the least rest that is shown, and how many shares there are.
def left(least, sum_): rest = 10 ** 6 - sum_; return (r_(rest, 100), int(rest > least), int(rest < -least))
for least in near(0, 10 ** 6, 5000):
    for v in near(0, 10 ** 6, least, 10 ** 6 - least): s11(f'one share {v}, least {least}', least, [v], left(least, v), (1, r_(v, 100))); s11(f'a share {v} beside all, least {least}', least, [v, 10 ** 6], left(least, v + 10 ** 6), *([(1, 10_000), (2, 10_000)] if v == 10 ** 6 else [(2, 10_000), (1, r_(v, 100))]))
for v in sizes(0, 10 ** 6): s11(f'the share {v}', 5000, [v, 0], left(5000, v), (1, r_(v, 100)), (2, 0))
for n in (1, 2, 998, 999, 1000): s11(f'the last of {n} shares is the largest', 0, [7] * (n - 1) + [10 ** 6], left(0, 10 ** 6 + 7 * (n - 1)), (n, 10_000), *((i, 0) for i in range(1, n))); s11(f'the last of {n} shares is M', 0, [7] * (n - 1) + [M], (BLANK, BLANK, BLANK), *((i, 0) for i in range(1, n)), (n, M))
# Sections 12 and 13: the number of a pattern, and households.
l = sizes(1, KEY); s12('patterns of each size', 1, [(v, 1, [1]) for v in l], len(l), len(l)); s12('and each twice', 2, [(v, 1, [w]) for w in (1, 2) for v in l], *[len(l)] * 3)
for v in ends(1, KEY): s12(f'the pattern {v} and its neighbours', 1, [(u, 1, [1]) for u in near(1, KEY, v)], *[len(near(1, KEY, v))] * 2)
for v in sizes(0, 10 ** 7):
    for j in range(4):
        g = [0] * 4; g[j] = v; s13(f'{v} households of group {j}', g, 1 if v else NONE); g = [v] * 4; g[j] = 0; s13(f'{v} households of all but group {j}', g, 2 if v else NONE); g = [M] * 4; g[j] = v; s13(f'{v} households of group {j}, the others not known', g, BLANK); g[(j + 1) % 4] = 1; s13(f'{v} households of group {j} beside one', g, 2 if v else BLANK)
# Section 14.
for v in sorted({*sizes(0, 10 ** 11), *near(0, 10 ** 11, *(10 ** k * 5 for k in range(11)))}): s14(f'an area of {v}', (v, r_(390_625_000 * v, 158_080_329), r_(v, 10_000)))

def check(run):
    with tempfile.TemporaryDirectory(prefix='village-texts-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(l + '\n' for _, l, _ in E), newline='\n'); r = subprocess.run([run, a, b], capture_output=True)
        if r.returncode: sys.exit(f'examples: the program ended with {r.returncode}')
        got = b.read_text().split('\n')[:-1]; bad = 0
        if len(got) != len(E): sys.exit('examples: another number of lines')
        for (name, l, want), g in zip(E, got):
            good = g == want if isinstance(want, str) else g.split()[0] == '0' if want[0] == 'taken' else g.startswith(want[1])
            if not good:
                bad += 1
                if bad < 9 or os.environ.get('EVERY'): print(f'WRONG {name}: {l[:200]}\n  gives {g[:200]}\n  and not {want}'[:700])
    print(f'{len(E) - bad} of {len(E)} examples as worked out by hand'); return bad
if __name__ == '__main__': sys.exit(check(str(pathlib.Path(sys.argv[1]).resolve())) > 0)
