"""Worked examples: examples.py PROGRAM. Every answer was worked out by hand from the words of the rule. This is a test and no proof, and the only check that
finds a wrong reading that the definition and the second statement share. All lines go through the program in one file."""
import itertools, os, pathlib, subprocess, sys, tempfile
M = -10 ** 12; KM = 10 ** 8; HEADS = 10 ** 7; SHARE = 10 ** 4; LOW, HIGH = -10 ** 6, 10 ** 7; TOP = 10 ** 13; HA = 10 ** 8
E = []  # name, line, answer

def line(x, listed): return [x[0], *([M] if x[1] is M else [len(x[1]), *x[1]])] if listed else list(x)
def layer(l, listed=False): return [0] if l is None else [1, len(l), *(n for x in l for n in line(x, listed))]
def says(name, q, *want): E.append((name, ' '.join(map(str, q)), ' '.join(map(str, want))))
def ok(name, q, *want): says(name, q, 0, *want)
def each(name, right, make, inside=(), outside=(), code=13):
    """[make v] is a question. It is accepted for the values inside, whatever its answer, and refused for those outside."""
    for v in inside: E.append((f'{name}, {v}', ' '.join(map(str, make(v))), None if right is None else ' '.join(map(str, [0, *right(v)]))))
    for v in outside: says(f'{name}, {v}', make(v), code)

# {1 Section 3}
ALL, ANY, FIRST, LARGEST, STRICT, SKIP = 0, 1, 0, 1, 0, 1
def s3(lists, d=None, b=None, g=None, of=ALL, over=FIRST, gaps=STRICT, w=1, asked=(1,)): return [3, of, over, gaps, w, len(asked), *asked, *layer(lists, True), *layer(d), *layer(b), *layer(g)]
# Which of the four figures of the first watershed a question is about, the others are not looked at here.
BANK, COOP, ANIMALS, GROUPS = 0, 1, 2, 3
PART = {}
def part(name, which, q, *want): PART[name] = which; says(name, q, *want)
D = [(11, 1, 2, 3, 4), (12, 7, 8, 9, 10), (13, 1, M, 2, M)]; V = lambda *l: [(1, l)]
part('3.1 all', BANK, s3(V(11, 12, 13), D), 3, 0, 1, 3); part('3.1 any', BANK, s3(V(11, 12, 13), D, of=ANY), 1, 0, 1, 3)
part('3.2 all', BANK, s3(V(11, 12, 13), D, over=LARGEST, gaps=SKIP), 9, 0, 2, 3); part('3.2 any', BANK, s3(V(11, 12, 13), D, of=ANY, over=LARGEST, gaps=SKIP), 7, 0, 2, 3)
part('3.3 skip', COOP, s3(V(11, 12, 13), D, over=LARGEST, gaps=SKIP), 10, 0, 2, 3); part('3.3 strict', COOP, s3(V(11, 12, 13), D, over=LARGEST), M, 4, 2, 3)
part('3.4', BANK, s3(V(13, 11), D), M, 4, 0, 2); part('3.5', COOP, s3(V(0, 11, 11), D, over=LARGEST), 4, 0, 1, 1)
for o in (FIRST, LARGEST):
    for k in (STRICT, SKIP): part(f'3.6 no line, {o} {k}', BANK, s3(V(14), D, over=o, gaps=k), M, 2, 0, 1); part(f'3.6 empty, {o} {k}', BANK, s3(V(), D, over=o, gaps=k), M, 5, 0, 0); part(f'3.6 blank, {o} {k}', BANK, s3([(1, M)], D, over=o, gaps=k), M, 4, 0, 0)
B = [(11, 10, M), (12, 1, 2)]; part('3.7', ANIMALS, s3(V(11, 12), None, B, over=LARGEST, gaps=SKIP), 5, 0, 1, 2); part('3.8', BANK, s3(V(0, 11, 11, 13), D), 3, 0, 1, 2)
# All four at once, for one watershed, for more, and for one that is asked for twice.
B = [(11, 10, 1), (12, 1, 2)]; G = [(12, 50), (11, 70)]; LISTS = [(1, (11, 12)), (2, (12,)), (3, M), (5, (11,))]
one, two, none = [3, 0, 1, 2, 4, 0, 1, 2, 31, 0, 1, 2, 70, 0, 1, 2], [9, 0, 1, 1, 10, 0, 1, 1, 5, 0, 1, 1, 50, 0, 1, 1], lambda why: [M, why, 0, 0] * 4
ok('all four', s3(LISTS, D, B, G), *one); ok('all four, largest', s3(LISTS, D, B, G, over=LARGEST), 9, 0, 2, 2, 10, 0, 2, 2, 31, 0, 2, 2, 70, 0, 2, 2)
ok('several watersheds', s3(LISTS, D, B, G, w=4, asked=(2, 1, 4, 3, 2)), *two, *one, *none(2), *none(4), *two); ok('a line with a key above W', s3(LISTS, D, B, G, w=5, asked=(5,)), 3, 0, 1, 1, 4, 0, 1, 1, 31, 0, 1, 1, 70, 0, 1, 1)
# One layer missing and the others there, and one there and the others missing. The list comes before the villages.
for i, name in enumerate(('distances', 'animals', 'people')):
    full = [D, B, G]; l = [None if j == i else x for j, x in enumerate(full)]; gone = {0: (0, 1), 1: (2,), 2: (3,)}[i]
    for o in (FIRST, LARGEST):
        right = one if o == FIRST else [9, 0, 2, 2, 10, 0, 2, 2, 31, 0, 2, 2, 70, 0, 2, 2]
        ok(f'no {name}, {o}', s3(LISTS, *l, over=o), *(x for j in range(4) for x in ([M, 1, 0, 2] if j in gone else right[4 * j:4 * j + 4])))
        ok(f'only {name}, {o}', s3(LISTS, *[x if j == i else None for j, x in enumerate(full)], over=o), *(x for j in range(4) for x in (right[4 * j:4 * j + 4] if j in gone else [M, 1, 0, 2])))
        ok(f'{name} empty, {o}', s3(LISTS, *[[] if j == i else x for j, x in enumerate(full)], over=o), *(x for j in range(4) for x in ([M, 2, 0, 2] if j in gone else right[4 * j:4 * j + 4])))
for o in (FIRST, LARGEST):
    for k in (STRICT, SKIP):
        ok(f'no lists, {o} {k}', s3(None, D, B, G, over=o, gaps=k), *none(1)); ok(f'no lists and nothing else, {o} {k}', s3(None, over=o, gaps=k), *none(1)); ok(f'only lists, {o} {k}', s3(LISTS, over=o, gaps=k), *[M, 1, 0, 2] * 4)
        ok(f'the list has no line, {o} {k}', s3([(2, (11,))], D, B, G, over=o, gaps=k), *none(2)); ok(f'the lists differ, {o} {k}', s3([(1, (11, 12)), (1, (12, 11))], D, B, G, over=o, gaps=k), *none(3))
        ok(f'the list is blank and a village has no line, {o} {k}', s3([(1, M)], [], None, G, over=o, gaps=k), *none(4)); ok(f'a list without a village and no layer, {o} {k}', s3(V(0, M, -5), over=o, gaps=k), *none(5))
# When two lists are the same, and what an entry is.
for name, a, b, same in (('the same twice', (11, 12), (11, 12), True), ('one is longer', (11, 12), (11, 12, 12), False), ('one begins alike', (11,), (11, 12), False), ('only the last entry differs', (11, 12, 13), (11, 12, 11), False), ('M in one', (11, M), (11, 0), False),
                         ('M in both', (11, M), (11, M), True), ('empty and M', (), M, False), ('empty twice', (), (), True), ('M and a list', M, (11,), False)):
    want = [3, 0, 1, len({v for v in a if v > 0})] if same and a else [M, 5, 0, 0] if same else [M, 3, 0, 0]; part(name, BANK, s3([(1, a), (1, b)], D), *want)
    part(name + ', another between', BANK, s3([(2, (12,)), (1, a), (2, M), (1, b)], D), *want)
part('the third list differs', BANK, s3([(1, (11,)), (1, (11,)), (1, (12,))], D), M, 3, 0, 0); part('M for a village', BANK, s3(V(M, 11), D), 3, 0, 1, 1); part('a village below 0', BANK, s3(V(-3, 12), D), 9, 0, 1, 1); part('village 1', BANK, s3(V(1), [(1, 5, 5, 5, 5)]), 5, 0, 1, 1)
part('a large village', BANK, s3(V(10 ** 30, 11), [(10 ** 30, 1, 2, 2, 5)]), 2, 0, 1, 2); part('villages 2^63 apart', BANK, s3(V(11, 11 + 2 ** 63, 11 + 2 ** 64), D), 3, 0, 1, 3); part('a repeat far off counts where it stands first', BANK, s3(V(12, 11, 13, 12), D), 9, 0, 1, 3)
part('repeats of all', BANK, s3(V(12, 11, 12, 11, 11, 12), D, over=LARGEST), 9, 0, 2, 2)
# The largest and the smallest, wherever it stands, of the fields and of the villages.
for p in itertools.permutations((4, 5, 6)): part(f'all of {p}', BANK, s3(V(1), [(1, *p, 9)]), 6, 0, 1, 1); part(f'any of {p}', BANK, s3(V(1), [(1, *p, 3)], of=ANY), 4, 0, 1, 1)
for p in itertools.permutations((4, 5, 6)):
    l = [(v, x, x, x, x + 10) for v, x in enumerate(p, 1)]
    for k in (STRICT, SKIP): part(f'largest of {p}, {k}', BANK, s3(V(1, 2, 3), l, over=LARGEST, gaps=k), 6, 0, 3, 3); part(f'cooperatives of {p}, {k}', COOP, s3(V(3, 1, 2), l, over=LARGEST, gaps=k), 16, 0, 3, 3)
    part(f'first of {p}', BANK, s3(V(3, 1, 2), l), p[2], 0, 1, 3); part(f'animals of {p}', ANIMALS, s3(V(1, 2, 3), b=[(v, x, 1) for v, x in enumerate(p, 1)], over=LARGEST), 19, 0, 3, 3); part(f'groups of {p}', GROUPS, s3(V(1, 2, 3), g=[(v, x) for v, x in enumerate(p, 1)], over=LARGEST), 6, 0, 3, 3)
part('0 is known', BANK, s3(V(1), [(1, 0, 0, 0, 0)], over=LARGEST), 0, 0, 1, 1); part('no animals', ANIMALS, s3(V(1), b=[(1, 0, 0)], over=LARGEST, gaps=SKIP), 0, 0, 1, 1); part('small ones alone', ANIMALS, s3(V(1), b=[(1, 0, 4)]), 4, 0, 1, 1); part('large ones alone', ANIMALS, s3(V(1), b=[(1, 4, 0)]), 12, 0, 1, 1)
part('any with a 0', BANK, s3(V(1), [(1, 5, 0, 7, 1)], of=ANY), 0, 0, 1, 1); part('any with a blank is missing', BANK, s3(V(1), [(1, 5, M, 7, 1)], of=ANY), M, 4, 0, 1); part('the larger one is a large number of small animals', ANIMALS, s3(V(1, 2), b=[(1, 2, 0), (2, 0, 7)], over=LARGEST), 7, 0, 2, 2)
# Reasons. In one line 3 stands for two values that differ and 4 for a blank. The first in the order of the figure counts, not the smaller one.
def with_reasons(key, fields, reasons):
    """Two lines for the key, whose field has the reason that is asked for."""
    return [(key, *(M if r == 4 else 5 for r in reasons)), (key, *(M if r == 4 else 6 if r == 3 else 5 for r in reasons))] if fields else []
for r in itertools.product((0, 3, 4), repeat=3):
    if any(r):
        for of in (ALL, ANY): part(f'bank {r}, of {of}', BANK, s3(V(1), with_reasons(1, 4, (*r, 0)), of=of), M, next(x for x in r if x), 0, 1)
        part(f'cooperative beside {r}', COOP, s3(V(1), with_reasons(1, 4, (*r, 0))), 5, 0, 1, 1)
for r in (3, 4): part(f'cooperative {r}', COOP, s3(V(1), with_reasons(1, 4, (0, 0, 0, r))), M, r, 0, 1); part(f'bank beside a cooperative {r}', BANK, s3(V(1), with_reasons(1, 4, (0, 0, 0, r))), 5, 0, 1, 1); part(f'groups {r}', GROUPS, s3(V(1), g=with_reasons(1, 1, (r,))), M, r, 0, 1)
for r in itertools.product((0, 3, 4), repeat=2):
    if any(r): part(f'animals {r}', ANIMALS, s3(V(1), b=with_reasons(1, 2, r)), M, next(x for x in r if x), 0, 1)
# Villages without a figure: each pair of reasons in both orders, and a known one before, between and behind.
def village(v, r): return {2: [], 0: [(v, 7, 7, 7, 7)], 3: [(v, 7, 7, 7, 7), (v, 7, 7, 8, 8)], 4: [(v, 7, M, 7, M)]}[r]
for r in itertools.product((0, 2, 3, 4), repeat=3):
    l = [x for v, y in enumerate(r, 1) for x in village(v, y)]; lost = [x for x in r if x]; k = r.count(0)
    for which in (BANK, COOP):
        part(f'villages {r}, strict, {which}', which, s3(V(1, 2, 3), l, over=LARGEST), *([M, lost[0]] if lost else [7, 0]), k, 3); part(f'villages {r}, skip, {which}', which, s3(V(1, 2, 3), l, over=LARGEST, gaps=SKIP), *([7, 0] if k else [M, lost[0]]), k, 3)
        part(f'villages {r}, first, {which}', which, s3(V(1, 2, 3), l, gaps=r[1] % 2), *([M, r[0]] if r[0] else [7, 0]), int(not r[0]), 3)
part('a missing one between two alike', BANK, s3(V(1, 2, 1), village(1, 0) + village(2, 4), over=LARGEST), M, 4, 1, 2); part('a missing one that comes twice', BANK, s3(V(2, 1, 2), village(1, 0) + village(2, 4), over=LARGEST, gaps=SKIP), 7, 0, 1, 2)

# {2 What is refused}
good = s3([(1, (11,)), (2, (12, 13))], [(11, 1, 2, 3, 4), (12, 1, 2, 3, 4)], [(11, 1, 2), (12, 1, 2)], [(11, 1), (12, 1)], w=2, asked=(1, 2, 1))
def at(q, i): return lambda v: q[:i] + [v] + q[i + 1:]
for i, name in ((1, 'of'), (2, 'over'), (3, 'gaps')): each(name, None, at(good, i), (0, 1), (-1, 2, 3, M, 'x', '1.5'), 11)
for i in (6, 7, 8): each(f'watershed at place {i}', None, at(good, i), (1, 2), (0, -1, 3, M, 'x'), 11)
each('W', None, at(good, 4), (2, 3, 100_000), (1, 0, -1, M, 'x'), 11); each('a large W', None, at(good, 4), (), (100_001, 200_000), 12)
says('W = 0', s3(V(11), D, w=0), 11); says('W = 200,000, watershed 1', s3(V(11), D, w=200_000), 12); says('W = 200,000, watershed 300,000', s3(V(11), D, w=200_000, asked=(300_000,)), 11); says('W = 200,000, the second is 300,000', s3(V(11), D, w=200_000, asked=(1, 300_000)), 11); each('watershed 100,000', None, lambda v: s3(V(11), D, w=100_000, asked=(v,)), (100_000,), (100_001,), 11)
says('a wrong word for gaps with first', s3(V(11), D, gaps=2), 11); says('a share of -1', s3(V(11), D, g=[(99, -1)]), 13)
LAYERS = (('distances', 'd', 4, 0, KM), ('animals', 'b', 2, 0, HEADS), ('people', 'g', 1, 0, SHARE))
for name, word, f, low, high in LAYERS:
    for j in range(f):
        for late in (0, 1, 2):
            # The line stands first, between and last, and nobody asks for its village.
            def made(v): new = [77, *[1] * f]; new[1 + j] = v; l = [(11, *[1] * f), (12, *[1] * f)]; l.insert(late, tuple(new)); return s3(V(11), **{word: l})
            each(f'{name}, field {j}, line {late}', None, made, (low, high, M), (low - 1, high + 1, M + 1, M - 1, 'x'))
    for late in (0, 1, 2):
        def keyed(k): l = [(11, *[1] * f), (12, *[1] * f)]; l.insert(late, (k, *[1] * f)); return s3(V(11), **{word: l})
        each(f'{name}, key, line {late}', None, keyed, (1, 10 ** 30), (0, -1, M, 'x'))
for late in (0, 1, 2):
    def listed(k, l=(11,)): x = [(1, (11,)), (2, (12,))]; x.insert(late, (k, l)); return s3(x, D, w=2)
    each(f'lists, key, line {late}', None, listed, (3, 10 ** 30), (0, -1, M, 'x'))
    each(f'lists, number of entries, line {late}', None, lambda n: listed(3, tuple(range(1, n + 1))), (0, 1, 999, 1000), (1001, 1002), 12)
    for i in (0, 1, 2): each(f'lists, entry {i}, line {late}', None, lambda v: listed(3, tuple(v if j == i else 5 for j in range(3))), (0, -1, M, M - 1, 10 ** 30, -10 ** 30), ('x', '1.5'))
ok('1,000 different villages', s3(V(*range(1000, 0, -1)), [(v, v, v, v, v) for v in range(1, 1001)], over=LARGEST), 1000, 0, 1000, 1000, 1000, 0, 1000, 1000, *[M, 1, 0, 1000] * 2)
long = tuple(range(1, 1002)); says('1,001 repeats', s3(V(*[11] * 1001), D), 12)
# Two reasons in one question: Argument before Size, Size before Range, and Argument before Range, in each place.
for name, bad in (('of', dict(of=2)), ('over', dict(over=2)), ('gaps', dict(gaps=2)), ('a watershed', dict(asked=(1, 3), w=2))):
    says(f'{name} and a long list', s3([(1, (11,)), (2, long)], D, **bad), 11); says(f'{name} and a W too large', s3(V(11), D, **{'w': 100_001, **bad}) if name != 'a watershed' else s3(V(11), D, w=100_001, asked=(1, 100_002)), 11)
    for lname, word, f, low, high in LAYERS: says(f'{name} and a value out of range in {lname}', s3(V(11), **{word: [(11, *[1] * (f - 1), high + 1)]}, **bad), 11)
for lname, word, f, low, high in LAYERS:
    says(f'a long list and a value out of range in {lname}', s3([(1, (11,)), (2, long)], **{word: [(11, *[1] * (f - 1), high + 1)]}), 12); says(f'a W too large and a value out of range in {lname}', s3(V(11), **{word: [(11, *[1] * (f - 1), -1)]}, w=100_001), 12)
says('a long list with a word', s3(V(*long, 'x'), D), 12); says('a long list and a key of 0', s3([(0, (1,)), (1, long)], D), 12); says('a word in a list and a watershed that is none', s3(V('x'), D, asked=(0,)), 11)

# {1 Section 4}
def s4(s, w, l): return [4, s, w, *layer(l)]
def f4(flags, numbers, sectors): return [*(x for f, n in zip(flags, numbers) for x in (f, 0, n, 0)), *(x for n in sectors for x in (n, 0))]
gone4 = lambda s, w: [M, 1] * (2 * w + s + 1)
ok('4.1', s4(2, 3, [(1, 1, 2), (1, 1, M), (3, 1, 1), (9, 1, 1)]), *f4((1, 0, 1), (2, 0, 1), (1, 1, 1))); ok('4.2', s4(2, 3, [(1, 1, 2), (2, 0, M)]), *f4((1, 0, 0), (1, 0, 0), (0, 1, 0)))
ok('4.3', s4(2, 3, [(1, 0, M), (2, 0, M), (3, 0, M)]), *gone4(2, 3)); ok('4.4', s4(2, 3, []), *f4((0, 0, 0), (0, 0, 0), (0, 0, 0))); ok('4.5', s4(2, 3, None), *gone4(2, 3))
ok('4.6', s4(2, 3, [(9, 1, 1), (1, 0, M)]), *f4((0, 0, 0), (0, 0, 0), (0, 0, 0))); ok('4.7', s4(2, 3, [(1, 0, 2), (2, 1, 1)]), *f4((0, 1, 0), (0, 1, 0), (1, 0, 0)))
ok('not full, with a sector, alone', s4(2, 1, [(1, 0, 2)]), *gone4(2, 1)); ok('one line, not full, outside', s4(0, 1, [(5, 0, M)]), *gone4(0, 1)); ok('no sectors', s4(0, 1, [(1, 1, M)]), 1, 0, 1, 0, 1, 0); ok('key W and W + 1', s4(1, 2, [(2, 1, 1), (3, 1, 1)]), *f4((0, 1), (0, 1), (1, 0)))
ok('alike lines all count', s4(1, 1, [(1, 1, 1)] * 5), *f4((1,), (5,), (5, 0))); ok('the full one is last', s4(1, 1, [(1, 0, 1), (1, 0, 1), (7, 1, 1)]), *f4((0,), (0,), (0, 0))); ok('only the first is full', s4(1, 1, [(1, 1, 1), (1, 0, 1), (7, 0, 1)]), *f4((1,), (1,), (1, 0)))
ok('many lines', s4(3, 2, [(1 + i % 3, 1, 1 + i % 4 if i % 4 < 3 else M) for i in range(24)]), *f4((1, 1), (8, 8), (4, 4, 4, 4)))
for late in (0, 1, 2):
    def fourth(new, s=2): l = [(1, 1, 1), (2, 1, 2)]; l.insert(late, new); return s4(s, 2, l)
    each(f'features, key, line {late}', None, lambda v: fourth((v, 1, 1)), (1, 3, 10 ** 30), (0, -1, M, 'x')); each(f'features, full, line {late}', None, lambda v: fourth((3, v, 1)), (0, 1), (-1, 2, M, 'x'))
    for full in (0, 1): each(f'features, sector, line {late}, full {full}', None, lambda v: fourth((3, full, v)), (1, 2, M), (0, -1, 3, M + 1, 'x'))
each('S', None, lambda v: s4(v, 1, None), (0, 1, 1000), (-1, 1001, M, 'x'), 11); each('W in 4', None, lambda v: s4(1, v, None), (1, 100_000), (0, -1, M, 100_001), 12); says('W is no number in 4', s4(1, 'x', None), 11)
each('sector 1,000', None, lambda v: s4(1000, 1, [(1, 1, v)]), (1, 1000), (1001,)); says('a sector with S = 0', s4(0, 1, [(1, 1, 1)]), 13)
says('S and W wrong', s4(1001, 0, None), 11); says('S and a value wrong', s4(-1, 1, [(1, 2, 1)]), 11); says('W and a value wrong', s4(1, 0, [(1, 2, 1)]), 12); says('W too large and a value wrong', s4(1, 100_001, [(0, 1, 1)]), 12); says('W no number and a value wrong in 4', s4(1, 'x', [(0, 1, 1)]), 11); says('W no number and S wrong', s4(1001, 'x', None), 11)

# {1 Section 5}
EQUAL, AREA = 0, 1
def s5(h, a=None, weigh=EQUAL, gaps=STRICT, w=None): return [5, gaps, weigh, len(h) if w is None else w, *layer(h), *layer(a)]
def mm(*l): return [x if x is M else x * 1000 for x in l]
H = [(1, *mm(700, 800, 750)), (2, *mm(600, 640, 610))]; K = 1000
ok('5.1', s5(H, gaps=SKIP, w=3), 680 * K, 0, 2, 3, 100 * K, 0, 70 * K, 0, 40 * K, 0, -70 * K, 0, M, 2, M, 2); ok('5.2', s5(H, w=3), M, 2, 2, 3, 100 * K, 0, M, 2, 40 * K, 0, M, 2, M, 2, M, 2)
ok('5.3', s5(H, [(1, 3 * HA), (2, HA), (3, HA)], AREA, SKIP, 3), 715 * K, 0, 2, 3, 100 * K, 0, 35 * K, 0, 40 * K, 0, -105 * K, 0, M, 2, M, 2)
ok('5.4', s5([(1, 0, 0, 3), (2, 0, 0, -3)]), 0, 0, 2, 2, 0, 0, 3, 0, 0, 0, -3, 0); ok('5.5', s5([(1, 0, 0, 1), (2, 0, 0, 2)]), 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0); ok('5.6', s5([(1, 5, 4, 4)]), 4, 0, 1, 1, M, 5, 0, 0)
ZERO = [(1, 0), (2, 0), (3, HA)]; ok('5.7 skip', s5(H, ZERO, AREA, SKIP, 3), M, 5, 2, 3, 100 * K, 0, M, 5, 40 * K, 0, M, 5, M, 2, M, 2); ok('5.7 strict', s5(H, ZERO, AREA, STRICT, 3), M, 2, 2, 3, 100 * K, 0, M, 2, 40 * K, 0, M, 2, M, 2, M, 2); ok('5.8', s5([(1, 5, 8, 20)]), 20, 0, 1, 1, 3, 0, 0, 0)
ok('a mean below lo', s5([(1, 5, 8, 1)]), 1, 0, 1, 1, 3, 0, 0, 0); ok('below 0', s5([(1, -9, -4, -7), (2, -3, 2, -2)]), -4, 0, 2, 2, 5, 0, -2, 0, 5, 0, 3, 0); ok('hi below lo, below 0', s5([(1, -4, -9, -7)]), -7, 0, 1, 1, M, 5, 0, 0); ok('hi is lo', s5([(1, -4, -4, -4)]), -4, 0, 1, 1, 0, 0, 0, 0)
ok('a half below 0', s5([(1, 0, 0, -1), (2, 0, 0, -2)]), -1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0); ok('the relative heights are not from the rounded mean', s5([(1, 0, 0, 0), (2, 0, 0, 0), (3, 0, 0, 1)]), 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0)
ok('nor weighed', s5([(1, 0, 0, 0), (2, 0, 0, 10)], [(1, 2), (2, 1)], AREA), 3, 0, 2, 2, 0, 0, -3, 0, 0, 0, 7, 0); ok('an area of 0 counts as a place', s5([(1, 0, 0, 4), (2, 0, 0, 10)], [(1, 0), (2, 1)], AREA), 10, 0, 2, 2, 0, 0, -6, 0, 0, 0, 0, 0)
ok('all areas 0', s5([(1, 0, 1, 4)], [(1, 0)], AREA), M, 5, 1, 1, 1, 0, M, 5); ok('all areas 0, skip', s5([(1, 0, 1, 4)], [(1, 0)], AREA, SKIP), M, 5, 1, 1, 1, 0, M, 5); ok('a line above W', s5([(1, 0, 0, 4), (2, 0, 0, 10)], w=1), 4, 0, 1, 1, 0, 0, 0, 0)
ok('the largest numbers', s5([(1, LOW, HIGH, HIGH), (2, LOW, HIGH, LOW)], [(1, TOP), (2, TOP)], AREA), 4_500_000, 0, 2, 2, 11_000_000, 0, 5_500_000, 0, 11_000_000, 0, -5_500_000, 0); ok('a small area beside the largest', s5([(1, 0, 0, 1), (2, 0, 0, 0)], [(1, TOP), (2, TOP - 1)], AREA), 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, -1, 0)
# One layer missing and the other there, in both directions, and an empty one.
AREAS = [(1, 1), (2, 1)]
for k in (STRICT, SKIP):
    for name, l, why in (('absent', None, 1), ('empty', [], 2)):
        for weigh, a in ((EQUAL, AREAS), (EQUAL, None), (AREA, AREAS), (AREA, None), (AREA, [])): ok(f'heights {name}, {k}, weigh {weigh}, areas {a}', [5, k, weigh, 2, *layer(l), *layer(a)], M, why, 0, 2, *[M, why] * 4)
        ok(f'areas {name}, {k}', [5, k, AREA, 2, *layer(H), *layer(l)], M, why, 0, 2, 100 * K, 0, M, why, 40 * K, 0, M, why); ok(f'areas {name} and not looked at, {k}', [5, k, EQUAL, 2, *layer(H), *layer(l)], 680 * K, 0, 2, 2, 100 * K, 0, 70 * K, 0, 40 * K, 0, -70 * K, 0)
    ok(f'an area for one alone, {k}', s5(H, [(2, 1)], AREA, k), *((M, 2, 1, 2, 100 * K, 0, M, 2, 40 * K, 0, M, 2) if k == STRICT else (610 * K, 0, 1, 2, 100 * K, 0, 140 * K, 0, 40 * K, 0, 0, 0)))
# Relief names hi and then lo, and then comes a hi below lo.
for hi, lo in itertools.product((0, 3, 4), repeat=2):
    for m in (0, 3, 4):
        why = hi or lo; q = [(1, *(M if r == 4 else v for r, v in ((lo, 5), (hi, 9), (m, 7)))), (1, *(M if r == 4 else v + (r == 3) for r, v in ((lo, 5), (hi, 9), (m, 7))))]; ok(f'hi {hi}, lo {lo}, m {m}', s5(q, w=1), *((M, m, 0, 1) if m else (7, 0, 1, 1)), *((M, why) if why else (4, 0)), *((M, m) if m else (0, 0)))
ok('hi below a lo that differs', s5([(1, 9, 5, 7), (1, 10, 5, 7)], w=1), 7, 0, 1, 1, M, 3, 0, 0); ok('hi below lo and no mean', s5([(1, 9, 5, M)]), M, 4, 0, 1, M, 5, M, 4)
# A place names m and then the area. The mean has the reasons of the places before that of a sum of areas of 0. A height has that of its m before that of the mean.
def h5(v, r): return {0: [(v, 0, 0, 6)], 2: [], 3: [(v, 0, 0, 6), (v, 0, 0, 7)], 4: [(v, 0, 0, M)]}[r]
def a5(v, r): return {0: [(v, 2)], 'zero': [(v, 0)], 2: [], 3: [(v, 1), (v, 2)], 4: [(v, M)]}[r]
for m, a in itertools.product((0, 2, 3, 4), (0, 2, 3, 4)):
    for k in (STRICT, SKIP): why = m or a; ok(f'm {m} and area {a}, {k}', s5(h5(1, m), a5(1, a), AREA, k, 1), *((M, why, 0, 1) if why else (6, 0, 1, 1)), *((0, 0) if m != 2 else (M, 2)), *((M, why) if why else (0, 0)))
for r in itertools.product((0, 2, 3, 4), repeat=3):
    lost = [x for x in r if x]; k = r.count(0); rows = [x for v, y in enumerate(r, 1) for x in h5(v, y)]; relief = [(M, 2) if y == 2 else (0, 0) for y in r]
    ok(f'places {r}, strict', s5(rows, w=3), *((M, lost[0]) if lost else (6, 0)), k, 3, *(x for v, y in enumerate(r) for x in (*relief[v], *((M, y) if y else (M, lost[0]) if lost else (0, 0))))); ok(f'places {r}, skip', s5(rows, w=3, gaps=SKIP), *((6, 0) if k else (M, lost[0])), k, 3, *(x for v, y in enumerate(r) for x in (*relief[v], *((M, y) if y else (0, 0)))))
for r in (2, 3, 4):
    for k in (STRICT, SKIP): ok(f'a place {r} and the other area 0, {k}', s5(h5(1, 0) + h5(2, r), a5(1, 'zero') + a5(2, 0), AREA, k, 2), M, r if k == STRICT else 5, 1, 2, 0, 0, M, r if k == STRICT else 5, *((M, 2) if r == 2 else (0, 0)), M, r)
    ok(f'an area {r} and the other area 0, skip', s5(h5(1, 0) + h5(2, 0), a5(1, 'zero') + a5(2, r), AREA, SKIP, 2), M, 5, 1, 2, 0, 0, M, 5, 0, 0, M, 5)
for late in (0, 1, 2):
    def fifth(new, area=None, weigh=EQUAL): l = [(1, 0, 0, 0), (2, 0, 0, 0)]; new and l.insert(late, new); a = [(1, 1), (2, 1)]; area and a.insert(late, area); return s5(l, a, weigh, w=2)
    each(f'heights, key, line {late}', None, lambda v: fifth((v, 0, 0, 0)), (1, 3, 10 ** 30), (0, -1, M, 'x'))
    for j in range(3): each(f'heights, field {j}, line {late}', None, lambda v: fifth((3, *(v if i == j else 0 for i in range(3)))), (LOW, 0, HIGH, M), (LOW - 1, HIGH + 1, M + 1, 'x'))
    each(f'areas, line {late}', None, lambda v: fifth(None, (3, v), AREA), (0, TOP, M), (-1, TOP + 1, M + 1, 'x')); each(f'areas, key, line {late}', None, lambda v: fifth(None, (v, 1), AREA), (1, 3, 10 ** 30), (0, -1, M, 'x'))
    each(f'areas left alone, line {late}', lambda v: [0, 0, 2, 2] + [0] * 8, lambda v: fifth(None, (3, v)), (-1, TOP + 1, M + 1, 'x')); each(f'keys of areas left alone, line {late}', lambda v: [0, 0, 2, 2] + [0] * 8, lambda v: fifth(None, (v, 1)), (0, -1, M, 'x'))
good = s5([(1, 0, 0, 0)], [(1, 1)])
for i, name in ((1, 'gaps in 5'), (2, 'weigh')): each(name, None, at(good, i), (0, 1), (-1, 2, M, 'x'), 11)
each('W in 5', None, at(good, 3), (1, 100_000), (0, -1, M, 100_001), 12); says('W is no number in 5', at(good, 3)('x'), 11)
for name, q in (('gaps', dict(gaps=2)), ('weigh', dict(weigh=2)), ('W no number', dict(w='x'))): says(f'{name} and a value wrong', s5([(1, 0, 0, HIGH + 1)], **q), 11); q.get('w') or says(f'{name} and W wrong', s5([(1, 0, 0, 0)], **q, w=0), 11); says(f'{name} and an area wrong', s5([(1, 0, 0, 0)], [(1, -1)], **{'weigh': AREA, **q}), 11)
for w in (0, 100_001): says(f'W = {w} and a value wrong', s5([(1, 0, 0, HIGH + 1)], w=w), 12); says(f'W = {w} and an area wrong', s5([(1, 0, 0, 0)], [(1, -1)], AREA, w=w), 12)
says('gaps wrong with nothing missing', s5([(1, 0, 0, 0)], gaps=2), 11)

# {1 Section 6}
SOURCE = [(101, 9), (102, 9), (103, 10), (104, M), (105, 10), (M, 77), (301, 77), (0, 9)]
def s6(ours, source): return [6, len(ours), *ours, len(source), *(n for x in source for n in x)]
def a6(rows, gone=0, two=0): return [gone, two, *(n for r in rows for n in r)]
ok('6.1', s6([101, 103, 104, 200], SOURCE), *a6([(1, 101, 9), (2, 102, 9), (1, 103, 10), (2, 105, 10), (3, 104, M), (3, 200, M)])); ok('6.2', s6([101, M, 0], SOURCE), *a6([(1, 101, 9), (2, 102, 9)], 2))
ok('6.3', s6([101, 101], SOURCE + [(101, 10)]), *a6([(1, 101, 9), (2, 102, 9), (1, 101, 10), (2, 103, 10), (2, 105, 10)], 0, 1)); ok('6.4', s6([200, 200], []), *a6([(3, 200, M)])); ok('6.5', s6([], SOURCE), *a6([])); ok('nothing at all', s6([], []), *a6([]))
ok('a village without a pair of its own', s6([101, 104], [(104, M), (104, 0), (104, -5), (101, 1)]), *a6([(1, 101, 1), (3, 104, M)])); ok('a known pair beside a blank', s6([104], [(104, M), (104, 3), (104, 0)]), *a6([(1, 104, 3)]))
ok('sorted by the panchayat and then the village', s6([5, 3, 9, 1], [(5, 2), (3, 2), (9, 1), (8, 2), (4, 1)]), *a6([(2, 4, 1), (1, 9, 1), (1, 3, 2), (1, 5, 2), (2, 8, 2), (3, 1, M)])); ok('those without one by the village', s6([30, 10, 20], []), *a6([(3, 10, M), (3, 20, M), (3, 30, M)]))
ok('each pair once', s6([1, 1], [(1, 5), (2, 5), (1, 5), (2, 5)]), *a6([(1, 1, 5), (2, 2, 5)])); ok('a panchayat of added villages alone does not spread', s6([1], [(1, 5), (2, 5), (2, 6), (3, 6)]), *a6([(1, 1, 5), (2, 2, 5)])); ok('two villages of two', s6([1, 2, 3, 2], [(1, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 8)]), *a6([(1, 1, 5), (1, 1, 6), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 3, 8)], 0, 2))
ok('the same pair twice is one', s6([1], [(1, 5), (1, 5)]), *a6([(1, 1, 5)])); ok('two for a village that is not ours', s6([1], [(1, 5), (2, 5), (1, 6), (2, 6)]), *a6([(1, 1, 5), (2, 2, 5), (1, 1, 6), (2, 2, 6)], 0, 1)); ok('a village that is a panchayat', s6([7], [(7, 8), (8, 7)]), *a6([(1, 7, 8)]))
ok('below 1', s6([-1, 0, M, M, 1, -1], [(-1, 5), (1, -5), (0, 5), (2, 5)]), *a6([(3, 1, M)], 5)); ok('number 1', s6([1], [(1, 1), (2, 1)]), *a6([(1, 1, 1), (2, 2, 1)])); ok('large numbers', s6([10 ** 30], [(10 ** 30, 2 ** 64), (3, 2 ** 64), (4, 2 ** 64 + 1)]), *a6([(2, 3, 2 ** 64), (1, 10 ** 30, 2 ** 64)])); ok('numbers 2^64 apart', s6([1], [(1 + 2 ** 64, 5), (1, 6)]), *a6([(1, 1, 6)]))
ok('one source empty', s6([1, M], []), *a6([(3, 1, M)], 1)); ok('ours empty', s6([M], [(1, 5)]), *a6([], 1))
for i in range(3): each(f'one of ours at place {i}', None, lambda v: s6([v if j == i else 5 for j in range(3)], [(1, 1)]), (0, -1, M, M - 1, 10 ** 30), ('x', '1.5'))
for i in range(6): each(f'number {i} of the source', None, lambda v: (lambda l: s6([1], [l[:2], l[2:4], l[4:]]))([v if j == i else 5 for j in range(6)]), (0, -1, M, M - 1, 10 ** 30), ('x', '1.5'))

# {1 Numbers that other programs take for a mark, and long lists}  Here only M is one, wherever any number may stand, and what counts is whether a village has 1 or more.
SIGNS = [-1, -2, -99, -999, -9999, -99999, -32768, -2 ** 31, -2 ** 63, -3, 4, 9, 99, 127, 128, 255, 999, 9999, 32767, 65535, 2 ** 31 - 1, 2 ** 32 - 1, 2 ** 53, 2 ** 63 - 1, 10 ** 15, 10 ** 15 + 1, M - 1, M + 1, -M]
for v in SIGNS:
    there = v > 0; line_v = [(v, 1, 2, 3, 4)] if there else []
    part(f'village {v} in a list', BANK, s3(V(v, 11), D + line_v), *((3, 0, 1, 2) if there and v != 11 else (3, 0, 1, 1))); part(f'village {v} alone', BANK, s3(V(v), D + line_v), *((3, 0, 1, 1) if there else (M, 5, 0, 0)))
    part(f'a list with {v} and one with M differ', BANK, s3([(1, (v,)), (1, M)], D), M, 3, 0, 0)
    ok(f'{v} is one of ours', s6([v, 5], [(5, 6)]), *a6([(1, 5, 6), *([(3, v, M)] if there else [])], 0 if there else 1))
    ok(f'{v} is a village of the source', s6([5], [(v, 6), (5, 6)]), *a6(sorted([(1, 5, 6), *([(2, v, 6)] if there else [])], key=lambda r: (r[2], r[1])))); ok(f'{v} is a panchayat', s6([5], [(5, v)]), *a6([(1, 5, v) if there else (3, 5, M)]))
for v in (-1, -99, -9999, -32768, -999999, 1, 99, 9999, 65535): ok(f'heights of {v}', s5([(1, v, v, v)], [(1, 1)], w=1), v, 0, 1, 1, 0, 0, 0, 0)
for v in (1, 99, 255, 9999, 65535, 9999999): part(f'distances of {v}', BANK, s3(V(1), [(1, v, v, v, v)]), v, 0, 1, 1); part(f'animals, {v}', ANIMALS, s3(V(1), None, [(1, v, v)]), 4 * v, 0, 1, 1)
for n in (100_001, 200_001): ok(f'{n} asked', s3(V(1), [(1, 5, 6, 7, 8)], asked=(1,) * n), *[7, 0, 1, 1, 8, 0, 1, 1, M, 1, 0, 1, M, 1, 0, 1] * n)
for n in (100_001, 1_000_001):
    part(f'{n} lines of distances', BANK, s3(V(1), [(1, 5, 6, 7, 8)] * n), 7, 0, 1, 1); part(f'{n} lines of animals', ANIMALS, s3(V(1), None, [(1, 5, 6)] * n), 21, 0, 1, 1); part(f'{n} lines of people', GROUPS, s3(V(1), None, None, [(1, 5)] * n), 5, 0, 1, 1); part(f'{n} lists', BANK, s3([(1, (1,))] * n, [(1, 5, 6, 7, 8)]), 7, 0, 1, 1)
    ok(f'{n} lines of features', s4(1, 1, [(1, 1, 1)] * n), 1, 0, n, 0, n, 0, 0, 0)
    ok(f'{n} lines of heights', s5([(1, 5, 7, 6)] * n, [(1, 1)], w=1), 6, 0, 1, 1, 2, 0, 0, 0); ok(f'{n} lines of areas', s5([(1, 5, 7, 6)], [(1, 1)] * n, w=1), 6, 0, 1, 1, 2, 0, 0, 0); ok(f'{n} of ours', s6([5] * n, [(5, 6)]), *a6([(1, 5, 6)])); ok(f'{n} lines of the source', s6([5], [(5, 6)] * n), *a6([(1, 5, 6)]))

# {1 What is no question}
fits = [('3', s3(V(11, 12), D, B, G)), ('4', s4(1, 1, [(1, 1, 1)])), ('5', s5(H, AREAS)), ('6', s6([1], [(1, 2)]))]
says('no words', []); E[-1] = ('no words', '', '2')
for v in (0, 1, 2, 7, -3, 13, M, 'x', '3.0'): says(f'section {v}', at(fits[1][1], 0)(v), 2)
for name, q in fits:
    for n in range(1, len(q)): says(f'{name}, the first {n} words', q[:n], 2)
    says(f'{name}, a word more', q + [0], 2); says(f'{name}, alone', [q[0]], 2)
# Which numbers say how a question is laid out: how many are asked for, whether a layer is there, how many lines it has, how many entries a list has.
q3 = s3(V(11), D[:1], B[:1], G[:1])
for name, q, places in (('3', q3, (5, 7, 8, 10, 12, 13, 19, 20, 24, 25)), ('4', s4(1, 1, [(1, 1, 1)]), (3, 4)), ('5', s5(H[:1], AREAS[:1]), (4, 5, 10, 11)), ('6', s6([1], [(1, 2)]), (1, 3))):
    for i in places:
        for v in (-1, 2, 3, M, 'x', 10 ** 30): (name, i, v) == ('3', 10, M) or says(f'{name}, place {i} is {v}', at(q, i)(v), 2)
says('no watershed is asked for', [3, 0, 0, 0, 1, 0, 0, 0, 0, 0], 2); says('a wrong argument in what is no question', [3, 9, 9, 9, 0, 1, 0, 0, 0], 2)
says('a list of M entries and one entry behind', [3, 0, 0, 0, 1, 1, 1, 1, 1, 1, M, 11, 0, 0, 0], 2); ok('a list of M entries', [3, 0, 0, 0, 1, 1, 1, 1, 1, 1, M, 0, 0, 0], *none(4))
for c, name in ((' ', 'a blank'), ('\t', 'a tab'), ('\r', 'a return'), (' \t \r', 'several')): E.append((name, c.join('6 0 0'.split()), '0 0 0'))
for c in '\x00\x0b\x0c\x1f,;.\xa0\u2003': E.append((f'sign {ord(c)} between', '6' + c + '0 0', '2'))

# {1 What is looked at though it plays no part}  A line is held to its ranges and a list to its size where nothing of it is used.
def spoiled(good, listed=False):
    """The line with its key 0 or below, and a list of one entry too many."""
    return [(0, *good[1:]), (-7, *good[1:]), (M, *good[1:])] + ([(good[0], (0,) * 1001), (good[0], (M,) * 1001), (good[0], (5, 5) + (0,) * 999)] if listed else [])
def code(x, listed): return 12 if listed and x[1] is not M and len(x[1]) > 1000 else 13
for x in spoiled((1, M), True)[:3] + spoiled((1, (11,)), True) + spoiled((99, (11,)), True)[3:]:
    for name, l in (('alone', [x]), ('last', [*LISTS, x])):
        for o in (FIRST, LARGEST): says(f'lists, {str(x)[:14]}, {len(x[1]) if x[1] is not M else 0} {name} {o}', s3(l, D, B, G, over=o), code(x, True)); says(f'only lists, {str(x)[:14]}, {len(x[1]) if x[1] is not M else 0} {name} {o}', s3(l, over=o), code(x, True))
for which, good, top in ((0, (11, 1, 2, 3, 4), KM), (1, (11, 1, 2), HEADS), (2, (11, 1), SHARE)):
    bad = spoiled(good) + [tuple(v if j == i else n for j, n in enumerate(good)) for i in range(1, len(good)) for v in (-1, top + 1, M - 1)]
    for x in bad + [(77, *y[1:]) for y in bad if y[0] == 11]:   # village 77 is in no list
        for name, lists in (('the lists', LISTS), ('no lists', None), ('empty lists', []), ('a blank list', [(1, M)]), ('a list without a village', [(1, (0,))]), ('another list', [(2, (11,))])):
            q = [None] * 3; q[which] = [x]; says(f'layer {which}, {x}, {name}', s3(lists, *q), 13)
for x in [(k, *r) for k in (0, -1, M) for r in ((1, 1), (0, 1), (0, M), (1, M))] + [(k, f, v) for k in (1, 5) for f, v in ((2, 1), (-1, 1), (M, 1), (M, M), (1, 0), (1, 3), (1, -1), (0, 0), (0, 3))]:
    for name, l in (('alone', [x]), ('first', [x, (1, 1, 1)]), ('last', [(1, 1, 1), x])): says(f'features, {x} {name}', s4(2, 1, l), 13)
for x in spoiled((1, 1, 2, 1)) + [tuple(v if j == i else n for j, n in enumerate((k, 1, 2, 1))) for k in (1, 9) for i in (1, 2, 3) for v in (LOW - 1, HIGH + 1, M + 1)]:
    for weigh in (EQUAL, AREA): says(f'heights, {x}, {weigh}', s5([x], None, weigh, w=1), 13); says(f'heights, {x} last, {weigh}', s5([(1, 1, 2, 1), x], [(1, 1)], weigh, w=1), 13)
for x in spoiled((1, 1)) + [(k, v) for k in (1, 9) for v in (-1, TOP + 1)]:
    for name, h in (('no heights', None), ('empty heights', []), ('a blank height', [(1, M, M, M)]), ('heights', [(1, 1, 2, 1)])): says(f'areas, {x}, {name}', s5(h, [x], AREA, w=1), 13)

# {1 Figures are given as they are}  Numbers of no round kind, for each figure, so that one that is rounded, cut or counted with a wrong step shows.
for v in (3, 7, 33, 101, 333, 1234, 3333, 6789, 9999): part(f'a share of {v}', GROUPS, s3(V(7), None, None, [(7, v)]), v, 0, 1, 1); part(f'a share of {v}, the largest', GROUPS, s3(V(7, 8), None, None, [(7, v), (8, v - 1)], over=LARGEST), v, 0, 2, 2)
for v in (333, 1001, 65537, 1234567, 98765431): part(f'{v} m to a bank', BANK, s3(V(7), [(7, v, 1, 2, 3)]), v, 0, 1, 1); part(f'{v} m to a cooperative', COOP, s3(V(7), [(7, 1, 1, 2, v)]), v, 0, 1, 1); part(f'{v} m to the nearest', BANK, s3(V(7), [(7, 99999999, 99999998, v, 3)], of=ANY), v, 0, 1, 1)
for a, b in ((333, 1), (12345, 6789), (0, 7), (7, 0), (3333333, 1), (1, 9999991)): part(f'{a} large and {b} small', ANIMALS, s3(V(7), None, [(7, a, b)]), 3 * a + b, 0, 1, 1)
for n in (3, 7, 9, 10, 11, 99, 100, 101, 127, 257, 999): part(f'{n} villages', BANK, s3(V(*range(1, n + 1)), [(v, v, 0, 0, 0) for v in range(1, n + 1)], over=LARGEST), n, 0, n, n); part(f'{n} villages, one known', BANK, s3(V(*range(1, n + 1)), [(n, 5, 0, 0, 0)], over=LARGEST, gaps=SKIP), 5, 0, 1, n)
for n in (3, 7, 9, 10, 11, 99, 100, 101, 257, 1001): ok(f'{n} features', s4(1, 1, [(1, 1, 1)] * n + [(1, 1, M)] * (n + 1)), 1, 0, 2 * n + 1, 0, n, 0, n + 1, 0)
for lo, hi, mean in ((3, 336, 77), (-333333, 1234567, 65537), (LOW, HIGH, 7654321), (-7, -4, -5)): ok(f'heights {lo} {hi} {mean}', s5([(1, lo, hi, mean), (2, 0, 0, 0)]), (mean + 1) // 2, 0, 2, 2, hi - lo, 0, (mean + 1) // 2, 0, 0, 0, -(mean // 2), 0)
ok('areas of no round kind', s5([(1, 0, 0, 1000003), (2, 0, 0, 7)], [(1, 9999999999991), (2, 3)], AREA), 1000003, 0, 2, 2, 0, 0, 0, 0, 0, 0, -999996, 0); ok('a third', s5([(1, 0, 0, 1000), (2, 0, 0, 0)], [(1, 1), (2, 2)], AREA), 333, 0, 2, 2, 0, 0, 667, 0, 0, 0, -333, 0)
for n in (3, 7, 10, 11, 101): ok(f'{n} without a number and {n} of two', s6([0] * n + [*range(1, n + 1)], [(v, g) for v in range(1, n + 1) for g in (5, 6)]), *a6([(1, v, g) for g in (5, 6) for v in range(1, n + 1)], n, n))
ok('villages and panchayats of no round kind', s6([333333, 7654321], [(333333, 98765), (12345671, 98765)]), *a6([(1, 333333, 98765), (2, 12345671, 98765), (3, 7654321, M)]))

# {1 Keys that stand together in the tree of the program}  Those that agree in what is left over 10^15, and 1 more than it, are kept in one place.
E15 = 10 ** 15
for v in (5, 1, 999):
    for w in (E15 + v - 1, 7 * E15 + v - 1):
        for a, b in ((v, w), (w, v), (w, w + E15)):
            n = f'{a} and {b}'
            part(f'people of {n}', GROUPS, s3(V(a), None, None, [(b, 3), (a, 4), (b, 5)]), 4, 0, 1, 1); part(f'a village without people, {n}', GROUPS, s3(V(a), None, None, [(b, 3)]), M, 2, 0, 1); part(f'the larger of {n}', GROUPS, s3(V(a, b), None, None, [(b, 3), (a, 4), (b, 3)], over=LARGEST), 4, 0, 2, 2)
            ok(f'ours is {n}', s6([a], [(b, 6), (a, 7)]), *a6([(1, a, 7)])); ok(f'ours has no line, {n}', s6([a], [(b, 6)]), *a6([(3, a, M)])); ok(f'added is {n}', s6([a], [(a, 7), (b, 7), (b, 6)]), *a6(sorted([(1, a, 7), (2, b, 7)], key=lambda r: r[1]))); ok(f'the panchayats are {n}', s6([1000], [(1000, a), (2000, b)]), *a6([(1, 1000, a)])); ok(f'two for one of {n}', s6([a, b], [(a, 7), (b, 8), (a, 7)]), *a6([(1, a, 7), (1, b, 8)]))
            if a == v: ok(f'a height of {n}', s5([(b, 1, 2, 9), (a, 1, 2, 3)], w=1000), M, 2, 1, 1000, *(x for k in range(1, 1001) for x in ((1, 0, M, 2) if k == a else (M, 2, M, 2)))); ok(f'the source of the mean, {n}', s5([(b, 1, 2, 9), (a, 1, 2, 3)], w=1000, gaps=SKIP), 3, 0, 1, 1000, *(x for k in range(1, 1001) for x in ((1, 0, 0, 0) if k == a else (M, 2, M, 2))))

# {1 Three lines and more of one key}  The first value comes again behind another one, which can be a blank, in each field of each layer.
for k in ((0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 0, 1), (0, 1, 0, 0), (0, 1, 2, 0), (0, 0, 1, 0), (0, 0, 0)):
    differ = 3 if len(set(k)) > 1 else 0
    for x in ((5, 6, 7), (4, M, 7), (M, 8, 6)):
        l = [x[j] for j in k]; why = differ or (4 if l[0] is M else 0); v = lambda n: M if why else n; n = f'{l}'; one = 0 if why else 1
        for f in range(4): part(f'distances, field {f}, {n}', COOP if f == 3 else BANK, s3(V(11), [(11, *(u if g == f else 0 for g in range(4))) for u in l]), v(l[0]), why, one, 1)
        for f in range(2): part(f'animals, field {f}, {n}', ANIMALS, s3(V(11), None, [(11, u, 1) if f == 0 else (11, 1, u) for u in l]), v(3 * l[0] + 1 if f == 0 else 3 + l[0]), why, one, 1)
        part(f'people, {n}', GROUPS, s3(V(11), None, None, [(11, u) for u in l]), v(l[0]), why, one, 1); ok(f'means, {n}', s5([(1, 0, 0, u) for u in l], w=1), v(l[0]), why, one, 1, 0, 0, M if why else 0, why)
        ok(f'hi, {n}', s5([(1, 0, u, 1) for u in l], w=1), 1, 0, 1, 1, v(l[0]), why, 0, 0); ok(f'lo, {n}', s5([(1, u, 1000, 1) for u in l], w=1), 1, 0, 1, 1, v(1000 - l[0]), why, 0, 0); ok(f'areas, {n}', s5([(1, 0, 0, 9)], [(1, u) for u in l], AREA, w=1), v(9), why, one, 1, 0, 0, M if why else 0, why)
    lists = [(1, ((11,), (12,), M)[j]) for j in k]; part(f'lists, {k}', GROUPS, s3(lists, None, None, [(11, 1), (12, 2)]), *((M, 3, 0, 0) if differ else (1, 0, 1, 1)))

if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='village-indicators-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_bytes('\n'.join(l for _, l, _ in E).encode())
        subprocess.run([str(pathlib.Path(sys.argv[1]).resolve()), i, o], check=True, stdout=subprocess.DEVNULL); got = o.read_text().split('\n')
    if got.pop() != '' or len(got) != len(E): sys.exit('another number of lines')
    names = [n for n, _, _ in E]
    if len(set(names)) != len(names): sys.exit(f'two examples have one name: {[n for n in names if names.count(n) > 1][:5]}')
    bad = []
    for (n, l, w), g in zip(E, got):
        # One figure of a watershed alone: a refusal is then no answer either.
        if n in PART: g = ' '.join(g.split()[1 + 4 * PART[n]:5 + 4 * PART[n]]) if g.startswith('0 ') else g
        # None: the question has to be accepted, and its numbers are not looked at.
        if g != w and not (w is None and g.startswith('0 ')): bad.append((n, l[:200], w, g[:200]))
    for n, l, w, g in bad[:int(os.environ.get('SHOW', 10))]: print(f'WRONG {n}: {l}\n  gives {g}\n  and not {w}')
    print(f'examples: {len(E)} questions, {len(bad)} wrong'); sys.exit(bool(bad))
