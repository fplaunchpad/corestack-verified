#!/usr/bin/env python3
"""examples.py PROGRAM: the worked examples of sections 5 to 9 of rule_1.md, with their answers written out; what can change a figure, with an answer that
differs on both sides; which cell gives the reason, with every one missing and every two; every limit with the number beside it; refusals, alone and two at once;
and questions made by chance that model.py answers too. Ends with 1 when an answer is another one. `examples.py PROGRAM written` asks only those whose answers stand here."""
import copy, itertools, os, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model as m
A14, E9, D23, X, text = m.A14, m.E9, m.D23, 10 ** 6, m.text; LAYER, LINE, DIFFER, BLANK, NONE, NO_CLASS = [(None, i) for i in range(1, 7)]
asked = []  # (group, name, line, answer)
def ask(group, name, l, want): asked.append((group, name, text(l) if isinstance(l, list) else l, want if isinstance(want, str) else text(want)))
def fig(v): return v if isinstance(v, tuple) else (v, 0)
def cs(l): return [fig(v) for v in l]
def words(l): return [m.M if v is None else v for v in l]
SCORES = {1: 100, 2: 66, 3: 33}
def scored(c): c = fig(c); return [*c, None if c[1] else SCORES[c[0]]]

# {1 Section 5}
WATER, LIMITS = (330_000, 660_000, 1), (100, 300, 0)  # the last one is 0 for in and 1 for out
def irrigated(name, villages, answers, gaps=1, absent=1, water=WATER, limits=LIMITS, g='examples of the rule'):
    """A village is (name, index, organic farming, numbers), and its answer (score, class of irrigation, class of works, works, how many are known)."""
    ask(g, name, m.works(gaps, absent, water, limits, [(n, fig(i), fig(o), cs(w)) for n, i, o, w in villages]), [0] + words(w for s, i, c, t, k in answers for w in (*fig(s), *scored(i), *scored(c), *fig(t), k)))
def rule_5():
    irrigated('5.1', [(None, 330_000, X, [50, 50])], [(830_000, 2, 2, 100, 2)]); irrigated('5.2', [(None, 329_999, 0, [150, 149]), (None, 660_000, 0, [150, 150]), (None, 660_001, 0, [150, 151]), (None, 0, 0, [50, 49])], [(330_000, 3, 2, 299, 2), (500_000, 2, 1, 300, 2), (500_000, 1, 1, 301, 2), (165_000, 3, 3, 99, 2)])
    irrigated('5.3', [('HIGH', 0, 500_000, [LINE] * 2)], [(415_000, 1, 3, 0, 2)]); irrigated('5.3 missing', [('HIGH', 0, 500_000, [LINE] * 2)], [(LINE, 1, LINE, LINE, 0)], absent=0)
    irrigated('5.4', [('Good', 900_000, BLANK, [400, BLANK])], [(BLANK, NO_CLASS, 1, 400, 1)]); irrigated('5.4 strict', [('Good', 900_000, 0, [400, BLANK])], [(BLANK, NO_CLASS, BLANK, BLANK, 1)], gaps=0)
    irrigated('5.5', [(None, BLANK, 335_000, [0])], [(332_500, BLANK, 3, 0, 1)]); irrigated('5.6', [(None, 0, 333_333, [0])], [(331_667, 3, 3, 0, 1)])
def more_5():
    g = 'section 5, more'; one = lambda name, v, a, **o: irrigated(name, [v], [a], g=g, **o)
    # Names. An index of 0 would be class 3, so a name that is not read shows, and class 3 by its name stands beside an index of class 1.
    for s, c in (('high', 1), ('High', 1), (' HIGH\t', 1), ('-hi gh', NO_CLASS), ('hi-gh', NO_CLASS), ('_high-', 1), ('highh', NO_CLASS), ('medium', 2), ('MEDIUM ', 2), ('low', 3), ('Low\n', 3), ('l ow', NO_CLASS), ('', 3), ('  ', 3), ('-_-', 3), ('no data', 3), ('No-Data', 3), ('NO  DATA', 3), ('nodata', NO_CLASS),
                 ('na', NO_CLASS), ('n/a', NO_CLASS), ('good', NO_CLASS), ('m\u00e9dium', NO_CLASS), ('low\u00a0', NO_CLASS), ('\uff28igh', NO_CLASS), ('\U0010ffff', NO_CLASS), ('1', NO_CLASS), ('x' * 1000, NO_CLASS), (' ' * 996 + 'high', 1)): one(f'name {s[-12:]!r}', (s, 0, 0, [0]), (165_000, c, 3, 0, 1))
    for s, c in (('low', 3), ('medium', 2), ('good', NO_CLASS), ('', 1), (None, 1)): one(f'name {s!r} and a high index', (s, X, 0, [0]), (165_000, c, 3, 0, 1))
    for i in (LAYER, LINE, DIFFER, BLANK, NONE):
        one(f'no name and the index {i[1]}', (None, i, 0, [0]), (165_000, i, 3, 0, 1)); one(f'an empty name and the index {i[1]}', ('-', i, 0, [0]), (165_000, i, 3, 0, 1)); one(f'a name and the index {i[1]}', ('low', i, 0, [0]), (165_000, 3, 3, 0, 1)); one(f'a wrong name and the index {i[1]}', ('ok', i, 0, [0]), (165_000, NO_CLASS, 3, 0, 1))
        one(f'organic farming {i[1]}', (None, X, i, [500]), (i, 1, 1, 500, 1)); one(f'works {i[1]}', (None, X, 0, [i, i]), (i, 1, i, i, 0), absent=0); one(f'organic farming {i[1]} and works', (None, X, i, [DIFFER, i]), (i, 1, DIFFER, DIFFER, 0), absent=0)
        z = i == LINE; one(f'works {i[1]} beside 400, skip', (None, X, 0, [i, 400]), (500_000, 1, 1, 400, 1 + z)); one(f'works {i[1]} beside 400, strict', (None, X, 0, [i, 400]), (500_000 if z else i, 1, 1 if z else i, 400 if z else i, 1 + z), gaps=0)
        one(f'works {i[1]} and no line, skip, zero', (None, X, 0, [i, LINE]), (165_000, 1, 3, 0, 1 + z))
    one('an index without a line is not read as 0', (None, LINE, LINE, [400]), (LINE, LINE, 1, 400, 1)); one('two reasons, strict', (None, 0, 0, [7, BLANK, DIFFER]), (BLANK, 3, BLANK, BLANK, 1), gaps=0); one('two reasons the other way', (None, 0, 0, [7, DIFFER, BLANK]), (DIFFER, 3, DIFFER, DIFFER, 1), gaps=0)
    one('no line and then a blank one, zero and strict', (None, 0, 0, [LINE, BLANK]), (BLANK, 3, BLANK, BLANK, 1), gaps=0)
    # Each side of each limit, for both classes, in and out. The limits of the two are not mixed up.
    for top in (0, 1):
        for v, c in ((0, 3), (9, 3), (10, 2), (11, 2), (19, 2), (20, 2 if top else 1), (21, 1)):
            one(f'index {v}, top {top}', (None, v, 0, [0]), (165_000, c, 3, 0, 1), water=(10, 20, top), limits=(5, 6, 1 - top)); one(f'works {v}, top {top}', (None, 0, 0, [v]), (SCORES[c] * 5000, 3, c, v, 1), limits=(10, 20, top), water=(5, 6, 1 - top))
        for v, c in ((9, 3), (10, 2 if top else 1), (11, 1)): one(f'one limit, index {v}, top {top}', (None, v, 0, [0]), (165_000, c, 3, 0, 1), water=(10, 10, top)); one(f'one limit, works {v}, top {top}', (None, 0, 0, [v]), (SCORES[c] * 5000, 3, c, v, 1), limits=(10, 10, top))
    one('the largest of all', (None, X, X, [X] * 1000), (X, 1, 1, E9, 1000), limits=(E9, E9, 0)); one('all works but one', (None, X, X, [X] * 999 + [X - 1]), (665_000, 1, 3, E9 - 1, 1000), limits=(E9, E9, 0))
    for o, s in ((0, 165_000), (1, 165_001), (2, 165_001), (3, 165_002), (X, 665_000), (X - 1, 665_000), (X - 2, 664_999)): one(f'organic farming {o}', (None, 0, o, [0]), (s, 3, 3, 0, 1))
    one('a score of 66 is no whole number of a mean of 66.5', (None, 0, 670_000, [200]), (665_000, 3, 2, 200, 1))
    # The figures of a village are its own, with names of different lengths before it.
    irrigated('three villages', [('low', X, 100, [1, 2, 3]), (None, 400_000, 200, [100, 50, BLANK]), ('medium', 0, 300, [900, LINE, 1])], [(165_050, 3, 3, 6, 3), (330_100, 2, 2, 150, 2), (500_150, 2, 1, 901, 3)], g=g)

# {1 Section 6}
HI = {1: 'schools', 3: 'health', 5: 'banks'}
def reached(name, villages, answers, far=0, near=1, le=2_000_000, lh=8_000_000, g='examples of the rule'):
    """The answer is the ten distances, the class and the ten numbers of known ones."""
    ask(g, name, m.services(far, near, le, lh, [cs(v) for v in villages]), [0] + words(w for ds, c, ks in answers for w in (*[w for d in ds for w in fig(d)], *scored(c), *ks)))
def km(l): return [v if isinstance(v, tuple) else 1000 * v for v in l]
ALL = [3, 3, 2, 3, 4, 4, 2, 1, 1, 1]
def rule_6():
    T = km([500, 1200, 1999, 12000, 7999, 30000, 3000, BLANK, 40000, BLANK, 20000, 100, 200, 300, 5000, 690, 5000, 20840, BLANK, BLANK, BLANK, 1000, LINE]); K = [3, 3, 1, 2, 4, 3, 0, 1, 0, 1]
    D = lambda health=BLANK, hospital=20000, later=690: km([1999, 7999, health, hospital, 5000, later, BLANK, 1000, LINE, 20840])
    reached('6.1', [T], [(D(), 1, K)]); reached('6.1 far skip', [T], [(D(3000), 1, K)], far=1); reached('6.1 near strict', [T], [(D(hospital=BLANK, later=BLANK), 1, K)], near=0)
    def two(e, h): return [e] * 3 + [h] * 3 + [5] * 17, [e, h] + [5] * 8
    L = [((2_000_000, 7_999_999), 2), ((1_999_999, 8_000_000), 2), ((2_000_001, 8_000_000), 2), ((2_000_001, 8_000_001), 3), ((1_999_999, 7_999_999), 1)]
    reached('6.2', [two(*p)[0] for p, _ in L], [(two(*p)[1], c, ALL) for p, c in L])
    S = T[:2] + [BLANK] + T[3:]; reached('6.3', [S], [([BLANK] + D()[1:], BLANK, [2] + K[1:])]); reached('6.3 skip', [S, S[:3] + [9_000_000] * 3 + S[6:]], [([1_200_000] + D(3000)[1:], 1, [2] + K[1:]), ([1_200_000, 9_000_000] + D(3000)[2:], 2, [2] + K[1:])], far=1)
    reached('6.4', [T[:3] + [BLANK, LINE, BLANK] + T[6:]], [([1_999_000, BLANK] + D()[2:], BLANK, [3, 0] + K[2:])]); reached('6.5', [two(2_004_000, 9_000_000)[0], two(1_996_000, 3_000_000)[0]], [(two(2_004_000, 9_000_000)[1], 3, ALL), (two(1_996_000, 3_000_000)[1], 1, ALL)])
GROUPS = [('far', 1, 3), ('near', 4, 6), ('far', 7, 8), ('near', 9, 11), ('far', 12, 15), ('near', 16, 19), ('near', 20, 21), ('near', 22, 22), ('near', 23, 23), ('near', 18, 18)]
def more_6():
    g = 'section 6, more'
    # Each class alone, nearer and farther than all others and missing: only its groups change, and a farther one only where the farthest counts, or it is alone.
    for i in range(1, 24):
        hit = [a <= i <= b for _, a, b in GROUPS]; alone = [a == b for _, a, b in GROUPS]
        for v in (50, 150):
            ds = [v if h and (s or (t == 'far') == (v > 100)) else 100 for h, s, (t, _, _) in zip(hit, alone, GROUPS)]; c = 2 if v == 50 and 4 <= i <= 6 else 3 if v == 150 and i <= 3 else 2 if v == 150 else 2
            reached(f'class {i} at {v}', [[100] * (i - 1) + [v] + [100] * (23 - i)], [(ds, c, ALL)], le=100, lh=99, g=g)
        for r in (LAYER, LINE, DIFFER, BLANK, NONE):
            for far, near in itertools.product((0, 1), (0, 1)):
                lost = [h and (s or not (far if t == 'far' else near)) for h, s, (t, _, _) in zip(hit, alone, GROUPS)]
                reached(f'class {i} missing with {r[1]}, far {far}, near {near}', [[100] * (i - 1) + [r] + [100] * (23 - i)], [([r if x else 100 for x in lost], r if lost[0] or lost[1] else 2, [k - h for k, h in zip(ALL, hit)])], far=far, near=near, le=100, lh=99, g=g)
    # Every two classes missing, with different reasons: the first of the group is named, and for the class the schools before higher education.
    for i, j in itertools.combinations(range(1, 24), 2):
        for a, b in ((BLANK, LAYER), (LAYER, BLANK)):
            l = [100] * 23; l[i - 1], l[j - 1] = a, b; ds = [a if x <= i <= y else b if x <= j <= y else 100 for _, x, y in GROUPS]
            reached(f'classes {i} and {j} missing', [l], [(ds, ds[0] if ds[0] != 100 else ds[1] if ds[1] != 100 else 2, [k - (x <= i <= y) - (x <= j <= y) for k, (_, x, y) in zip(ALL, GROUPS)])], near=0, le=100, lh=99, g=g)
    # The two distances against the two limits, each below, at and above: beyond both is 3, within both is 1.
    for e, h in itertools.product((-1, 0, 1), (-1, 0, 1)): reached(f'e {e}, h {h}', [[70 + e] * 3 + [30 + h] * 3 + [5] * 17], [([70 + e, 30 + h] + [5] * 8, 3 if e == h == 1 else 1 if e == h == -1 else 2, ALL)], le=70, lh=30, g=g)
    reached('the largest distances', [[D23] * 23, [0] * 23], [([D23] * 10, 2, ALL), ([0] * 10, 1, ALL)], le=D23, lh=D23, g=g); reached('limits of 0', [[0] * 23, [1] * 23], [([0] * 10, 2, ALL), ([1] * 10, 3, ALL)], le=0, lh=0, g=g)
    reached('two villages', [[BLANK] * 23, list(range(1, 24))], [([BLANK] * 10, BLANK, [0] * 10), ([3, 4, 8, 9, 15, 16, 20, 22, 23, 18], 1, ALL)], g=g)

# {1 Section 7}
def homes(name, records, answers, gaps=1, g='examples of the rule'):
    """A record is (settlement, type, households), and a group of the answer (first record, records, households, how many are known)."""
    ask(g, name, m.settlements(gaps, [(s, t, fig(c)) for s, t, c in records]), [0] + words(w for f, n, h, k in answers for w in (f, n, *fig(h), k)))
def rule_7():
    A = [('Asha', None, 5), ('asha ', None, BLANK), ('NA', None, 2), ('Aba', None, 0), (None, None, 3)]; homes('7.1', A, [(4, 1, 0, 1), (1, 2, 5, 1), (3, 2, 5, 2)]); homes('7.2', A, [(4, 1, 0, 1), (1, 2, BLANK, 1), (3, 2, 5, 2)], gaps=0)
    homes('7.3', [('Asha', 'Pond', 4), ('Asha', None, 1), ('Asha', 'check-dam', 2), ('asha', 'POND', 3), ('Asha Nagar', 'Pond', BLANK)], [(3, 1, 2, 1), (1, 2, 7, 2), (2, 1, 1, 1), (5, 1, BLANK, 0)]); homes('7.4', [], [])
def more_7():
    g = 'section 7, more'; one = lambda n: (n, 1, n, 1)
    # Names in the order of their characters, each its own group, and no name last. The households are the number of the record.
    for what, l, order in (('names', ['b', 'a', 'B ', 'ab', 'a b', '\u00e9', 'z', '\U00010000', '\uffff', '10', '9', None], [10, 11, 2, 5, 4, 1, 7, 6, 9, 8, 12]),):
        for side in (0, 1):
            r = [(s, None, i) if side == 0 else (None, s, i) for i, s in enumerate(l, 1)]; homes(f'{what}, side {side}', r, [(1, 2, 4, 2) if i == 1 else one(i) for i in order], g=g)
    blanks = [None, '', ' ', '-', '_-_', 'na', 'NA', 'n/a', 'N/A ', 'no data', 'No_Data', '\t']
    for side in (0, 1):
        r = [(s, 'q', 1) if side == 0 else ('q', s, 1) for s in blanks]; homes(f'no name in many words, side {side}', r + [('zz', 'q', 7) if side == 0 else ('q', 'zz', 7)], [(13, 1, 7, 1), (1, 12, 12, 12)], g=g)
    for s in ('n a', 'none', 'nil', 'nodata', 'n\\a', '0', 'null'): homes(f'{s} is a name', [(None, None, 1), (s, None, 2)], [(2, 1, 2, 1), (1, 1, 1, 1)], g=g)
    homes('one name in many spellings', [('Asha Nagar', 'x', 1), ('asha-nagar', 'X', 2), (' ASHA__NAGAR ', ' x', 4), ('asha\tnagar', 'x-', 8), ('ashanagar', 'x', 16), ('\u00c9', 'x', 32), ('\u00e9', 'x', 64)], [(1, 4, 15, 4), (5, 1, 16, 1), (6, 1, 32, 1), (7, 1, 64, 1)], g=g)
    homes('the settlement before the type', [('b', 'a', 1), ('a', 'b', 2), ('a', None, 3), (None, 'a', 4), (None, None, 5), ('b', 'A', 6)], [(2, 1, 2, 1), (3, 1, 3, 1), (1, 2, 7, 2), (4, 1, 4, 1), (5, 1, 5, 1)], g=g)
    homes('a name in the other place', [('a', 'b', 1), ('b', 'a', 2), ('ab', None, 3), ('a', 'b', 4)], [(1, 2, 5, 2), (3, 1, 3, 1), (2, 1, 2, 1)], g=g)
    for r1, r2 in itertools.permutations((LAYER, LINE, DIFFER, BLANK, NONE), 2):
        l = [('a', None, r1), ('b', None, r2), ('a', None, r2), ('b', None, 9), ('a', None, r1)]; homes(f'reasons {r1[1]} and {r2[1]}, skip', l, [(1, 3, r1, 0), (2, 2, 9, 1)], g=g); homes(f'reasons {r1[1]} and {r2[1]}, strict', l, [(1, 3, r1, 0), (2, 2, r2, 1)], gaps=0, g=g)
    homes('the largest', [('a', None, 10 ** 7)] * 3, [(1, 3, 3 * 10 ** 7, 3)], g=g); homes('0 is a number', [('a', None, 0), ('a', None, BLANK)], [(1, 2, 0, 1)], g=g)
    homes('names of 1,000 characters', [('y' * 1000, 'z' * 1000, 1), ('y' * 999, None, 2), ('Y' * 1000, 'Z' * 1000, 3)], [(2, 1, 2, 1), (1, 2, 4, 2)], g=g)

# {1 Section 8}
EQ, NE, GT, LT, GE, LE = range(1, 7)
def pattern(name, asked_, lists, data, marks, counts, none, answers, by=0, op=GT, limit=170_000, gaps=1, unknown=1, absent=0, W=None, F=1, g='examples of the rule'):
    """The answer is the marks, how many are 1, 0 and M, how many watersheds have no known list, and for each village (figure, known, all)."""
    ask(g, name, m.villages(by, op, limit, gaps, unknown, absent, W or len(marks), F, asked_, lists, data), [0] + words([w for v in marks for w in fig(v)] + [*counts, none] + [w for v, k, n in answers for w in (*fig(v), k, n)]))
LISTS = [(1, [11, 12]), (2, [12, 13]), (3, [13, 99])]; V = [(11, [180_000]), (12, [170_000]), (13, [None])]; N = [(1, [60, 39]), (2, [60, 40])]; FOUR = [11, 12, 13, 14]
def rule_8():
    none = (NONE, 0, 0); few = dict(by=1, op=LT, limit=100, F=2)
    pattern('8.1', FOUR, LISTS, V, [1, 0, 0, LINE], (2, 1, 1), 1, [(1, 1, 1), (1, 2, 2), (0, 2, 2), none]); pattern('8.2', FOUR, LISTS, V, [1, BLANK, BLANK, LINE], (2, 0, 2), 1, [(1, 1, 1), (1, 1, 2), (BLANK, 0, 2), none], unknown=0)
    pattern('8.2 strict', FOUR, LISTS, V, [1, BLANK, BLANK, LINE], (1, 0, 3), 1, [(1, 1, 1), (BLANK, 1, 2), (BLANK, 0, 2), none], unknown=0, gaps=0); pattern('8.3', FOUR, LISTS, N, [1, 0, LINE, LINE], (2, 1, 1), 1, [(1, 1, 1), (1, 2, 2), (0, 1, 2), none], **few)
    pattern('8.3 zero', FOUR, LISTS, N, [1, 0, 1, 1], (3, 0, 1), 1, [(1, 1, 1), (1, 2, 2), (1, 2, 2), none], absent=1, **few); pattern('8.3 strict', FOUR, LISTS, N, [1, 0, LINE, LINE], (2, 0, 2), 1, [(1, 1, 1), (1, 2, 2), (LINE, 1, 2), none], gaps=0, **few)
    B = [N[0], (2, [60, None])]; pattern('8.4', FOUR, LISTS, B, [1, 1, LINE, LINE], (3, 0, 1), 1, [(1, 1, 1), (1, 2, 2), (1, 1, 2), none], **few); pattern('8.4 strict', FOUR, LISTS, B, [1, BLANK, LINE, LINE], (1, 0, 3), 1, [(1, 1, 1), (BLANK, 1, 2), (BLANK, 0, 2), none], gaps=0, **few)
    for v, k in ((170_040, 1), (170_000, 0)): pattern(f'8.5 {v}', FOUR, LISTS, [(11, [v])], [k, 0, 0, LINE], (2 * k, 3 - 2 * k, 1), 1, [(k, 1, 1), (k, 2, 2), (0, 2, 2), none])
    pattern('8.6', FOUR, None, V, [LAYER] * 4, (0, 0, 4), 4, [none] * 4); pattern('8.7', FOUR, [(1, [11]), (1, [12]), (2, None), (3, [0, 11])], V, [DIFFER, BLANK, 1, LINE], (1, 0, 3), 3, [(1, 1, 1), none, none, none])
def more_8():
    g = 'section 8, more'; OK = {EQ: (0, 1, 0), NE: (1, 0, 1), GT: (0, 0, 1), LT: (1, 0, 0), GE: (0, 1, 1), LE: (1, 1, 0)}; P = lambda *a, **o: pattern(*a, g=g, **o)
    for op, l in OK.items():
        for d, ok in zip((-1, 0, 1), l):
            for x in (-50, 0, A14 - 1, 1 - A14, -10 ** 12): P(f'op {op}, {d} beside {x}', [5], [(1, [5])], [(5, [x + d])], [ok], (ok, 1 - ok, 0), 0, [(ok, 1, 1)], op=op, limit=x)
            P(f'works, op {op}, {d} beside 100', [5], [(1, [5])], [(1, [60, 40 + d])], [ok], (ok, 1 - ok, 0), 0, [(ok, 1, 1)], op=op, limit=100, by=1, F=2)
        for unknown in (0, 1):
            P(f'a blank village, op {op}, unknown {unknown}', [5], [(1, [5])], [(5, [None])], [0 if unknown else BLANK], (0, unknown, 1 - unknown), 0, [(0, 1, 1) if unknown else (BLANK, 0, 1)], op=op, unknown=unknown)
            P(f'blank works, op {op}, unknown {unknown}', [5], [(1, [5])], [(1, [None])], [BLANK], (0, 0, 1), 0, [(BLANK, 0, 1)], op=op, unknown=unknown, by=1)
    known = -10 ** 12; P('a known amount that is the mark of a missing one', [5], [(1, [5])], [(5, [known]), (5, [known])], [1], (1, 0, 0), 0, [(1, 1, 1)], op=EQ, limit=known, unknown=0); P('the same beside a blank', [5], [(1, [5])], [(5, [known]), (5, [None])], [DIFFER], (0, 0, 1), 0, [(DIFFER, 0, 1)], op=EQ, limit=known, unknown=0)
    # A cell of the layer of villages, with its four reasons, and of the layer of works.
    for name, data, c in (('no layer', None, LAYER), ('no line', [], LINE), ('no line of it', [(6, [9])], LINE), ('two values', [(5, [9]), (5, [8])], DIFFER), ('two values, one blank', [(5, [None]), (5, [9])], DIFFER), ('blank twice', [(5, [None]), (6, [1]), (5, [None])], BLANK), ('twice the same', [(5, [9]), (5, [9])], 1)):
        for unknown in (0, 1):
            v = 0 if unknown and c != 1 else c; P(f'villages, {name}, unknown {unknown}', [5], [(1, [5])], data, [v], (int(v == 1), int(v == 0), int(isinstance(v, tuple))), 0, [(v, 0 if isinstance(v, tuple) else 1, 1)], op=GE, limit=9, unknown=unknown)
        w = None if data is None else [(k - 4, v) for k, v in data]; P(f'works, {name}', [5], [(1, [5])], w, [c], (int(c == 1), 0, int(c != 1)), 0, [(c, int(c == 1), 1)], op=GE, limit=9, by=1)
        z = 0 if c == LINE else c; P(f'works, {name}, zero', [5], [(1, [5])], w, [z], (int(z == 1), int(z == 0), int(isinstance(z, tuple))), 0, [(z, 0 if isinstance(z, tuple) else 1, 1)], op=GE, limit=9, by=1, absent=1)
    # A list: with its three reasons, empty, with entries twice, below 1, and in another order.
    D = [(5, [9]), (6, [1]), (7, [None])]
    for name, lists, mark, none, n in (('no layer', None, LAYER, 1, 0), ('no line', [], LINE, 1, 0), ('blank', [(1, None)], BLANK, 1, 0), ('two orders', [(1, [5, 6]), (1, [6, 5])], DIFFER, 1, 0), ('one with an entry twice', [(1, [5]), (1, [5, 5])], DIFFER, 1, 0), ('a blank and a list', [(1, None), (1, [5])], DIFFER, 1, 0),
                                       ('twice the same', [(1, [6, 5]), (1, [6, 5])], 1, 0, 1), ('empty', [(1, [])], 0, 0, 0), ('only 0 and below', [(1, [0, -5])], 0, 0, 0), ('0 beside a village', [(1, [0, 5, -1])], 1, 0, 1), ('the village twice', [(1, [5, 6, 5])], 1, 0, 1), ('of watershed 2', [(2, [5])], LINE, 1, 0), ('beyond 10^9', [(1, [10 ** 30, 5])], 1, 0, 1)):
        for unknown in (0, 1): P(f'list: {name}, unknown {unknown}', [5], lists, D, [mark], (n, 0, 1 - n), none, [(1, 1, 1) if n else (NONE, 0, 0)], op=GE, limit=9, unknown=unknown)
    P('works need no list', [5], None, [(1, [9])], [1], (0, 0, 1), 1, [(NONE, 0, 0)], op=GE, limit=9, by=1); P('no village and no known one', [], [(1, [])], None, [0], (0, 0, 0), 0, [], unknown=0)
    # The first missing village of the list gives the reason, and a village that passes ends it.
    E = [(5, [9]), (6, [1]), (7, [None]), (8, [1]), (8, [2])]
    for l, o, f in (([6, 7, 8], BLANK, 0), ([6, 8, 7], DIFFER, 0), ([4, 8, 7], LINE, 0), ([8, 5], 1, 1), ([5, 8], 1, 1), ([6], 0, 0), ([6, 0, 7, 4], BLANK, 0), ([0, 4], LINE, 0)):
        for unknown, v in ((0, o), (1, f)): k = int(not isinstance(v, tuple)); P(f'the list {l}, unknown {unknown}', [9], [(1, l), (2, [9])], E, [v, LINE if not unknown else 0], (0, int(unknown), 1 - int(unknown)), 0, [(0, 1, 1) if unknown else (LINE, 0, 1)], op=GE, limit=9, unknown=unknown)
    # A village by the marks of its watersheds, with every two of them and both ways with a gap.
    W3 = {1: [90], 0: [10], 'b': [None], 'l': None}
    for a, b, c in itertools.product(W3, repeat=3):
        marks = [{1: 1, 0: 0, 'b': BLANK, 'l': LINE}[x] for x in (a, b, c)]; data = [(i, W3[x]) for i, x in enumerate((a, b, c), 1) if x != 'l']; k = [x for x in marks if not isinstance(x, tuple)]; lost = [x for x in marks if isinstance(x, tuple)]
        for gaps in (0, 1):
            v = lost[0] if lost and not (gaps and k) else max(k); P(f'marks {a} {b} {c}, gaps {gaps}', [7], [(i, [7]) for i in (1, 2, 3)], data, marks, (int(v == 1), int(v == 0), int(isinstance(v, tuple))), 0, [(v, len(k), 3)], op=GT, limit=50, by=1, gaps=gaps)
    P('gaps are for the works and for the villages', [7], [(1, [7]), (2, [7])], [(1, [60, None]), (2, [None, None])], [1, BLANK], (1, 0, 0), 0, [(1, 1, 2)], op=LT, limit=100, by=1, F=2); P('the same, strict', [7], [(1, [7]), (2, [7])], [(1, [60, None]), (2, [0, 1])], [BLANK, 1], (0, 0, 1), 0, [(BLANK, 1, 2)], op=LT, limit=100, by=1, F=2, gaps=0)
    P('each number is looked up on its own', [7], [(1, [7])], [(1, [60, 5, None]), (1, [60, 6, None])], [1], (1, 0, 0), 0, [(1, 1, 1)], op=EQ, limit=60, by=1, F=3); P('the first of them, strict', [7], [(1, [7])], [(1, [60, 5, None]), (1, [60, 6, None])], [DIFFER], (0, 0, 1), 0, [(DIFFER, 0, 1)], op=EQ, limit=60, by=1, F=3, gaps=0)
    P('a village marks its neighbours', [1, 2, 3], [(1, [1, 2]), (2, [2, 3])], [(1, [5]), (2, [0]), (3, [0])], [1, 0], (2, 1, 0), 0, [(1, 1, 1), (1, 2, 2), (0, 1, 1)], limit=1); P('a village that no list has, with data', [3], [(1, [1])], [(1, [5]), (3, [5])], [1], (0, 0, 1), 0, [(NONE, 0, 0)], limit=1)
    P('lines of other watersheds', [5], [(2, [6]), (1, [5]), (9, [5]), (10 ** 30, [5])], [(5, [9]), (10 ** 30, [1])], [1, 0], (1, 0, 0), 0, [(1, 1, 1)], op=GE, limit=9); P('in the order of the question', [6, E9, 5, 1], [(1, [5, 6]), (2, [E9])], [(5, [9])], [1, 0], (2, 1, 1), 0, [(1, 1, 1), (0, 1, 1), (1, 1, 1), (NONE, 0, 0)], op=GE, limit=9)
    P('an entry twice counts once', [5], [(1, [5, 5]), (2, [6, 5, 6])], [(6, [9])], [0, 1], (1, 0, 0), 0, [(1, 2, 2)], op=GE, limit=9)

# {1 What goes from step to step}  Every state of three cells in a row, with each word for the gaps and with limits at 0, and inputs longer than ten.
def after(l, gaps):
    """The first missing one of a list of cells, or 0 when it does not count."""
    lost = [c for c in l if isinstance(c, tuple)]; return lost[0] if lost and (not gaps or len(lost) == len(l)) else 0
def between():
    g = 'between the steps'; R3 = list(itertools.product((0, 7, LAYER, LINE, BLANK), repeat=3)); low = lambda v: 3 if v == 0 else 1
    for l, gaps in itertools.product(R3, (0, 1)):
        lost = after(l, gaps); known = [v for v in l if not isinstance(v, tuple)]; total = lost or sum(known)
        homes(f'households {l}, gaps {gaps}', [('a', None, v) for v in l], [(1, 3, total, len(known))], gaps=gaps, g=g)
        for absent in (0, 1):
            w = [0 if absent and v == LINE else v for v in l]; lost = after(w, gaps); known = [v for v in w if not isinstance(v, tuple)]; total = lost or sum(known); c = lost or (1 if total >= 7 else 2)
            irrigated(f'works {l}, gaps {gaps}, absent {absent}', [(None, 0, 100, l)], [(lost or SCORES[c] * 5000 + 50, 1, c, total, len(known))], gaps=gaps, absent=absent, water=(0, 0, 0), limits=(0, 7, 0), g=g)
            for op, limit, ok in ((GE, 0, total if lost else 1), (GT, 0, total if lost else int(total > 0)), (EQ, 0, total if lost else int(total == 0)), (LE, 7, total if lost else int(total <= 7))):
                data = None if l == (LAYER,) * 3 else [(2, [1, 1, 1]), (1, [v if not isinstance(v, tuple) else None for v in l])]
                if LAYER in l and l != (LAYER,) * 3 or LINE in l: continue  # for one watershed the layer and its line are missing for all numbers or for none
                k = int(not isinstance(ok, tuple)); pattern(f'works {l}, op {op} {limit}, gaps {gaps}, absent {absent}', [5], [(1, [5])], data, [ok], (int(ok == 1), int(ok == 0), 1 - k), 0, [(ok, k, 1)], by=1, op=op, limit=limit, gaps=gaps, absent=absent, F=3, g=g)
    # A list of three villages: each passes, fails, is blank, has no line, or two. With limits at 0 a missing one is not taken for 0.
    data = [(1, [1]), (2, [-1]), (3, [None]), (5, [1]), (5, [2])]; what = {1: 1, 2: 0, 3: BLANK, 4: LINE, 5: DIFFER}
    for l, unknown in itertools.product(itertools.product(what, repeat=3), (0, 1)):
        for op, limit, turn in ((GT, 0, 0), (GE, 0, 0), (GE, 1, 0), (LT, 0, 1), (LE, 0, 1), (NE, 1, 1), (EQ, 1, 0)):
            s = [what[v] if isinstance(what[v], tuple) else what[v] ^ turn for v in l]; lost = [c for c in s if isinstance(c, tuple)]; v = 1 if 1 in s else lost[0] if lost and not unknown else 0; k = int(not isinstance(v, tuple))
            pattern(f'the list {l}, op {op} {limit}, unknown {unknown}', [9], [(1, list(l)), (2, [9])], data, [v, 0 if unknown else LINE], (0, unknown, 1 - unknown), 0, [(0, 1, 1) if unknown else (LINE, 0, 1)], op=op, limit=limit, unknown=unknown, g=g)
    # The class by an index or works of 0 beside limits of 0, and what is missing there.
    for top, c in ((0, 1), (1, 2)):
        for i in (0, LINE, BLANK): irrigated(f'limits of 0, index {i}, top {top}', [(None, i, 0, [0])], [(SCORES[c] * 5000, i if i != 0 else c, c, 0, 1)], water=(0, 0, top), limits=(0, 0, top), g=g); irrigated(f'limits of 0, works {i}, top {top}', [(None, 0, 0, [i])], [(i or SCORES[c] * 5000, c, i or c, i, int(i == 0))], absent=0, water=(0, 0, top), limits=(0, 0, top), g=g)
    for far, near, a, b in itertools.product((0, 1), (0, 1), (0, BLANK, LINE), (0, LAYER, DIFFER)): reached(f'limits of 0, {a} and {b}, far {far}, near {near}', [[a] * 3 + [b] * 3 + [5] * 17], [([a, b] + [5] * 8, a or b or 2, [3 * (a == 0), 3 * (b == 0)] + ALL[2:])], far=far, near=near, le=0, lh=0, g=g)
    # Every two of the 23 classes, missing with skip: a group has its distance until all of its classes are missing.
    for i, j in itertools.combinations(range(1, 24), 2):
        for far, near in ((0, 1), (1, 0), (1, 1)):
            l = [100] * 23; l[i - 1], l[j - 1] = BLANK, LAYER; ds = [(BLANK if x <= i <= y else LAYER if x <= j <= y else 100) if not (far if t == 'far' else near) or y - x + 1 == (x <= i <= y) + (x <= j <= y) else 100 for t, x, y in GROUPS]
            reached(f'classes {i} and {j} missing, far {far}, near {near}', [l], [(ds, ds[0] if ds[0] != 100 else ds[1] if ds[1] != 100 else 2, [k - (x <= i <= y) - (x <= j <= y) for k, (_, x, y) in zip(ALL, GROUPS)])], far=far, near=near, le=100, lh=99, g=g)
    # Twelve and more of all that is repeated. Only the last one decides.
    for gaps in (0, 1):
        irrigated(f'twelve works, the last alone is not 0, gaps {gaps}', [(None, 0, 0, [0] * 11 + [300])] * 12 + [(None, 0, 0, [0] * 11 + [299])], [(500_000, 3, 1, 300, 12)] * 12 + [(330_000, 3, 2, 299, 12)], gaps=gaps, g=g); irrigated(f'twelve works, the last alone is missing, gaps {gaps}', [(None, 0, 0, [30] * 11 + [BLANK])], [(500_000, 3, 1, 330, 11) if gaps else (BLANK, 3, BLANK, BLANK, 11)], gaps=gaps, g=g)
        homes(f'fifteen records, gaps {gaps}', [('a', None, 0)] * 14 + [('a', None, 7)], [(1, 15, 7, 15)], gaps=gaps, g=g); homes(f'fifteen records, the last one missing, gaps {gaps}', [('a', None, 1)] * 14 + [('A', None, BLANK)], [(1, 15, 14 if gaps else BLANK, 14)], gaps=gaps, g=g)
        pattern(f'twelve numbers of works, gaps {gaps}', [5], [(1, [5])], [(1, [0] * 11 + [9])], [1], (1, 0, 0), 0, [(1, 1, 1)], by=1, op=GE, limit=9, F=12, gaps=gaps, g=g); pattern(f'twelve numbers of works, the last one missing, gaps {gaps}', [5], [(1, [5])], [(1, [1] * 11 + [None])], [1 if gaps else BLANK], (gaps, 0, 1 - gaps), 0, [(1, 1, 1) if gaps else (BLANK, 0, 1)], by=1, op=GE, limit=9, F=12, gaps=gaps, g=g)
        for last, w in ((1, 1), (0, 0), (None, None)):
            c = BLANK if w is None else w; f = c if w != None or not gaps else 0; k = 13 if w is None else 14
            pattern(f'fourteen watersheds, the last {last}, gaps {gaps}', [5, 6], [(i, [5]) for i in range(1, 15)], [(i, [0]) for i in range(1, 14)] + [(14, [last])], [0] * 13 + [c], (int(f == 1), int(f == 0), 1 + int(f == BLANK)), 0, [(f, k, 14), (NONE, 0, 0)], by=1, op=GE, limit=1, gaps=gaps, g=g)
    long = list(range(101, 121)); pattern('a list of twenty villages, the last one passes', [120, 101], [(1, long)], [(v, [int(v == 120)]) for v in long], [1], (2, 0, 0), 0, [(1, 1, 1)] * 2, op=GE, limit=1, g=g); pattern('a list of twenty villages, the last one is missing', [120, 101], [(1, long)], [(v, [0]) for v in long[:-1]], [LINE], (0, 0, 2), 0, [(LINE, 0, 1)] * 2, op=GE, limit=1, unknown=0, g=g)
    pattern('twenty villages asked for', long, [(1, long[:-1]), (2, long[-1:])], [(120, [1])], [0, 1], (1, 19, 0), 0, [(0, 1, 1)] * 19 + [(1, 1, 1)], op=GE, limit=1, g=g); pattern('fourteen lines of one key, the last one differs', [5], [(1, [5])], [(5, [1])] * 13 + [(5, [2])], [DIFFER], (0, 0, 1), 0, [(DIFFER, 0, 1)], op=GE, limit=1, unknown=0, g=g)
    pattern('fourteen lists of one watershed, the last one differs', [5], [(1, [5])] * 13 + [(1, [5, 6])], [(5, [1])], [DIFFER], (0, 0, 1), 1, [(NONE, 0, 0)], op=GE, limit=1, g=g)

def few_known():
    g = 'few are known, or beyond a usual size'
    # skip: one known number is enough, however many are missing. All other distances are 100, and le = lh = 100 gives class 2.
    for i in range(12, 16):
        l = [100] * 23; l[11:15] = [BLANK] * 4; l[i - 1] = 70; reached(f'one of the four banks is known, {i}', [l], [([100] * 4 + [70] + [100] * 5, 2, [3, 3, 2, 3, 1, 4, 2, 1, 1, 1])], far=1, le=100, lh=100, g=g)
    for i in range(16, 20):
        l = [100] * 23; l[15:19] = [BLANK] * 4; l[i - 1] = 70; own = 70 if i == 18 else BLANK; reached(f'one of the four behind the harvest is known, {i}', [l], [([100] * 5 + [70] + [100] * 3 + [own], 2, [3, 3, 2, 3, 4, 1, 2, 1, 1, int(i == 18)])], far=1, le=100, lh=100, g=g)
    irrigated('one of twelve works is known', [('low', 0, 0, [BLANK] * 11 + [400])], [(500_000, 3, 1, 400, 1)], g=g); homes('one of twelve records is known', [('a', None, BLANK)] * 11 + [('a', None, 7)], [(1, 12, 7, 1)], g=g)
    pattern('one of twelve numbers is known', [5], [(1, [5])], [(1, [None] * 11 + [9])], [1], (1, 0, 0), 0, [(1, 1, 1)], by=1, op=GE, limit=9, F=12, g=g)
    # An entry of a list has no range, and an amount none but that of an amount; a limit of irrigation can be above every index.
    pattern('the village that passes is beyond 10^9', [5], [(1, [5, E9 + 1])], [(5, [1]), (E9 + 1, [9])], [1], (1, 0, 0), 0, [(1, 1, 1)], op=GE, limit=9, g=g)
    for op, ok in ((EQ, 0), (NE, 1), (GT, 1), (LT, 0), (GE, 1), (LE, 0)): pattern(f'0 works beside a limit of -1, op {op}', [5], [(1, [5])], [(1, [0])], [ok], (ok, 1 - ok, 0), 0, [(ok, 1, 1)], by=1, op=op, limit=-1, g=g)
    # A village without a line in its table has no amount, whatever [absent] is: that word is for the works of a watershed.
    for unknown, mark in ((0, LINE), (1, 0)):
        k = unknown; pattern(f'a village without a line is not 0 with absent = zero, unknown {unknown}', [5, 6], [(1, [5]), (2, [5, 6])], [(6, [9])], [mark] * 2, (0, 2 * k, 2 - 2 * k), 0, [(mark, 2 * k, 2), (mark, k, 1)], op=LE, limit=0, unknown=unknown, absent=1, g=g)
    irrigated('limits of irrigation up to 10^9', [(None, X, 0, [0])], [(165_000, 2, 3, 0, 1)], water=(0, E9, 0), g=g)

def two_rare():
    """A case for each limit that the rule does not have: beyond a usual size, or two rare things together. Each answer is worked out by hand."""
    g = 'no limit of ours'; near = lambda *l: [*l] + [5] * (23 - len(l)); km999 = 10 ** 9
    irrigated('one of 21 works is known, with a score', [(None, 0, 500_000, [BLANK] * 20 + [400])], [(750_000, 3, 1, 400, 1)], g=g)
    irrigated('thirteen works, strict, the first and the last missing', [(None, 0, 0, [BLANK] + [1] * 11 + [DIFFER])], [(BLANK, 3, BLANK, BLANK, 11)], gaps=0, g=g)
    irrigated('39 works in forty numbers', [(None, 0, 0, [39] + [0] * 39)], [(500_000, 3, 1, 39, 40)], limits=(10, 20, 0), g=g)
    reached('a school at 1,000 km and a college near', [near(km999, km999, km999)], [([km999] + [5] * 9, 2, ALL)], g=g)
    reached('one known school, within both limits', [near(BLANK, BLANK, 50)], [([50] + [5] * 9, 1, [1] + ALL[1:])], far=1, g=g)
    reached('a college at 0 beside two others', [near(5, 5, 5, 100, 0, 100)], [([5, 0] + [5] * 8, 1, ALL)], le=10, lh=10, g=g)
    reached('one school at 200 km beside two near ones', [near(5, 2 * 10 ** 8, 5)], [([2 * 10 ** 8] + [5] * 9, 2, ALL)], g=g)
    homes('eleven times the largest number', [('a', None, 10 ** 7)] * 11, [(1, 11, 110_000_000, 11)], g=g)
    homes('51 groups', [(f'v{i:02}', None, i) for i in range(51)], [(i + 1, 1, i, 1) for i in range(51)], g=g)
    pattern('a village on 51 watersheds, the last one is marked', [5], [(w, [5]) for w in range(1, 52)], [(w, [9 * (w == 51)]) for w in range(1, 52)], [0] * 50 + [1], (1, 0, 0), 0, [(1, 51, 51)], by=1, op=GE, limit=9, g=g)
    pattern('one of 21 villages without a line, open', [1], [(1, list(range(1, 22)))], [(v, [0]) for v in range(1, 21)], [LINE], (0, 0, 1), 0, [(LINE, 0, 1)], op=GE, limit=9, unknown=0, g=g)
    pattern('1,001 watersheds, open', [5], [(1, [5])], [(5, [None])], [BLANK] + [LINE] * 1000, (0, 0, 1), 1000, [(BLANK, 0, 1)], unknown=0, g=g)
    for op, ok in ((LT, 1), (LE, 1), (NE, 1), (EQ, 0), (GT, 0), (GE, 0)): pattern(f'an amount of 0 beside a limit of 100, op {op}', [5], [(1, [5])], [(5, [0])], [ok], (ok, 1 - ok, 0), 0, [(ok, 1, 1)], op=op, limit=100, g=g)
    pattern('a list of 501 villages, the last one passes', [501], [(1, list(range(1, 502)))], [(501, [9])], [1], (1, 0, 0), 0, [(1, 1, 1)], op=GE, limit=9, g=g)

# {1 Limits and refusals}
HERE = {5: dict(gaps=1, absent=0, water=[1, 2, 0], limits=[3, 4, 1], villages=[['low', [7, 0], [8, 0], [[9, 0], [5, 0]]], [None, [None, 4], [1, 0], [[None, 2], [3, 0]]]], F=2),
 6: dict(far=1, near=0, le=70, lh=80, villages=[[[i + 5, 0] for i in range(23)], [[None, 3] if i % 7 == 0 else [i, 0] for i in range(23)]]), 7: dict(gaps=1, records=[['a', None, [5, 0]], [None, 'b', [None, 4]]]),
 8: dict(by=1, op=4, limit=100, gaps=1, unknown=0, absent=1, W=3, F=2, asked=[5, 6], lists=[[1, [5, 6]], [2, None]], data=[[1, [3, 4]], [2, [None, 5]]])}
MAKE = {5: m.works, 6: m.services, 7: m.settlements, 8: m.villages}
def put(l, *at): l = list(l); [l.__setitem__(i, v) for i, v in at]; return l
def at(q, path):
    for p in path[:-1]: q = q[p]
    return q
def changed(k, *faults):
    q = copy.deepcopy(HERE[k])
    for path, v in faults: at(q, path)[path[-1]] = v
    return MAKE[k](**q)
def faults(k):
    """(kind, name, path, value): each argument, size and cell just outside its range, of another reason, and as no number."""
    out = []; F = lambda kind, path, *vs: [out.append((kind, f'{".".join(map(str, path))} is {str(v)[:24]}', path, v)) for v in vs]; q = HERE[k]
    words_ = {5: ['gaps', 'absent'], 6: ['far', 'near'], 7: ['gaps'], 8: ['by', 'gaps', 'unknown', 'absent']}[k]
    for w in words_: F(11, (w,), -1, 2, 'x', None)
    if k == 5:
        for w in ('water', 'limits'): F(11, (w, 0), -1, 'x', q[w][1] + 1); F(11, (w, 1), E9 + 1, 'x', q[w][0] - 1); F(11, (w, 2), -1, 2, 'x')
        F(12, ('villages', 0, 0), 'x' * 1001); F(12, ('villages',), [])
        cells_ = [('villages', i, j) for i in (0, 1) for j in (1, 2)] + [('villages', i, 3, j) for i in (0, 1) for j in (0, 1)]; high = X
    elif k == 6:
        for w in ('le', 'lh'): F(11, (w,), -1, D23 + 1, 'x')
        F(12, ('villages',), []); F(12, ('villages', 0), q['villages'][0][:22], q['villages'][0] + [[1, 0]], []); F(12, ('villages', 1), q['villages'][1][:22]); cells_ = [('villages', i, j) for i in (0, 1) for j in range(23)]; high = D23
    elif k == 7: F(12, ('records', 0, 0), 'x' * 1001); F(12, ('records', 1, 1), 'x' * 1001); cells_ = [('records', i, 2) for i in (0, 1)]; high = 10 ** 7
    else:
        F(11, ('op',), 0, 7, 'x'); F(11, ('limit',), -A14 - 1, A14 + 1, 'x'); F(11, ('W',), 0, 100_001, -1, 'x'); F(12, ('asked',), [5, 5], [6, 5, 6]); F(13, ('asked', 0), 0, -1, E9 + 1, 'x'); F(13, ('lists', 0, 0), 0, -1, 'x'); F(13, ('data', 1, 0), 0, 'x'); F(13, ('lists', 0, 1, 1), 'x')
        F(13, ('data', 0, 1, 0), -1, X + 1, 'x'); F(13, ('data', 1, 1, 1), -1, X + 1, 'x'); return out
    for c in cells_: F(13, c, [-1, 0], [high + 1, 0], [None, 0], [5, 1], [None, 6], [None, -1], ['x', 0], [0, 'x'])
    return out
def refusals():
    g = 'refusals'
    for k in HERE:
        l = faults(k); full = changed(k); ask(g, f'section {k}, no fault', full, m.reply(full)); assert m.reply(full)[0] == 0
        for kind, name, path, v in l: ask(g, f'section {k}, {name}', changed(k, (path, v)), str(kind))
        # Every two faults of different places, and one of the first kind of each path in both orders of the places: the first kind is named.
        for a, b in itertools.combinations(l, 2):
            n = min(len(a[2]), len(b[2]))
            if a[2][:n] == b[2][:n] or a[0] == b[0]: continue
            ask(g, f'section {k}, {a[1]} and {b[1]}', changed(k, (a[2], a[3]), (b[2], b[3])), str(min(a[0], b[0])))
        for j in range(1, 6): ask(g, f'section {k}, {j} words less', full[:-j], text(m.reply(full[:-j]))); assert m.reply(full[:-j]) == [2]; ask(g, f'section {k}, {j} words more', full + [0] * j, '2')
        for s, i in itertools.product(range(4, 10), (299, 317, 319, 320, 322, 324, 326)): (s, i) in ((5, 324), (6, 322), (7, 326), (8, 319)) or ask(g, f'section {k} as {s} {i}', [s, i] + full[2:], '2')
def outer():
    g = 'written refusals'; Z = [(5, 0)] * 23; one = [('low', (1, 0), (1, 0), [(1, 0)])]
    for c in ('M 6', 'M -1', 'M 0', '5 1', '5 5', '5 -1', 'x 0', '5 x', 'M x', '-1 0', '1000001 0'):  # a cell in front, and the last one, that does not hold together or is out of its range
        c = c.replace('M', str(m.M)); far = c.replace('1000001', str(D23 + 1)); many = c.replace('1000001', str(10 ** 7 + 1)); ask(g, f'section 5, the first cell is {c}', f'5 324 1 1 1 2 0 1 2 0 1 1 1 {c} 5 0 5 0 0', '13'); ask(g, f'section 5, the last cell is {c}', f'5 324 1 1 1 2 0 1 2 0 1 1 1 5 0 5 0 {c} 0', '13')
        ask(g, f'section 6, the first cell is {far}', f'6 322 1 1 5 5 1 1 46 {far}' + ' 9 0' * 22, '13'); ask(g, f'section 6, the last cell is {far}', '6 322 1 1 5 5 1 1 46' + ' 9 0' * 22 + f' {far}', '13'); ask(g, f'section 7, the first cell is {many}', f'7 326 1 0 0 0 1 2 0 0 0 0 1 2 {many} 5 0', '13'); ask(g, f'section 7, the last cell is {many}', f'7 326 1 0 0 0 1 2 0 0 0 0 1 2 5 0 {many}', '13')
    for l in (m.works(1, 1, WATER, LIMITS, one), m.services(1, 1, 5, 5, [Z]), m.settlements(1, [('a', None, (1, 0))]), m.villages(0, 1, 5, 1, 1, 1, 1, 1, [1], None, None)): ask(g, f'section {l[0]}, a word behind the tables', l + [0], '2')
    ask(g, '9.7', m.services(1, 1, 5, 5, [Z[:22]]), '12'); ask(g, '9.8', m.services(1, 1, 5, 5, [[(D23 + 1, 0)] + Z[1:]]), '13'); ask(g, '9.9', m.villages(0, 1, 5, 1, 1, 1, 1, 1, [1, 1], None, None), '12'); ask(g, '9.10', m.villages(0, 1, 5, 1, 1, 1, 1, 1, [0], None, None), '13'); ask(g, '9.11', m.settlements(1, [('a', None, (-1, 0))]), '13')
    ask(g, '9.12', m.works(1, 1, (5, 4, 0), LIMITS, [('x' * 1001, (1, 0), (1, 0), [(1, 0)])]), '11'); ask(g, '9.13', m.works(1, 1, WATER, LIMITS, [('x' * 1001, (1, 0), (1, 0), [(1, 0)])]), '12'); ask(g, '1,001 blanks are too long, before cleaning', m.works(1, 1, WATER, LIMITS, [(' ' * 1001, (1, 0), (1, 0), [(1, 0)])]), '12')
    for q in ('5 324 1 1 1 2 0 1 2 0 1 1 1 5 0 5 0 5 0 0', '6 322 1 1 5 5 1 1 46' + ' 9 0' * 23, '7 326 1 0 0 0 1 0 1 0', '8 319 0 1 5 1 1 1 1 1 1 0 0 0'):
        for s, i in itertools.product(range(1, 10), (316, 317, 318, 319, 320, 322, 323, 324, 325, 326)): (s, i) in ((5, 324), (6, 322), (7, 326), (8, 319)) or ask(g, f'section {q[0]} as {s} {i}', f'{s} {i}{q[5:]}', '2')
    ask(g, '24 distances', '6 322 1 1 5 5 1 1 48' + ' 9 0' * 24, '12'); ask(g, '22 distances', '6 322 1 1 5 5 1 1 44' + ' 9 0' * 22, '12')
    for i in (3, 4, 5): ask(g, f'a 1 in place {i} that has no meaning', '7 326 1 ' + ' '.join('1' if j == i else '0' for j in (3, 4, 5)) + ' 1 0 1 0', '2')
    for q in ('', 'M', '5', '5 324', '5 322', '6 324', '7 326', '8 319', '5 x', 'x 324', '5 324 1 1 1 2 0 1 2 0 1', '7 326 1 0 0 0', '7 326 1 0 0 0 1 0', '7 326 1 0 0 1 1 0 1 0', '7 326 1 1 0 0 1 0 1 0', '7 326 1 0 x 0 1 0 1 0', '7 326 1 0 0 0 0 0', '7 326 1 0 0 0 1 0 0', '7 326 1 0 0 0 0 1 0', '7 326 1 0 0 0 1 1 0 0 1 0', '7 326 1 0 0 0 1 -1 1 0',
              '6 322 1 1 5 5', '6 322 1 1 5 5 0', '6 322 1 1 5 5 2 0', '6 322 1 1 5 5 1 1 1 5', '6 322 1 1 5 5 1 1 -1000000000000', '5 324 1 1 1 2 0 1 2 0 -1 1 0', '5 324 1 1 1 2 0 1 2 0 x 1 0', '8 319 0 1 5 1 1 1 1 1 0 0 0', '8 319 0 1 5 1 1 1 1 2 1 0 0 0', '8 319 0 1 5 1 1 1 1 0 1 0 0 0', '8 319 1 1 5 1 1 1 1 -1 1 0 0 0', '8 319 1 1 5 1 1 1 1 x 1 0 0 0', '8 319 0 1 5 1 1 1 1 1 1 0 0 1 1 5 1'): ask(g, f'the line {q[:50]!r}', q, '2')
    for q, w in (('7 326 1 0 0 0 1 0 1 0', '0'), ('5 324 1 1 1 2 0 1 2 0 1 1 0', '12'), ('5 324 1 1 1 2 0 1 2 0 0 1 0', '12'), ('5 324 1 1 1 2 0 1 2 0 0 1 1 5 0 5 0 0', '12'), ('5 324 1 1 1 2 0 1 2 0 1001 1 0', '12'), ('6 322 1 1 5 5 1 0', '12'), ('6 322 1 1 5 5 1 1 0', '12'), ('8 319 1 1 5 1 1 1 1 0 1 0 0 0', '12'), ('8 319 1 1 5 1 1 1 1 1001 1 0 0 0', '12'),
                 ('8 319 0 1 5 1 1 1 1 1 1 0 0 0', '0 -1000000000000 1 0 0 0 1'), ('8 319 2 1 5 1 1 1 1 1001 1 0 0 0', '11'), ('8 319 1 1 5 1 1 1 0 0 1 1 0 0 0', '11'), ('6 322 2 1 5 5 1 0', '11'), ('6 322 1 1 5 5 1 2 0 46 ' + '9 9 ' * 23, '12')): ask(g, f'the line {q[:50]}', q, w)
    for c in (0xD7FF, 0xE000, 0x10FFFF, 0): irrigated(f'the character {c}', [(chr(c), 0, 0, [0])], [(165_000, NO_CLASS, 3, 0, 1)], g=g)
    for c in (0xD800, 0xDFFF, 0x110000, -1, 'x'): ask(g, f'no character {c}', '5 324 1 1 330000 660000 0 100 300 1 1 1 1 0 0 0 0 0 0 1 %s' % c, '2'); ask(g, f'no character {c} in section 7', f'7 326 1 0 0 0 1 1 0 1 {c} 1 1 5 0', '2')
    ask(g, 'a text that is said to be longer', '5 324 1 1 330000 660000 0 100 300 1 1 1 1 0 0 0 0 0 0 5 120', '2'); ask(g, '1,000 works', m.works(1, 1, WATER, LIMITS, [('low', (0, 0), (0, 0), [(1, 0)] * 1000)]), words([0, 500_000, 0, 3, 0, 33, 1, 0, 100, 1000, 0, 1000])); ask(g, '1,001 works', m.works(1, 1, WATER, LIMITS, [('low', (0, 0), (0, 0), [(1, 0)] * 1001)]), '12')
    ask(g, 'an amount of 10^14 + 1', m.villages(0, 1, 5, 1, 1, 1, 1, 1, [1], None, [(1, [A14 + 1])]), '13'); ask(g, 'an amount of -10^14 - 1', m.villages(0, 1, 5, 1, 1, 1, 1, 1, [1], None, [(1, [-A14 - 1])]), '13')
    for v, k in ((A14, 1), (A14 - 1, 0)): pattern(f'an amount of {v}', [1], [(1, [1])], [(1, [v])], [k], (k, 1 - k, 0), 0, [(k, 1, 1)], op=GE, limit=A14, g=g); pattern(f'an amount of {-v}', [1], [(1, [1])], [(1, [-v])], [k], (k, 1 - k, 0), 0, [(k, 1, 1)], op=LE, limit=-A14, g=g)
    pattern('10^6 works', [1], [(1, [1])], [(1, [X, X - 1])], [1], (1, 0, 0), 0, [(1, 1, 1)], op=EQ, limit=2 * X - 1, by=1, F=2, g=g); ask(g, '10^6 + 1 works', m.villages(1, 1, 5, 1, 1, 1, 1, 1, [1], None, [(1, [X + 1])]), '13'); ask(g, 'a data key of a watershed that is not there', m.villages(1, 1, 0, 1, 1, 0, 1, 1, [], None, [(7, [1])]), words([0, None, 2, 0, 0, 0, 1]))
    ask(g, 'a cell with a value and the reason 4', '8 319 1 1 5 1 1 1 1 1 1 0 0 1 1 1 5 4', '13'); ask(g, 'a missing cell with the reason 1', '8 319 1 1 5 1 1 1 1 1 1 0 0 1 1 1 -1000000000000 1', '13'); ask(g, 'a wrong list that plays no part', m.villages(1, 1, 5, 1, 1, 1, 1, 1, [1], [(0, None)], None), '13')

# {1 By chance}
NAMES = [None, None, '', 'na', 'low', 'High', 'medium', 'no-data', 'good', 'a', 'A ', 'b', 'a b', 'a_b', 'n/a', 'ab', '\u00e9', 'z']
def question(r, k):
    few = lambda *l: r.choice(l); bit = lambda: r.randint(0, 1); holes = few(0, 0, .1, .4, .9)
    def cell(high): return (None, few(1, 2, 2, 3, 4, 5)) if r.random() < holes else (r.randint(0, high), 0)
    def pair(h): return sorted((r.randint(0, h), r.randint(0, h))) + [bit()]
    if k == 5: F = few(1, 2, 3, 6); a, b = few(4, 100, X), few(3, 9, X); return m.works(bit(), bit(), pair(a), pair(F * b), [(r.choice(NAMES), cell(a), cell(few(9, X)), [cell(b) for _ in range(F)]) for _ in range(few(1, 2, 4))])
    if k == 6: h = few(3, 9, D23); return m.services(bit(), bit(), r.randint(0, h), r.randint(0, h), [[cell(h) for _ in range(23)] for _ in range(few(1, 2, 3))])
    if k == 7: s = r.sample(NAMES, few(2, 4, 8)); t = r.sample(NAMES, few(1, 2, 3)); h = few(3, 10 ** 7); return m.settlements(bit(), [(r.choice(s), r.choice(t), cell(h)) for _ in range(few(0, 1, 5, 9, 20))])
    by = bit(); W = few(1, 2, 4, 6); F = few(1, 2, 3) if by else 1; n = few(2, 5, 9); h = few(2, 5, X); some = lambda: [r.randint(few(0, 1), n) for _ in range(few(0, 1, 2, 4))]
    lists = [(w, None if r.random() < holes / 3 else some()) for w in range(1, W + 2) if r.random() > .15]; lists += [r.choice(lists) if bit() else (r.randint(1, W), some()) for _ in range(few(0, 0, 1)) if lists]
    keys = range(1, (W if by else n) + 1); amount = lambda: None if r.random() < holes else r.randint(0 if by else -h, h); data = [(x, [amount() for _ in range(F)]) for x in keys if r.random() > .2]; data += [r.choice(data) if bit() else (r.choice(keys), [amount() for _ in range(F)]) for _ in range(few(0, 0, 2)) if data]; r.shuffle(lists); r.shuffle(data)
    return m.villages(by, r.randint(1, 6), r.randint(0 if by else -h, F * h), bit(), bit(), bit(), W, F, r.sample(range(1, n + 2), r.randint(0, n)), None if r.random() < .05 else lists, None if r.random() < .05 else data)
def chance(n, seed):
    r = random.Random(seed)
    for i in range(n):
        l = question(r, 5 + i % 4); ask('by chance', f'number {i}', l, m.reply(l))
        if i % 5 == 0:
            l = list(l); l[r.randrange(len(l))] = r.choice((None, 'x', -1, 0, 1, 2, 7, 10 ** 15, 10 ** 30)); q = text(m.M if v is None else v for v in l); ask('one word changed', f'number {i}', q, m.reply(m.words(q)))

def run(program, lines):
    with tempfile.TemporaryDirectory(prefix='chains-', dir=os.environ.get('TMPDIR')) as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(''.join(l + '\n' for l in lines)); r = subprocess.run([program, i, o], capture_output=True, text=True)
        return o.read_text().split('\n')[:-1] if r.returncode == 0 else [f'the program ended with {r.returncode}']
def large():
    g = 'long questions'; n = 10 ** 6 + 1; M = f'{m.M} 1'
    ask(g, '1,000,001 villages asked for, no layer', '8 319 0 3 0 1 1 0 1 1 1 1000001 ' + ' '.join(map(str, range(1, n + 1))) + ' 0 0', f'0 {M} 0 0 1000001 1' + f' {m.M} 5 0 0' * n); n = 10 ** 5 + 1; ask(g, '100,001 records of one group', f'7 326 0 0 0 0 1 {n}' + ' 0 0' * n + f' 1 {n}' + ' 7 0' * n, f'0 1 {n} {7 * n} 0 {n}')
def written(): rule_5(); rule_6(); rule_7(); rule_8(); more_5(); more_6(); more_7(); more_8(); between(); few_known(); two_rare(); outer()
def every(n=20_000, seed=1): written(); large(); refusals(); chance(n, seed)
if __name__ == '__main__':
    {'written': written, 'large': large}[sys.argv[2]]() if sys.argv[2:] in (['written'], ['large']) else every(*map(int, sys.argv[2:])); got = run(sys.argv[1], [l for _, _, l, _ in asked]); bad = 0; groups = {}
    for (g, name, l, want), v in itertools.zip_longest(asked, got, fillvalue=None) if len(got) == len(asked) else [(a, got[0] if got else '') for a in asked]:
        groups.setdefault(g, [0, 0]); groups[g][0] += 1
        if v != want: bad += 1; groups[g][1] += 1; bad <= 12 and print(f'WRONG {g}, {name}: {l[:150]}\n   {str(v)[:220]}\n   and not {want[:220]}')
    kinds = {k: sum(g == 'by chance' and l[0] == k and want[:1] == '0' for g, _, l, want in asked) for k in '5678'}
    if min(kinds.values()) < 100 and len(sys.argv) < 3: print('a section has fewer than 100 questions by chance with figures'); bad += 1
    print(', '.join(f'{g} {n}' for g, (n, _) in groups.items()) + f'; {len(asked)} questions, {bad} wrong'); sys.exit(bad > 0)
