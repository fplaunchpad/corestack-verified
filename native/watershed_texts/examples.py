#!/usr/bin/env python3
"""examples.py PROGRAM: the worked examples of rule_1.md, each input missing alone, values at and beside every limit, two reasons at once, the first two and the
last two numbers of each range in questions that tell them apart, questions that need 18 digits of pi or of a logarithm, and 60,000 questions made by chance that
model.py answers too. The two bounds of pi in numbers_spec.ml are compared with a pi that model.py works out. Ends with 1 when an answer is another one."""
import pathlib, random, re, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import model as m
PROGRAM = sys.argv[1]; A14 = m.A14
asked = []  # (group, name, line, answer)
def ask(group, name, line, answer): asked.append((group, name, line, str(answer) if isinstance(answer, int) else answer if isinstance(answer, str) else ' '.join(m.words(0, answer))))
def k(*l): return [c if isinstance(c, tuple) else (c, 0) for c in l]
LAYER, LINE, DIFFER, BLANK, NONE = [(None, i) for i in range(1, 6)]
HALF = (1, 2)
def rule():
    g = 'examples of the rule'
    def three(name, members, *a, op=3, limit=5, q=HALF, edge=0, gaps=1):
        ask(g, name, m.line(3, op, limit, *q, edge, gaps, members), a)
    three('3.1', k(4, 5, 6), k(3, 3, 1, 333333, 0)); three('3.1 >=', k(4, 5, 6), k(3, 3, 2, 666667, 1), op=5)
    for h, at, above in ((1, 0, 0), (2, 1, 0), (3, 1, 1)):
        for edge, e in ((0, at), (1, above)): three(f'3.2 {h} {edge}', k(*[6]*h, *[5]*(5-h)), k(5, 5, h, h*200000, e), q=(2, 5), edge=edge)
    three('3.3', k(6, BLANK, 4), k(3, 2, 1, 500000, 1)); three('3.3 strict', k(6, BLANK, 4), k(3, 2, 1, BLANK, BLANK), gaps=0)
    for gaps in (0, 1): three('3.4', k(LINE, BLANK), k(2, 0, 0, LINE, LINE), gaps=gaps)
    three('3.5', [], k(0, 0, 0, NONE, NONE)); three('3.5 absent', None, [LAYER]*5); three('3.6', k(-1, 0, NONE, -1), k(4, 3, 2, 666667, 1), op=1, limit=-1)
    three('3.7', k(0), k(1, 1, 0, 0, 1), q=(0, 1)); three('3.7 above', k(0), k(1, 1, 0, 0, 0), q=(0, 1), edge=1)
    for name, p, a, r in (('4.1', 4000000, 10**10, 113), ('4.2', 6283185, 31415926536, 100), ('4.3', 3988021, 10**10, 112), ('4.3', 3988022, 10**10, 113), ('4.4', 0, 5, 0), ('4.4', 5, 0, NONE), ('4.4', 0, 0, NONE),
                          ('4.4', LINE, BLANK, LINE), ('4.4', BLANK, 0, BLANK), ('4.4', 5, LAYER, LAYER), ('4.5', 10**6, 10**10, 28)): ask(g, name, m.line(4, *k(p, a)), k(r))
    x, y = 78*10**9, 13*10**9
    for name, axis, e, n, r in (('5.1', 0, -1, 1, 8), ('5.1', 1, -1, 1, 8), ('5.1', 1, 1, 1, 2), ('5.1', 0, 1, -1, 4), ('5.1', 0, -1, -1, 6), ('5.2', 1, 1, 0, 3), ('5.2', 1, 0, -1, 5), ('5.2', 1, 0, 0, 0), ('5.2', 0, 1, 0, 0), ('5.2', 0, 0, -1, 0), ('5.2', 0, 0, 0, 0)):
        ask(g, name, m.line(5, axis, *k(x, y, x+e, y+n)), k(r))
    ask(g, '5.3', m.line(5, 0, *k(BLANK, y, LINE, y)), k(BLANK)); ask(g, '5 date line', m.line(5, 1, *k(-179*10**9, y, 179*10**9, y)), k(3))
    l = k(300, 100, 99, 300, BLANK, 300, 500)
    for name, least, top, large, cut, places in (('6.1', 100, 2, 5, 1, [7, 1]), ('6.2', 100, 5, 5, 0, [7, 1, 4, 6, 2]), ('6.3', 101, 9, 4, 0, [7, 1, 4, 6]), ('6.5', 100, 0, 5, 0, [])): ask(g, name, m.line(6, least, top, l), k(7, large, 1, cut)+[places])
    ask(g, '6.4', m.line(6, 1, 1, []), k(0, 0, 0, 0)); ask(g, '6.4 absent', m.line(6, 1, 1, None), [LAYER]*4)
    def share(*l): return k(*[c if isinstance(c, tuple) else c*10000 for c in l], *[0]*(5-len(l)))
    def seven(name, a, b, d, on=0, limit=100, two=None): line = m.line(7, on, limit, share(*a), share(*b)); ask(g, name, line, m.mix(on, limit, share(*a), share(*b))); asked.append((g, name+' begins', line, ('begins', f'0 {d} 0')))
    seven('7.1', (57, 43), (43, 57), 0); seven('7.1', (58, 42), (43, 57), 1); seven('7.1', (60, 40), (40, 60), 1); seven('7.1', (60, 40), (40, 60), 0, 1)
    seven('7.2', (100,), (0, 100), 1, 1, 693); seven('7.2', (100,), (0, 100), 0, 1, 694); seven('7.3', (30, 70), (15, 35), 0, limit=0); seven('7.3', (30, 70), (31, 69), 1, limit=0)
    for a, r in (((40, 40, 20), (1, 2, 2)), ((20, 30, 50), (3, 2, 1)), ((30, 10, 30, 30), (1, 3, 3)), ((0, 100), (2, 1, 1))): ask(g, '7.4', m.line(7, 0, 100, share(*a), share(*a)), k(0, *r, *r))
    ask(g, '7.5', m.line(7, 0, 100, share(50, LINE, BLANK), share()), k(LINE, LINE, LINE, LINE, NONE, NONE, NONE))
    def eight(name, l, whole, *a, op=5, limit=20): ask(g, name, m.line(8, op, limit, *k(whole), k(*l)), k(*a))
    eight('8.1', (10, 20, 5), 60, 35, 1, 25, 0, 166667, 333333, 83333, 583333, 416667); eight('8.2', (10, 15), 20, 25, 1, 0, 1, 500000, 750000, 1250000, 0)
    for s in (19, 20, 21):
        for op in (5, 3): eight('8.3', (s,), 100, s, int(s >= 20 if op == 5 else s > 20), 100-s, 0, s*10000, s*10000, 10**6-s*10000, op=op)
    eight('8.4', (BLANK, 5, LINE), 20, *[BLANK]*4, BLANK, 250000, LINE, BLANK, BLANK); eight('8.5', (10, BLANK), LINE, *[BLANK]*4, LINE, BLANK, BLANK, BLANK)
    eight('8.6', (10, 15), LINE, 25, 1, *[LINE]*6); eight('8.7', (0,), 0, 0, 0, 0, 0, *[NONE]*3); eight('8.7', (3,), 0, 3, 0, 0, 1, *[NONE]*3); eight('8.8', (1, 1), 3, 2, 0, 1, 0, 333333, 333333, 666667, 333333)
    L = [k(3, 2, 1000, 500), k(4, 0, 1200, 900), k(0, 0, 1300, 800)]
    def nine(name, years, picks, weeks=5, edge=0, gaps=0, limit=200, ratio=0, on=0):
        """Some figures by their names: d or o for the group, or none for the last four."""
        at = {'none': 1, 'less': 34, 'strong': 36, 'percent': 38, 'harder': 40}; at |= {f'{g} {n}': b+i for g, b in (('d', 2), ('o', 18)) for n, i in (('years', 0), ('a', 1), ('a used', 3), ('sign', 4), ('b', 7), ('part', 10), ('part used', 12), ('drop', 13))}
        line = m.line(9, weeks, edge, gaps, limit, ratio, on, years); asked.append((g, name, line, ('has', [(at[n], v if isinstance(v, tuple) or n.endswith(('years', 'used')) or n == 'none' else (v, 0)) for n, v in picks.items()])))
    base = {'d years': 1, 'd a': 1000, 'o years': 2, 'o a': 1250, 'less': 250, 'strong': 1, 'percent': 200000}
    nine('9.1', L, base); [nine('9.2', L, {'strong': s}, limit=t) for t, s in ((249, 1), (250, 0), (251, 0))]
    nine('9.3', L, {'d part': 500000, 'o part': 680000}); nine('9.3', L, {'d part': 500000, 'o part': 682692}, ratio=1); nine('9.4', L, {'d drop': 500000, 'o drop': 320000, 'harder': 1})
    nine('9.5', L, {'d years': 0, 'd a': NONE, 'd sign': NONE, 'd b': NONE, 'd part': NONE, 'd drop': NONE, 'less': NONE, 'strong': NONE, 'percent': NONE, 'harder': NONE, 'o years': 3, 'o a': 1167}, edge=1)
    six = [k(8, 0, 100, 50), k(0, 0, 200, 120)]; nine('9.6', six, {'harder': 1}); nine('9.6', six, {'harder': -1}, on=1)
    seven_ = L+[k(1, BLANK, 9, 9)]; nine('9.7', seven_, {n: BLANK for n in ('d a', 'd sign', 'd b', 'd part', 'd drop', 'o a', 'o sign', 'o b', 'o part', 'o drop', 'less', 'strong', 'percent', 'harder')} | {'none': 1}); nine('9.7', seven_, base | {'none': 1}, gaps=1)
    eight_ = [L[0], k(4, 0, LINE, 900), L[2]]; nine('9.8', eight_, {'d a': 1000, 'o a': LINE, 'o b': 850, 'o part used': 1}); nine('9.8', eight_, {'o a': 1300, 'o part used': 1}, gaps=1)
    nine('9.9', [k(0, 0, 0, 10), k(0, 0, 100, 50)], {'o part': 600000}); nine('9.9', [k(0, 0, 0, 10), k(0, 0, 100, 50)], {'o part': 500000, 'o part used': 2}, ratio=1)
    for r in (0, 1): nine('9.10', [k(0, 0, 0, 0)], {'o part': NONE}, ratio=r)
    for a, b, s, mean in ((-3, 2, -1, 0), (-2, 2, 0, 0), (0, 1, 1, 1)): nine('9.11', [k(0, 0, a, 0), k(0, 0, b, 0)], {'o sign': s, 'o a': mean})
    nine('9.12', [k(0, 0, BLANK, 1)], {'d a': NONE, 'd b': NONE, 'o a': BLANK, 'less': NONE, 'strong': NONE, 'percent': NONE, 'harder': NONE})
    nine('9.13', [k(BLANK, 1, 1, 1)], {'none': 1} | {f'{x} {n}': NONE for x in 'do' for n in ('a', 'sign', 'b', 'part', 'drop')} | {n: NONE for n in ('less', 'strong', 'percent', 'harder')}, gaps=1)
    nine('9.14', [k(0, 0, -999999999999, 0), k(0, 0, -1000000000001, 0)], {'o a': -10**12})
    for zero, fl, l in ((1, 1, range(1, 10)), (0, 0, (1, 3, 3, 1, 3, 3, 7, 9, 9))):
        for (b, t), r in zip([(b, t) for b in (1, 0, -1) for t in (1, 0, -1)], l): ask(g, '10.1 and 10.2', m.line(10, zero, fl, *k(b, t, 0, 0)), k(r, 0))
    ask(g, '10.3', m.line(10, 1, 1, *k(5, NONE, 0, 0)), k(NONE, 0))
    for q, s, r in (*((1, i, i+1) for i in range(4)), (1, 4, NONE), (1, BLANK, BLANK), (0, 3, 0), (0, BLANK, 0), (LINE, BLANK, LINE)): ask(g, '10.4', m.line(10, 1, 1, *k(1, 1, q, s)), k(1, r))
    T = [[k(30, 5), k(40, 5), k(50, 5)], [k(30, 0), k(20, 0), k(0, 0)]]
    def eleven(name, table, *a, w=1, filled=0, years=0, sums=((1, 2),)): ask(g, name, m.line(11, w, filled, years, len(table[0][0]), table, list(map(list, sums))), [x for x in a])
    eleven('11.1', T, 3, *k(50), 2, *k(20), *k(70)); eleven('11.2', T, 3, *k(50), 3, *k(0), *k(50), filled=1); eleven('11.3', T, 2, *k(40), 2, *k(20), *k(60), years=1); eleven('11.4', T, 3, *k(5), 2, *k(0), w=2, sums=())
    eleven('11.5', [[k(30, 5), k(40, 5), k(BLANK, BLANK)], [k(30, 3), k(BLANK, 6), k(BLANK, BLANK)]], 2, *k(40), 2, BLANK, BLANK, filled=1, years=1)
    for l, r in (((LAYER, LAYER), LAYER), ((LAYER, BLANK), NONE), ((0, 0), NONE)): eleven('11.6', [[k(c) for c in l]], 0, r, sums=())
    eleven('11.7', [[k(LAYER, BLANK)]], 0, NONE, sums=()); eleven('11.8', [[k(1)], [k(LAYER)]], 0, NONE, 0, LAYER, NONE, filled=1, years=1)
    h = m.HA; q = lambda *l: [((x, 1), 0) if isinstance(x, int) else x if x[0] is None else (x, 0) for x in l]
    one = q(1, -1, 2, 2, (299, 1000), -1, 31*h, 30*h, 51*h, 0)+[q(10, 18), q(34, 5)]+q(99)
    two = q(BLANK, -1, 1, BLANK, (3, 10), NONE, LINE, 31*h, 50*h, 1)+[q(BLANK, 17), q(BLANK, 34)]+q(LAYER)
    three_ = q(4, -1, 2, BLANK, NONE, 0, 31*h, 31*h, BLANK, LAYER)+[[], 1]+q(100)
    def twelve(name, unknown, shed, states, holds, *last):
        a = [x for s, n in zip(k(*states), holds) for x in (*s, n)]+list(last); ask(g, name, m.line(120, unknown, m.KINDS, m.PUBLISHED, [shed]), a); ask(g, name+' with a table of the caller', m.line(12, unknown, m.KINDS, m.PUBLISHED, [shed]), a)
    twelve('12.1', 0, one, (1, 1, 1, 0, 1, 0, 1, 1), (2, 2, 2, 1, 1, 0, 2, 1), 4, 0); twelve('12.2', 0, two, (BLANK, 0, 0, LINE, 0, 1, BLANK, LAYER), (1, 0, 0, 1, 0, 1, 1, 0), 1, 2)
    twelve('12.3', 0, three_, (1, BLANK, 0, 1, BLANK, LAYER, 0, 0), (2, 1, 0, 2, 0, 0, 0, 0), 2, 3); twelve('12.4', 1, two, (0, 0, 0, 0, 0, 1, 0, 0), (1, 0, 0, 1, 0, 1, 1, 0), 1, 0)
    for op, l in enumerate(((0, 1, 0), (1, 0, 1), (0, 0, 1), (1, 0, 0), (0, 1, 1), (1, 1, 0)), 1):
        for v, s in zip((4, 5, 6), l): ask(g, '12.5', m.line(12, 0, [0], [(1, [(1, op, (5, 1))])], [q(v)]), [s, 0, s, s, 0])
    for x, s in ((q(BLANK, 6), (1, 0)), (q(BLANK, 5, LINE), BLANK), ([], (0, 0)), (2, LINE), (q(5), (0, 0))): ask(g, '12.6', m.line(12, 0, [1], [(1, [(1, 3, (5, 1))])], [[x]]), [*s, int(s == (1, 0)), int(s == (1, 0)), int(s[1] > 0)])
    ask(g, '12 equal fractions', m.line(12, 0, [0], [(1, [(1, 1, (2, 4))])], [q((1, 2))]), [1, 0, 1, 1, 0])
    # Section 13.
    over = A14+1
    for name, line, r in (('member', m.line(3, 3, 5, 1, 2, 0, 1, k(over)), 13), ('quorum first', m.line(3, 3, 5, 2, 1, 0, 1, k(over)), 11), ('no part', m.line(8, 5, -1, *k(1), []), 11), ('no part', m.line(8, 5, 20, *k(1), []), 12), ('one landform', m.line(7, 0, 100, k(1), k(*[1]*5)), 12),
                          ('stage 5', m.line(10, 0, 0, *k(1, 1, 0, 5)), 13), ('P -1', m.line(4, *k(-1, 5)), 13), ('latitude', m.line(5, 0, *k(BLANK, 13, 5, 90*10**9+1)), 13), ('w 3', m.line(11, 3, 0, 0, 2, [[k(1, 2)]], []), 11), ('W 0', '11 1 0 0 0 1 1 0', 11),
                          ('F 0 with a condition', '12 0 0 0 1 1 1 1 1 0 1', 11), ('F 0', '12 0 0 0 1 1 0', 12), ('limit of an absent list', m.line(6, -1, 0, None), 11)): ask(g, '13 '+name, line, r)
    ask(g, '13 largest', m.line(4, *k(10**10, A14)), m.circle(*k(10**10, A14)))
def rule_text():
    """The published table as rule_1.md prints it, read from there, gives the same answers as the one in the program."""
    f = pathlib.Path(__file__).resolve().parents[2]/'experiments/coverage/report_texts/rule_1.md'; t = f.read_text(); t = t[t.index('| Pattern | `counted`'):]; rows = []
    for l in t.split('\n')[2:]:
        if not l.startswith('|'): break
        name, counted, figure, condition, _ = [c.strip() for c in l.strip('|').split('|')][:5]; i = len(rows) and sum(len(r[1]) for r in rows)
        sign, limit = condition.split(' ', 1); n = re.match(r'-?\d+(/\d+)?', limit)[0].split('/'); up, down = int(n[0]), int(n[1]) if len(n) > 1 else 1
        if limit.endswith('ha'): up *= m.HA
        if name: rows.append((int(counted), []))
        rows[-1][1].append((i+1, '=≠><≥≤'.index(sign)+1, (up, down)))
        kinds.append(int('`any`' in figure))
    return rows
kinds = []
def chance(n=60000, seed=12):
    r = random.Random(seed)
    def cell(low, high, miss=.12, out=.0): return (None, r.randint(1, 5)) if r.random() < miss else (r.choice([low, high, r.randint(low, high), max(low, min(high, r.randint(-9, 9)))]), 0)
    def cells(n, *a, **b): return [cell(*a, **b) for _ in range(n)]
    small = lambda: (-9, 9) if r.random() < .6 else (-A14, A14)
    up = lambda: (0, 9) if r.random() < .6 else (0, A14)
    def spoil(line):
        """Now and then one word is another one."""
        w = line.split()
        if r.random() < .1: i = r.randrange(1, len(w)); w[i] = r.choice(['M', '-1', '0', '1', '2', '5', '6', '7', str(A14+1), str(-A14-1), 'x', '1000001'])
        if r.random() < .02: w = w[:-1] if r.random() < .5 else w+['0']
        return ' '.join(w)
    for i in range(n):
        kind = r.choice([3, 4, 5, 6, 7, 8, 9, 9, 10, 11, 11, 12, 12, 120]); miss = r.choice([0, 0, .1, .5]); flag = lambda: r.randint(0, 1)
        if kind == 3: d = r.randint(1, 9); a = [r.randint(1, 6), cell(*small(), 0)[0], r.randint(0, d), d, flag(), flag(), None if r.random() < .05 else cells(r.randint(0, 7), *small(), miss=miss)]
        elif kind == 4: s = r.choice([10**3, 10**6, 10**10]); a = [cell(0, s, miss/2), cell(0, min(A14, s*s), miss/2)]
        elif kind == 5: a = [flag(), *[cell(-l*10**9, l*10**9, miss/3) if r.random() < .5 else cell(0, 1, miss/3) for l in (180, 90, 180, 90)]]
        elif kind == 6: a = [r.randint(0, 9), r.randint(0, 9), None if r.random() < .05 else cells(r.randint(0, 9), *r.choice([(0, 9), (0, A14), (3, 5)]), miss=miss)]
        elif kind == 7:
            top = r.choice([3, 100, 10**6]); a = [flag(), r.choice([0, 1, 50, 100, 150, r.randint(0, 1000)]), cells(5, 0, top, miss=miss/6), cells(5, 0, top, miss=miss/6)]
            if r.random() < .3: a[3] = [(None, x[1]) if x[0] is None else (min(10**6, max(0, x[0]+r.randint(-top//20, top//20))), 0) for x in a[2]]
        elif kind == 8: a = [r.randint(1, 6), r.randint(0, 20), cell(*up(), miss/2), cells(r.randint(1, 6), *up(), miss=miss/2)]
        elif kind == 9: b = small(); a = [r.randint(0, 9), flag(), flag(), r.randint(0, 9), flag(), flag(), [cells(2, 0, 9, miss=miss/4)+cells(2, *b, miss=miss/2) for _ in range(r.randint(0, 6))]]
        elif kind == 10: a = [flag(), flag(), cell(*small(), miss), cell(-1, 1, miss), cell(0, 1, miss), cell(0, 4, miss)]
        elif kind == 11:
            W, C, Y = r.randint(1, 3), r.randint(1, 4), r.randint(1, 4); lone = r.choice([None, None, 1, 4]); b = r.choice([(0, 1), (0, 9), (-A14, A14)])
            table = [[[(None, lone) if lone and r.random() < .7 else cell(*b, miss) for _ in range(W)] for _ in range(Y)] for _ in range(C)]
            a = [r.randint(1, W), flag(), flag(), W, table, [r.sample(range(1, C+1), r.randint(1, C)) for _ in range(r.randint(0, 3))]]
        else:
            big = r.random() < .2; f = lambda: (r.randint(-10**300, 10**300), r.randint(1, 10**300)) if big and r.random() < .5 else (r.randint(-6, 6), r.randint(1, 4))
            c = lambda: (None, r.randint(1, 5)) if r.random() < miss else (f(), 0)
            if kind == 120: ks, t = m.KINDS, m.PUBLISHED; at = {i: l for _, cs in t for i, _, l in cs}; c2 = lambda i: (None, r.randint(1, 5)) if r.random() < miss else ((at[i][0]+r.randint(-1, 1), at[i][1]), 0)
            else: C = r.randint(1, 4); ks = [flag() for _ in range(C)]; t = [(flag(), [(r.randint(1, C), r.randint(1, 6), f()) for _ in range(r.randint(1, 3))]) for _ in range(r.randint(0, 4))]; c2 = lambda i: c()
            a = [flag(), ks, t, [[c2(i) if not q else r.randint(1, 5) if r.random() < miss/2 else [c2(i) for _ in range(r.randint(0, 3))] for i, q in enumerate(ks, 1)] for _ in range(r.randint(0, 3))]]
        line = m.line(kind, *a); said = m.answer(kind, *a); ask('by chance', f'{kind} {i}', line, said)
        if (w := spoil(line)) != line: asked.append(('spoiled', f'{kind} {i}', w, ('form', None)))
def alone():
    """For each figure an example with each of its inputs missing alone, for every reason; the answers are those of model.py."""
    def every(kind, a, cells):
        for path in cells:
            for why in range(1, 6):
                b = copy(a); at = b
                for i in path[:-1]: at = at[i]
                at[path[-1]] = (None, why); ask('one input missing', f'{kind} {path} {why}', m.line(kind, *b), m.answer(kind, *b))
    copy = lambda x: [copy(y) for y in x] if isinstance(x, list) else x
    for gaps in (0, 1): every(3, [3, 5, 1, 2, 0, gaps, k(4, 5, 6)], [(6, i) for i in range(3)])
    every(4, k(4000000, 10**10), [(0,), (1,)]); every(5, [1, *k(1, 2, 3, 4)], [(i,) for i in range(1, 5)]); every(6, [100, 2, k(300, 100, 99, 300)], [(2, i) for i in range(4)])
    every(7, [0, 100, k(1, 2, 3, 4, 5), k(5, 4, 3, 2, 1)], [(j, i) for j in (2, 3) for i in range(5)]); every(8, [5, 20, (60, 0), k(10, 20, 5)], [(2,), (3, 0), (3, 1), (3, 2)])
    L = [k(3, 2, 1000, 500), k(4, 0, 1200, 900), k(0, 0, 1300, 800), k(9, 9, 7, 5)]
    for gaps in (0, 1):
        for ratio in (0, 1): every(9, [5, 0, gaps, 200, ratio, ratio, L], [(6, i, j) for i in range(4) for j in range(4)])
    for aq in (0, 1): every(10, [1, 1, *k(5, 1, aq, 2)], [(i,) for i in range(2, 6)])
    T = [[k(30, 5), k(40, 5), k(50, 5)], [k(30, 0), k(20, 0), k(0, 0)]]
    for years in (0, 1):
        for filled in (0, 1): every(11, [1, filled, years, 2, T, [[1, 2], [2]]], [(4, f, y, w) for f in range(2) for y in range(3) for w in range(2)])
    q = lambda *l: [((x, 1), 0) for x in l]; shed = q(1, -1, 2, 2, 0, -1, 31*m.HA, 31*m.HA, 51*m.HA, 1)+[q(18, 3), q(34, 3)]+q(99)
    for unknown in (0, 1): every(120, [unknown, m.KINDS, m.PUBLISHED, [shed]], [(3, 0, i) for i in range(13) if i not in (10, 11)]+[(3, 0, i, j) for i in (10, 11) for j in (0, 1)])
def limits():
    """Each limit with the value at it and the one beyond it, and for neighbours in the order of the refusals two reasons at once."""
    g = 'limits'; top = 10**300
    def pair(kind, make, good, bad_, why):
        for v, r in ((good, None), (bad_, why)): a = make(v); want = m.answer(kind, *a); ask(g, f'{kind} {why} {str(v)[:20]}', m.line(kind, *a), want); assert (want == str(why)) == (r is not None), (kind, why, v, want)
    for good, bad_ in ((1, 0), (6, 7)): pair(3, lambda v: [v, 0, 1, 1, 0, 0, k(1)], good, bad_, 11); pair(8, lambda v: [v, 0, (1, 0), k(1)], good, bad_, 11)
    for s in (1, -1): pair(3, lambda v: [1, v, 1, 1, 0, 0, k(1)], s*A14, s*(A14+1), 11); pair(3, lambda v: [1, 0, 1, 1, 0, 0, k(v)], s*A14, s*(A14+1), 13); pair(10, lambda v: [0, 0, *k(v, 0, 0, 0)], s*A14, s*(A14+1), 13); pair(10, lambda v: [0, 0, *k(0, v, 0, 0)], s, 2*s, 13)
    pair(3, lambda v: [1, 0, 0, v, 0, 0, k(1)], 1, 0, 11); pair(3, lambda v: [1, 0, 0, v, 0, 0, k(1)], 1000, 1001, 11); pair(3, lambda v: [1, 0, v, 5, 0, 0, k(1)], 0, -1, 11); pair(3, lambda v: [1, 0, v, 5, 0, 0, k(1)], 5, 6, 11)
    for i in (4, 5):
        for good, bad_ in ((0, -1), (1, 2)): pair(3, lambda v: [1, 0, 1, 1, *[v if j == i else 0 for j in (4, 5)], k(1)], good, bad_, 11)
    pair(4, lambda v: k(v, 1), 10**10, 10**10+1, 13); pair(4, lambda v: k(v, 1), 0, -1, 13); pair(4, lambda v: k(1, v), A14, A14+1, 13); pair(4, lambda v: k(1, v), 0, -1, 13)
    for good, bad_ in ((0, -1), (1, 2)):
        pair(5, lambda v: [v, *k(0, 0, 0, 0)], good, bad_, 11); pair(7, lambda v: [v, 0, k(*[1]*5), k(*[1]*5)], good, bad_, 11); pair(10, lambda v: [v, 0, *k(0, 0, 0, 0)], good, bad_, 11); pair(10, lambda v: [0, v, *k(0, 0, 0, 0)], good, bad_, 11); pair(10, lambda v: [0, 0, *k(0, 0, v, 0)], good, bad_, 13)
        for i in (1, 2, 4, 5): pair(9, lambda v: [5, *[v if j == i else 0 for j in range(1, 6)], []], good, bad_, 11)
        for i in (0, 1): pair(11, lambda v: [1, *[v if j == i else 0 for j in (0, 1)], 1, [[k(1)]], []], good, bad_, 11)
        pair(12, lambda v: [v, [0], [], []], good, bad_, 11); pair(12, lambda v: [0, [0], [(v, [(1, 1, (0, 1))])], []], good, bad_, 11)
    for i, l in enumerate((180, 90, 180, 90)):
        for s in (1, -1): pair(5, lambda v: [0, *k(*[v if j == i else 0 for j in range(4)])], s*l*10**9, s*(l*10**9+1), 13)
    pair(6, lambda v: [v, 0, []], 0, -1, 11); pair(6, lambda v: [v, 0, []], A14, A14+1, 11); pair(6, lambda v: [0, v, []], 0, -1, 11); pair(6, lambda v: [0, v, []], 10**6, 10**6+1, 11); pair(6, lambda v: [0, 0, k(v)], A14, A14+1, 13); pair(6, lambda v: [0, 0, k(v)], 0, -1, 13)
    pair(7, lambda v: [0, v, k(*[1]*5), k(*[1]*5)], 1000, 1001, 11); pair(7, lambda v: [0, v, k(*[1]*5), k(*[1]*5)], 0, -1, 11)
    for i in range(10):
        for good, bad_ in ((0, -1), (10**6, 10**6+1)): pair(7, lambda v: [0, 5, k(*[v if j == i else 1 for j in range(5)]), k(*[v if j == i else 1 for j in range(5, 10)])], good, bad_, 13)
    for n in (4, 6): ask(g, f'7 lists of {n}', m.line(7, 0, 5, k(*[1]*n), k(*[1]*5)), 12); ask(g, f'7 lists of {n}', m.line(7, 0, 5, k(*[1]*5), k(*[1]*n)), 12)
    pair(8, lambda v: [1, v, (1, 0), k(1)], 10**16, 10**16+1, 11); pair(8, lambda v: [1, v, (1, 0), k(1)], 0, -1, 11); pair(8, lambda v: [1, 0, (1, 0), k(*range(v))], 100, 101, 12); pair(8, lambda v: [1, 0, (1, 0), k(*range(v))], 1, 0, 12)
    for good, bad_ in ((0, -1), (A14, A14+1)): pair(8, lambda v: [1, 0, (v, 0), k(1)], good, bad_, 13); pair(8, lambda v: [1, 0, (1, 0), k(1, v)], good, bad_, 13); pair(9, lambda v: [5, 0, 0, v, 0, 0, []], good, bad_, 11)
    for good, bad_ in ((0, -1), (100, 101)): pair(9, lambda v: [v, 0, 0, 0, 0, 0, []], good, bad_, 11); pair(9, lambda v: [5, 0, 0, 0, 0, 0, [k(1, 1, 1, 1), k(v, 1, 1, 1)]], good, bad_, 13); pair(9, lambda v: [5, 0, 0, 0, 0, 0, [k(1, 1, 1, 1), k(1, v, 1, 1)]], good, bad_, 13)
    for s in (1, -1):
        for i in (2, 3): pair(9, lambda v: [5, 0, 0, 0, 0, 0, [k(1, 1, 1, 1), k(*[v if j == i else 1 for j in range(4)])]], s*A14, s*(A14+1), 13)
        pair(11, lambda v: [1, 0, 0, 1, [[k(1)], [k(v)]], []], s*A14, s*(A14+1), 13); pair(12, lambda v: [0, [0], [], [[((v, 1), 0)]]], s*top, s*(top+1), 13); pair(12, lambda v: [0, [1], [], [[[((0, 1), 0), ((v, 1), 0)]]]], s*top, s*(top+1), 13)
        pair(12, lambda v: [0, [0], [(1, [(1, 1, (0, 1)), (1, 1, (v, 1))])], []], s*top, s*(top+1), 11)
    pair(9, lambda v: [5, 0, 0, 0, 0, 0, [k(i % 9, 1, i, 1) for i in range(v)]], 200, 201, 12); pair(10, lambda v: [0, 0, *k(0, 0, 0, v)], 4, 5, 13); pair(10, lambda v: [0, 0, *k(0, 0, 0, v)], 0, -1, 13)
    pair(11, lambda v: [v, 0, 0, 2, [[k(1, 2)]], []], 2, 3, 11); pair(11, lambda v: [v, 0, 0, 2, [[k(1, 2)]], []], 1, 0, 11); pair(11, lambda v: [1, 0, 0, 1, [[k(1)]]*v, []], 20, 21, 12); pair(11, lambda v: [1, 0, 0, 1, [[k(1)]*v], []], 100, 101, 12)
    pair(11, lambda v: [1, 0, 0, v, [[k(*range(v))]], []], 10**5, 10**5+1, 12); pair(11, lambda v: [1, 0, 0, 1, [[k(1)]], [[1]]*v], 20, 21, 12); pair(11, lambda v: [1, 0, 0, 1, [[k(1)]]*2, [[1], [2, v]]], 1, 3, 11); pair(11, lambda v: [1, 0, 0, 1, [[k(1)]]*2, [[2, v]]], 1, 2, 11); pair(11, lambda v: [1, 0, 0, 1, [[k(1)]]*2, [[2, v]]], 1, 0, 11)
    pair(11, lambda v: [1, 0, 0, 1, [[k(1)]]*2, [[2], [1]*v]], 1, 0, 12); ask(g, '11 no year', '11 1 0 0 1 1 0 0', 12); ask(g, '11 no column', '11 1 0 0 1 0 1 0', 12)
    pair(12, lambda v: [0, [0]*v, [], []], 1000, 1001, 12); pair(12, lambda v: [0, [0], [(0, [(1, 1, (0, 1))])]*v, []], 100, 101, 12); pair(12, lambda v: [0, [0], [(0, [(1, 1, (0, 1))]), (1, [(1, 1, (0, 1))]*v)], []], 20, 21, 12); pair(12, lambda v: [0, [0], [(1, [(1, 1, (0, 1))]*v)], []], 1, 0, 12)
    pair(12, lambda v: [0, [1], [], [[[]], [[((i, 1), 0) for i in range(v)]]]], 10**4, 10**4+1, 12); pair(12, lambda v: [0, [0], [], [[((i, 7), 0)] for i in range(v)]], 10**5, 10**5+1, 12)
    for good, bad_ in ((1, 0), (top, top+1)): pair(12, lambda v: [0, [0], [], [[((1, v), 0)]]], good, bad_, 13); pair(12, lambda v: [0, [0], [(1, [(1, 1, (0, v))])], []], good, bad_, 11)
    for good, bad_ in ((1, 0), (5, 6)): pair(12, lambda v: [0, [1], [], [[v]]], good, bad_, 13)
    for good, bad_ in ((1, 0), (6, 7)): pair(12, lambda v: [0, [0], [(1, [(1, v, (0, 1))])], []], good, bad_, 11)
    for good, bad_ in ((1, 0), (2, 3)): pair(12, lambda v: [0, [0, 0], [(1, [(v, 1, (0, 1))])], []], good, bad_, 11)
    # A cell that is none, in each place where a cell can be: a reason of 6 or -1, M with 0, and a value with a reason.
    for c in ((None, 6), (None, -1), (None, 0), (0, 1), (0, 6)):
        for kind, a in ((3, [1, 0, 1, 1, 0, 0, k(1, c)]), (4, k(1, c)), (4, k(c, 1)), (5, [0, *k(c, 0, 0, 0)]), (5, [0, *k(0, c, 0, 0)]), (5, [0, *k(0, 0, c, 0)]), (5, [0, *k(0, 0, 0, c)]), (6, [0, 0, k(1, c)]), (7, [0, 5, k(1, 1, 1, 1, c), k(*[1]*5)]), (7, [0, 5, k(*[1]*5), k(c, 1, 1, 1, 1)]),
                        (8, [1, 0, c, k(1)]), (8, [1, 0, (1, 0), k(1, c)]), *((9, [5, 0, 0, 0, 0, 0, [k(*[c if i == j else 1 for i in range(4)])]]) for j in range(4)), *((10, [0, 0, *k(*[c if i == j else 0 for i in range(4)])]) for j in range(4)), (11, [1, 0, 0, 2, [[k(1, c)]], []])): ask(g, f'{kind} no cell {c}', m.line(kind, *a), 13)
        d = (c[0] and (0, 1), c[1]) if c[0] is None else ((0, 1), c[1]); ask(g, f'12 no cell {c}', m.line(12, 0, [0, 1], [], [[d, []]]), 13); ask(g, f'12 no cell {c}', m.line(12, 0, [0, 1], [], [[((1, 1), 0), [d]]]), 13)
    for w in ('M 1 0', '1 M 0', 'M 1 4', '1 M 4'): ask(g, f'12 half a mark {w}', f'12 0 1 1 0 0 {w}', 13)
    # No number in place of an argument, and in place of a number that says how the line goes on.
    for l, arguments, counts in (('3 1 0 1 1 0 0 1 1 5 0', (1, 2, 3, 4, 5, 6), (0, 7, 8)), ('5 0 1 0 1 0 1 0 1 0', (1,), (0,)), ('6 0 1 1 1 5 0', (1, 2), (0, 3, 4)), ('7 0 0 5 5'+' 1 0'*10, (1, 2), (0, 3, 4)), ('8 1 0 1 1 0 1 0', (1, 2), (0, 3)), ('9 5 0 0 0 0 0 1 1 0 1 0 1 0 1 0', (1, 2, 3, 4, 5, 6), (0, 7)),
                                 ('10 0 0 1 0 1 0 1 0 1 0', (1, 2), (0,)), ('11 1 0 0 1 1 1 1 5 0 1 1', (1, 2, 3, 10+1), (0, 4, 5, 6, 7, 10)), ('12 0 1 1 1 0 1 1 1 1 0 1 1 1 0', (1, 6, 8, 9, 10, 11), (0, 2, 3, 4, 5, 7)), ('120 0 0', (1,), (0, 2))):
        for i in (*arguments, *counts):
            for w in ('M', '0.0', 'm'): c = l.split(); c[i] = w; ask(g, f'{c[0]}: {w} at place {i}', ' '.join(c), 11 if i in arguments else 2)
    # The two reasons of each pair of neighbours in one question.
    wide = A14+1
    for name, line, r in (('3 form and argument', '3 0 5 1 2 0 0 1 2 1 0', 2), ('3 argument and range', m.line(3, 0, 5, 1, 2, 0, 0, k(wide)), 11), ('6 argument and range', m.line(6, -1, 5, k(wide)), 11), ('7 argument and size', m.line(7, 2, 5, k(1), k(1)), 11), ('7 size and range', m.line(7, 0, 5, k(-1), k(1)), 12),
                          ('8 argument and size', m.line(8, 0, 5, (1, 0), []), 11), ('8 size and range', m.line(8, 1, 5, (-1, 0), []), 12), ('8 size and range in a part', m.line(8, 1, 5, (1, 0), k(-1, *[1]*100)), 12), ('9 argument and size', m.line(9, 101, 0, 0, 0, 0, 0, [k(1, 1, 1, 1)]*201), 11), ('9 size and range', m.line(9, 100, 0, 0, 0, 0, 0, [k(101, 1, 1, 1)]*201), 12),
                          ('10 argument and range', m.line(10, 2, 0, *k(wide, 0, 0, 0)), 11), ('5 argument and range', m.line(5, 2, *k(0, 0, 0, 91*10**9)), 11), ('11 argument and size', m.line(11, 2, 0, 0, 1, [[k(1)]], [[1]]*21), 11), ('11 size and range', m.line(11, 1, 0, 0, 1, [[k(wide)]], [[1]]*21), 12),
                          ('11 argument in the sum behind an empty one', m.line(11, 1, 0, 0, 1, [[k(1)]], [[], [2]]), 11), ('12 argument and size', m.line(12, 2, [0]*1001, [], []), 11), ('12 size and range', m.line(12, 0, [0], [(1, [])], [[((1, 0), 0)]]), 12), ('12 form and argument', '12 2 1 1 0 0 1 1', 2)): ask(g, name, line, r)
    for l in ('', 'M', 'x', '13', '0', '-3', '3', '4 1 0 1', '4 1 0 1 0 0', '6 1 1 1 1 1', '6 1 1 0 1 1 0', '6 1 1 2 0', '3 1 0 1 1 0 0 0 1 1 0', '7 0 5 5 5 1 0', '8 1 1 M 1 0', '8 1 1 -1 1 0', '9 5 0 0 0 0 0 1 1 0 1 0 1 0', '9 5 0 0 0 0 0 M', '10 0 0 1 0 1 0 1 0 1', '11 1 0 0 1 1 1 1 5 0', '11 1 0 0 1 1 1 1 5 0 2 1',
              '11 1 0 0 1 1 1 0 5 0 1', '12 0 0 1 0 2', '12 0 1 1 0 1 2 1', '12 0 -1 1 0 0', '120', '120 0', '120 0 1 1 0', '12 0 1 1 0 1 1 1 1 1', '3.0', '+3'): ask(g, f'no question: {l}', l, 2)
def ends():
    """The first two and the last two values of each range of the rule, in questions whose answers have to be different for the two."""
    g = 'ends of ranges'; T = A14; top = 10**300; one = lambda v, d=1: ((v, d), 0)
    def two(kind, make, v, w, alike=False):
        a, b = m.answer(kind, *make(v)), m.answer(kind, *make(w)); assert (a == b) == alike and a.split()[0] == b.split()[0] == '0', (kind, v, w, a[:99], b[:99])
        for x, said in ((v, a), (w, b)): ask(g, f'{kind}: {str(x)[:20]} of {str(v)[:20]} and {str(w)[:20]}', m.line(kind, *make(x)), said)
    def range_(kind, low, high, make): two(kind, make, low, low+1); two(kind, make, high-1, high)
    # 3. A limit between members, a member beside the limit, a quorum that is just met.
    range_(3, -T, T, lambda v: [3, v, 1, 2, 0, 0, k(-T, -T+1, T-1, T)])
    for op, v, w in ((3, -T, -T+1), (5, T-1, T)): two(3, lambda x: [op, v if op == 3 else w, 1, 2, 0, 0, k(x, 0)], v, w)
    said = {m.answer(3, op, 0, 1, 2, 0, 0, k(-1, 0, 0, 1, 1, 1, 1)) for op in range(1, 7)}; assert len(said) == 6
    for op in range(1, 7): ask(g, f'3: sign {op}', m.line(3, op, 0, 1, 2, 0, 0, k(-1, 0, 0, 1, 1, 1, 1)), m.answer(3, op, 0, 1, 2, 0, 0, k(-1, 0, 0, 1, 1, 1, 1)))
    two(3, lambda c: [1, 1, c, 1000, 0, 0, k(0)], 0, 1); two(3, lambda c: [1, 1, c, 1000, 0, 0, k(*[1]*999, 0)], 999, 1000); two(3, lambda d: [1, 1, 1, d, 0, 0, k(0, 1)], 1, 2); two(3, lambda d: [1, 1, 1, d, 0, 0, k(1, *[0]*999)], 999, 1000)
    for n in range(4): two(3, lambda x: [5, 1, 1, 2, 0, 0, k(*[1]*x)], n, n+1)
    # 4. No perimeter tells the two largest areas apart: a step of 1 changes the bound of P by less than there is between two whole numbers.
    two(4, lambda v: k(v, 1), 0, 1); two(4, lambda v: k(v, 1), 10**10-1, 10**10); two(4, lambda v: k(1000, v), 0, 1); two(4, lambda v: k(1000, v), 1, 2); two(4, lambda v: k(10**10, v), T-1, T, True)
    # 5. Each of the four against another place at the same end.
    for i, l in enumerate((180, 90, 180, 90)):
        for axis in (0, 1):
            for end, next_ in ((-l*10**9, -l*10**9+1), (l*10**9, l*10**9-1)):
                rest = [1, 2, 3, 4]; rest[(i+2) % 4] = end
                if axis or i % 2 == 0: two(5, lambda v: [axis, *k(*[v if j == i else x for j, x in enumerate(rest)])], end, next_)
    # 6. The two largest values of top need a million features, so they are in runner_test.py.
    range_(6, 0, T, lambda v: [v, 5, k(0, 1, T-1, T)]); two(6, lambda v: [0, v, k(5, 7, 6)], 0, 1); two(6, lambda v: [0, v, k(5, 7, 6)], 1, 2); two(6, lambda v: [1, 5, k(v, 3)], 0, 1); two(6, lambda v: [T, 5, k(v, 3)], T-1, T); two(6, lambda v: [0, 1, k(T-1, v)], T-1, T)
    for n in range(4): two(6, lambda x: [0, 2, k(*[4]*x)], n, n+1)
    # 7. D is at most ln 2, so no limit above 832 for the distance and 693 for the divergence is reached.
    apart = k(1, 0, 0, 0, 0), k(0, 1, 0, 0, 0)
    for on, last in ((0, 832), (1, 693)): two(7, lambda v: [on, v, k(10**6, 1, 0, 0, 0), k(10**6, 2, 0, 0, 0)], 0, 1); two(7, lambda v: [on, v, *apart], last, last+1); two(7, lambda v: [on, v, *apart], 999, 1000, True)
    for i in range(5):
        for j in (0, 1):
            both = lambda v, o: [0, 0, *[[(v if x == i else o if x == (i+1) % 5 else 0, 0) for x in range(5)] if y == j else k(1, 1, 1, 1, 1) for y in (0, 1)]]
            two(7, lambda v: both(v, 0), 0, 1); two(7, lambda v: both(v, 1), 0, 1); two(7, lambda v: both(v, 10**6-1), 10**6-1, 10**6)
    # 8. A limit of 10^16 is reached by a hundred parts of 10^14.
    two(8, lambda v: [3, v, (1, 0), k(1)], 0, 1); two(8, lambda v: [3, v, (T, 0), k(*[T]*100)], 10**16-1, 10**16); two(8, lambda v: [3, 0, (v, 0), k(0)], 0, 1); two(8, lambda v: [3, 0, (v, 0), k(0)], T-1, T); two(8, lambda v: [3, 0, (T, 0), k(v)], 0, 1); two(8, lambda v: [3, 0, (T, 0), k(v)], T-1, T)
    for op in range(1, 7): two(8, lambda v: [op, 5, (9, 0), k(v)], *((5, 6) if op in (1, 2, 3, 6) else (4, 5)))
    for v, w in ((1, 2), (99, 100)): two(8, lambda n: [3, 0, (9999, 0), k(*range(1, n+1))], v, w)
    # 9. Weeks of 0 and 100 on both sides, and each year by its number.
    a = lambda weeks, edge, *y: [weeks, edge, 0, 0, 0, 0, [k(*x) for x in y]]
    for edge in (0, 1): two(9, lambda v: a(v, edge, (edge, 0, 1, 1)), 0, 1); two(9, lambda v: a(v, edge, (99, edge, 1, 1)), 99, 100); two(9, lambda v: a(v, edge, (0, 99+edge, 1, 1)), 99, 100)
    two(9, lambda v: a(1, 0, (v, 0, 1, 1)), 0, 1); two(9, lambda v: a(1, 0, (0, v, 1, 1)), 0, 1); two(9, lambda v: a(100, 0, (v, 0, 1, 1)), 99, 100); two(9, lambda v: a(100, 0, (0, v, 1, 1)), 99, 100); two(9, lambda v: a(100, 1, (100, v, 1, 1)), 0, 1)
    for weeks in (0, 9):
        range_(9, -T, T, lambda v: a(5, 0, (weeks, 0, v, 1))); range_(9, -T, T, lambda v: a(5, 0, (weeks, 0, T, v)))
    two(9, lambda v: [5, 0, 0, v, 0, 0, [k(9, 0, 0, 0), k(0, 0, 1, 0)]], 0, 1); two(9, lambda v: [5, 0, 0, v, 0, 0, [k(9, 0, 0, 0), k(0, 0, T, 0)]], T-1, T)
    for ratio in (0, 1):
        for on in (0, 1):
            for v, w in ((0, 1), (1, 2), (2, 3), (198, 199), (199, 200)): two(9, lambda n: [5, 0, 1, 7, ratio, on, [k(3*(i % 4), 1, 10*i+7, i*i % 17) for i in range(n)]], v, w)
    # 10. Only the sign of the balance counts, so the ends are like their neighbours.
    for zero in (0, 1):
        for flat_ in (0, 1):
            for trend in (-1, 0, 1): two(10, lambda v: [zero, flat_, *k(v, trend, 1, 0)], -1, 0, False); two(10, lambda v: [zero, flat_, *k(v, trend, 1, 0)], 0, 1, not zero); two(10, lambda v: [zero, flat_, *k(v, trend, 1, 0)], -T, -T+1, True); two(10, lambda v: [zero, flat_, *k(v, trend, 1, 0)], T-1, T, True)
            two(10, lambda v: [zero, flat_, *k(5, v, 1, 0)], -1, 0, not flat_); two(10, lambda v: [zero, flat_, *k(5, v, 1, 0)], 0, 1)
    two(10, lambda v: [0, 0, *k(5, 0, v, 0)], 0, 1)
    for v in range(4): two(10, lambda v: [0, 0, *k(5, 0, 1, v)], v, v+1); two(10, lambda v: [0, 0, *k(5, 0, 0, v)], v, v+1, True)
    # 11. Each cell is its own number, so another place is another answer.
    grid = lambda W, F, Y: [[k(*[1+w+W*(y+Y*f) for w in range(W)]) for y in range(Y)] for f in range(F)]
    for W in (2, 3, 99_999, 10**5):
        if W < 4: two(11, lambda w: [w, 0, 0, W, grid(W, 2, 2), []], W-1, W)
        else: ask(g, f'11: the last of {W}', m.line(11, W, 0, 0, W, grid(W, 1, 1), []), [1, W, 0]); ask(g, f'11: the one before of {W}', m.line(11, W-1, 0, 0, W, grid(W, 1, 1), []), [1, W-1, 0])
    for years in (0, 1):
        for v, w in ((1, 2), (2, 3), (18, 19), (19, 20)): two(11, lambda F: [2, 0, years, 2, grid(2, F, 2), [[F], list(range(1, F+1))]], v, w)
        for v, w in ((1, 2), (2, 3), (98, 99), (99, 100)): two(11, lambda Y: [2, 0, years, 2, grid(2, 2, Y), [[1, 2]]], v, w); two(11, lambda y: [1, 0, years, 1, [[k(int(j == y)) for j in range(1, 101)]], [[1]]], v, w)
        for v, w in ((0, 1), (1, 2), (18, 19), (19, 20)): two(11, lambda S: [1, 0, years, 1, grid(1, 20, 1), [[s+1] for s in range(S)]], v, w)
        for v, w in ((1, 2), (2, 3), (18, 19), (19, 20)): two(11, lambda c: [1, 0, years, 1, grid(1, 20, 1), [[c]]], v, w); two(11, lambda n: [1, 0, years, 1, grid(1, 20, 1), [list(range(20, 20-n, -1))]], v, w)
        for v, w in ((-T, -T+1), (-1, 0), (0, 1), (T-1, T)): two(11, lambda x: [1, 0, years, 1, [[k(x)], [k(3)]], [[1, 2]]], v, w)
    # 12. A cell beside the limit, and a limit beside the cell, with the largest numbers above and below the line.
    for v, w in ((-top, -top+1), (-1, 0), (0, 1), (top-1, top)):
        for d in (1, top-1, top):
            for x in (v, w):
                two(12, lambda y: [0, [0], [(1, [(1, 1, (x, d))])], [[one(y, d)]]], v, w); two(12, lambda y: [0, [1], [(1, [(1, 1, (y, d))])], [[[one(7, 5), one(x, d)]]]], v, w)
    for v, w in ((1, 2), (top-1, top)): two(12, lambda y: [0, [0], [(1, [(1, 1, (1, v))])], [[one(1, y)]]], v, w); two(12, lambda y: [0, [0], [(1, [(1, 1, (1, y))])], [[one(1, w)]]], v, w)
    for op in range(1, 7): two(12, lambda x: [0, [0], [(1, [(1, op, (5, 7))])], [[one(x, 7)]]], *((5, 6) if op in (1, 2, 3, 6) else (4, 5)))
    two(12, lambda c: [0, [0], [(c, [(1, 1, (0, 1))])], [[one(0)]]], 0, 1); two(12, lambda u: [u, [0], [(1, [(1, 1, (0, 1))])], [[(None, 3)]]], 0, 1)
    for v, w in ((1, 2), (2, 3), (998, 999), (999, 1000)):
        two(12, lambda f: [0, [0]*1000, [(1, [(f, 1, (v, 1))])], [[one(i) for i in range(1, 1001)]]], v, w); two(12, lambda f: [0, [1]*1000, [(1, [(f, 1, (v, 1))])], [[[one(i)] for i in range(1, 1001)]]], v, w)
        for F in (v, w): ask(g, f'12: {F} figures', m.line(12, 0, [0]*F, [(1, [(F, 1, (F, 1))])], [[one(i) for i in range(1, F+1)]]), [1, 0, 1, 1, 0])
    for v, w in ((0, 1), (1, 2), (98, 99), (99, 100)): two(12, lambda P: [0, [0], [(1, [(1, 1, (i, 1))]) for i in range(P)], [[one(v)]]], v, w)
    for v, w in ((1, 2), (2, 3), (18, 19), (19, 20)): two(12, lambda n: [0, [0], [(1, [(1, 6, (i, 1)) for i in range(n)])], [[one(v)]]], v, w)
    for v, w in ((0, 1), (1, 2), (2, 3), (9_998, 9_999), (9_999, 10**4)): two(12, lambda n: [0, [1], [(1, [(1, 1, (v, 1))])], [[[one(i) for i in range(n)]]]], v, w)
    for v, w in ((0, 1), (1, 2), (2, 3), (99_998, 99_999), (99_999, 10**5)): two(12, lambda n: [0, [0], [(1, [(1, 1, (n-1, 1))])], [[one(i)] for i in range(n)]], v, w)
def digits():
    """Questions that lie so near to a limit that 18 digits do not decide them. They were looked for; the answers are those of model.py, on both sides of the limit."""
    g = 'many digits'; seen = set()
    for p, a in ((603189248, 72746402129304), (7592113, 73389756293077), (1567459245, 78050284015487), (923333050, 27083122524923), (257020048, 53097977019420), (11577248, 87069233329821), (1321870, 55619569103059)):
        b = m.F(100*p*p)/(m.PI*a); r = m.isqrt(int(b)+1); r += r % 2-1; assert abs(b/r**2-1) < m.F(1, 10**19), (p, a); seen.add(b > r*r); ask(g, f'pi {p} {a}', m.line(4, *k(p, a)), m.answer(4, *k(p, a)))
    assert seen == {True, False}
    for on, limit, x, y in ((0, 100, (14922, 485078, 175806, 324194, 0), (48653, 451347, 245394, 254606, 0)), (0, 100, (98070, 401930, 155716, 344284, 0), (159653, 340347, 224261, 275739, 0)), (1, 100, (88845, 411155, 92740, 407260, 0), (302348, 197652, 307626, 192374, 0)),
                            (1, 100, (71584, 428416, 221726, 278274, 0), (280086, 219914, 429397, 70603, 0)), (0, 1, (129558, 370442, 93601, 406399, 0), (130435, 369565, 93620, 406380, 0)), (0, 1, (20293, 479707, 101760, 398240, 0), (20621, 479379, 102212, 397788, 0)),
                            (1, 1, (33987, 466013, 52970, 447030, 0), (46125, 453875, 67488, 432512, 0)), (1, 1, (84253, 415747, 214592, 285408, 0), (101607, 398393, 236884, 263116, 0))):
        t = m.Dec(limit)/1000; assert abs(m.divergence(x, y)-(t if on else t*t)) < m.Dec(10)**-16
        for turn in range(5):
            u, v = x[turn:]+x[:turn], y[turn:]+y[:turn]
            for u, v in ((u, v), (v, u)): ask(g, f'logarithm {on} {limit} {u}', m.line(7, on, limit, k(*u), k(*v)), m.answer(7, on, limit, k(*u), k(*v)))
def bounds_of_pi():
    """The two bounds in numbers_spec.ml, which stand in the laws too, hold the pi of model.py between them."""
    t = (pathlib.Path(__file__).resolve().parent/'numbers_spec.ml').read_text(); n = {name: int(v.replace('_', '')) for name, v in re.findall(r'^let\[@def\] (pi_\w+) \(u : unit\) = ([\d_]+)Z$', t, re.M)}
    return n.get('pi_unit') == 10**50 and n.get('pi_high', 0)-n.get('pi_low', 0) == 1 and n['pi_low'] < m.PI*10**50 < n['pi_high']
def main():
    if not bounds_of_pi(): sys.exit('the bounds of pi in numbers_spec.ml do not hold pi')
    rule(); table = rule_text(); alone(); limits(); ends(); digits(); chance(); alike = table == m.PUBLISHED and kinds == m.KINDS
    if not alike: print('the published table of rule_1.md is another one:', table, kinds)
    with tempfile.TemporaryDirectory() as d:
        i, o = f'{d}/in', f'{d}/out'; open(i, 'w').write(''.join(l+'\n' for _, _, l, _ in asked)); r = subprocess.run([PROGRAM, i, o]); out = open(o).read().split('\n')
    wrong = 0 if alike else 1; seen = {}; accepted = 0
    if r.returncode or len(out) != len(asked)+1: sys.exit(f'the program ended with {r.returncode} and {len(out)-1} lines for {len(asked)}')
    for (g, name, line, want), got in zip(asked, out):
        seen[g] = seen.get(g, 0)+1; w = got.split(' '); accepted += w[0] == '0'
        if isinstance(want, str): ok = got == want
        elif want[0] == 'begins': ok = got.startswith(want[1]+' ')
        elif want[0] == 'form': ok = re.fullmatch(r'2|1[123]|0( (M|0|-?[1-9]\d*))*', got) is not None
        else: ok = w[0] == '0' and all(w[p] == str(v) if isinstance(v, int) else w[p:p+2] == m.words(v) for p, v in want[1])
        if not ok:
            wrong += 1
            if wrong < 12: print(f'{g}, {name}: {line[:200]}\n  is      {got[:300]}\n  must be {str(want)[:300]}')
    print('examples:', ', '.join(f'{n} {g}' for g, n in seen.items()), f'; {accepted} accepted, {wrong} wrong'); sys.exit(wrong > 0)
if __name__ == '__main__': main()
