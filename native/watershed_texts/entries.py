#!/usr/bin/env python3
"""entries.py PROGRAM: sections 15 to 17, as examples.py does the others. The worked examples of rule_1.md with the answers that stand there, sentences of the
rule that are easy to misread, each cell missing alone, each two of them missing with two reasons, every refusal beside each choice of the other arguments and two refusals at once, both ends
of each range, the first two and the last two values of each range in questions that tell them apart, and 30,000 questions made by chance that model.py answers too.
Which cells a figure names, in which order, and the ranges stand in this file a second time, so that these questions do not rest on model.py. Ends with 1 when an answer is another one."""
import itertools, pathlib, random, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import model as m
import examples as e
from examples import ask, asked, beside, k, no_cells, A14, BLANK, LINE, LAYER, NONE, FLAG, QUORUM
C5 = 384145882; ASSESSED = 'Not assessed'
def ones(*l): return [[c, (1, 0)] for c in k(*l)]
def pairs(*l): return [k(*x) for x in l]
def shed(once, *years): return k(*once), [k(*y) for y in years]
def yearly(*l): return [[x] for x in l]
def rule():
    g = 'examples of the rule'; K, U = 1, 2; skip = 1
    def fifteen(name, how, row, *a, c=1, gaps=1, scale=1, crit=C5): ask(g, name, m.line(15, c, how, gaps, scale, crit, len(row), [row]), a)
    fifteen('15.1', 2, ones(1, 2), 2, 0, 3, 2, 0, 2); fifteen('15.1 total', 1, ones(1, 2), 3, 0, 3, 1, 0, 2)
    fifteen('15.2', 2, pairs((60, 1), (20, 3)), 30, 0, 120, 4, 0, 2, c=2); fifteen('15.2 total', 1, pairs((60, 1), (20, 3)), 120, 0, 120, 1, 0, 2, c=2)
    three = pairs((30, 100), (20, 0), (10, 20)); fifteen('15.3', 3, three, 50, 0, 60, 120, 0, 3, c=2, scale=100); fifteen('15.3 ratios', 4, three, 40, 0, 1600, 4000, 0, 3, c=2, scale=100)
    fifteen('15.4', 5, ones(3, 1, 3, 1, 2), 1, 0, 1, 1, 0, 5)
    fifteen('15.5', 6, ones(1, 2, 3, 4, 5), 1, 0, 1, 1, 0, 5); fifteen('15.5', 6, ones(1, 2, 3, 5, 4), 0, 0, 0, 1, 0, 5); fifteen('15.5', 6, ones(1, 2, 3, 4), None, 5, None, None, 5, 4)
    fifteen('15.6', 6, ones(1, 1, 2, 3, 4), 1, 0, 1, 1, 0, 5); fifteen('15.7', 6, ones(5, -1, -1, -1, -1), 0, 0, 0, 1, 0, 5); fifteen('15.7 level', 7, ones(5, -1, -1, -1, -1), -1, 0, -1, 1, 0, 5)
    fifteen('15.8', 2, ones(1, BLANK, 3), 2, 0, 4, 2, 0, 2); fifteen('15.8 strict', 2, ones(1, BLANK, 3), None, 4, None, None, 4, 2, gaps=0)
    fifteen('15.9', 1, [], None, 5, None, None, 5, 0); fifteen('15.9', 1, ones(BLANK, LINE), None, 4, None, None, 4, 0); fifteen('15.10', 2, pairs((5, 0)), None, 5, None, None, 5, 1, c=2)
    ask(g, '15.10', m.line(15, 2, 2, 1, 1, C5, 2, [pairs((10, 3), (0, -1))]), 11)
    fifteen('15: level is strict also with skip', 7, ones(1, 2, 3, BLANK, 4, 5, 6), None, 4, None, None, 4, 6); fifteen('15: trend with skip', 6, ones(1, 2, 3, BLANK, 4, 5, 6), 1, 0, 1, 1, 0, 6)
    # A y below 0 is an argument that is refused, whatever its reason. An x below 0 is not, and a y of 0 is not.
    for why in (0, 1, 4, 6, -1): ask(g, f'15: y of -1 with the reason {why}', f'15 2 2 1 1 {C5} 1 1 5 0 -1 {why}', 11); ask(g, f'15: y of 0 with the reason {why}', f'15 2 2 1 1 {C5} 1 1 5 0 0 {why}', 13 if why else [None, 5, None, None, 5, 1])
    for how in (5, 6, 7): ask(g, f'15: two cells and how = {how}', m.line(15, 2, how, 1, 1, C5, 1, [pairs((1, 1))]), 11)
    for c in (0, 3, -1): ask(g, f'15: c = {c}', f'15 {c} 1 1 1 {C5} 1 0', 2)
    def five(*l): return [x for v in l for x in ((v, 0, v, 1, 0) if isinstance(v, int) else (None, v[1], None, None, v[1]))]
    ask(g, '16.1', m.line(16, 1, ['Semi-Critical', ' OVER_exploited ', 'No Data', 'Semi', '', 2]), five(1, 3, BLANK, NONE, BLANK, LINE)); ask(g, '16.2', m.line(16, 0, ['Hard-Rock', 'Safe']), five(0, NONE))
    for table, l in enumerate(({'hard rock': 0, 'alluvium': 1, 'alluvial': 1}, {'safe': 0, 'semi critical': 1, 'critical': 2, 'over exploited': 3, 'not assessed': 4, 'not accessed': 4})):
        for name, code in l.items():
            asked_ = [name, name.upper(), f'\t{name}\r\n', name.replace(' ', '-_ \n'), name[:-1], name+'s', name.replace(' ', ''), name.replace(' ', '\xa0'), name[1:], 'x '+name]; ask(g, f'16: {name}', m.line(16, table, asked_), five(*[code]*4, NONE, NONE, code if ' ' not in name else NONE, code if ' ' not in name else NONE, NONE, NONE)); ask(g, f'16: {name} in the other table', m.line(16, 1-table, [name]), five(NONE))
    ask(g, '16: letters and signs that are beside others', m.line(16, 1, ['S\x41FE', '[afe', '@afe', 'saf`', 'NO_DATA', '\u017fafe', '---', 'no', 'data no']), five(0, NONE, NONE, NONE, BLANK, NONE, BLANK, NONE, NONE))
    def one(name, entry, Y, arguments, sheds, *a, labels=None): ask(g, name, m.line(17, entry, Y, arguments, sheds, *([labels] if labels else [])), a)
    c1 = [100, -5, BLANK, -5, -5, -5, -5]; c2 = [100, -5, -5, -5, -5, -5]
    one('17.1', 307, 7, (K, skip, C5, 1, 1), [shed((), *yearly(*c1))], 2, 0, 75, 0, 13, 0, 0, 0, 6); one('17.1 falling', 307, 7, (K, skip, C5, 1, 0), [shed((), *yearly(*c1))], 3, 0, 75, 0, 13, 0, 0, 0, 6)
    one('17.1 level', 307, 7, (U, skip, C5, 1, 1), [shed((), *yearly(*c1))], BLANK, 75, 0, 13, 0, BLANK, 6); one('17.2', 307, 6, (U, skip, C5, 1, 1), [shed((), *yearly(*c2))], 3, 0, 75, 0, 13, 0, -1, 0, 6)
    # A total of -1 is below 0, also where its mean is rounded to 0.
    one('17: 307, a total of -1', 307, 5, (K, skip, C5, 1, 1), [shed((), *yearly(1, 1, -1, -1, -1))], 8, 0, -1, 0, 0, 0, 0, 0, 5)
    lakes = [shed((6,), *yearly(50, 40, BLANK, 30, 20, 10)), shed((5,), *yearly(1, 2, 3, 4, 5, 6)), shed((BLANK,), *yearly(3, 3, 3, 3, BLANK, BLANK))]
    one('17.3', 305, 6, (5, 1, C5), lakes, 1, 500000, 0, 2, 1, 2, -1, 0, 1, 0, NONE); one('17.3 strict', 305, 6, (5, 0, C5), lakes, 1, BLANK, 2, 0, 1, BLANK, 1, 0, BLANK)
    dry = yearly(5, 4, BLANK, 3, 2, 1); land = [shed((10,), *dry), shed((30,), *yearly(5, 4, 3, 2, 1, 0)), shed((20,), *dry)]; labels = ['Alluvium', 'Critical', 'Hard-Rock', 'Safe', 'Alluvium', 4]; rest = (0, 0, 0, 0, 0, 0, -1, 0)
    one('17.4', 311, 6, (K, 1, C5, 1, 0), land, 10, 0, 166667, 0, 1, 0, 3, 0, 2, 0, -1, 0, *rest, 0, 0, BLANK, BLANK, -1, 0, labels=labels); one('17.4 open', 311, 6, (K, 1, C5, 0, 0), land, 10, 0, 250000, 0, 1, 0, 3, 0, 2, 0, -1, 0, *rest, BLANK, BLANK, BLANK, -1, 0, labels=labels)
    one('17.5', 311, 6, (K, 1, C5, 1, 0), land[:1], 10, 0, 10**6, 0, 1, 0, NONE, 4, 0, -1, 0, labels=['Alluvium', ASSESSED]); one('17.5 blank and open', 311, 6, (K, 1, C5, 0, 1), land[:1], BLANK, BLANK, BLANK, NONE, 4, 0, -1, 0, labels=['Alluvium', ASSESSED])
    one('17.5 blank and fails', 311, 6, (K, 1, C5, 1, 1), land[:1], 0, 0, 0, 0, 0, 0, NONE, 4, 0, -1, 0, labels=['Alluvium', ASSESSED])
    wells = [shed((10,), (10, 50), (8, 40), (BLANK, 30), (5, 20), (0, 10), (0, 0)), shed((30,), *[(3, 10)]*5, (BLANK, 10))]; one('17.6', 316, 6, (1, C5, 1, 30, 100), wells, 10, 0, 250000, 0, 1, 0, 162500, 0, -1, 0, 0, 0, 300000, 0, 0, 0)
    years = shed((), (3, 2, 1000, 500, -10, -5, -5), (0, 0, 1200, 900, 30, -10, BLANK), (0, 0, 1300, 800, 20, -5, -5))
    one('17.7', 308, 3, (5, 0, 1, 0), [years], 1, 1000, 0, 1, -20, 0, 1, -1, 0, 1, 500000, 0, 1, 2, 1250, 0, 2, 10, 0, 1, 1, 0, 1, 680000, 0, 2, 0); one('17.7 strict', 308, 3, (5, 0, 0, 0), [years], 1, 1000, 0, 1, -20, 0, 1, -1, 0, 1, 500000, 0, 1, 2, 1250, 0, 2, BLANK, 1, BLANK, 1, 680000, 0, 2, 0)
    tanks = [shed((1000,), (50, 20, 5, 60, 3, 2), (40, 10, BLANK, 50, 4, 0), (0,)*6), shed((3000,), (100, 50, 10, 120, 0, 0), (80, 30, 10, 100, 0, 0), (0,)*6)]; behind = (833333, 388889, 83333, 800000, 266667, 100000, NONE, NONE, NONE)
    def six(name, sheds, on, year, four, drought, others, harder, trend_, counts, shares, filled=1, gaps=1, weeks=5, edge=0):
        """A group is its fall as a share, how many years this uses and its fall as an area."""
        one(name, 306, len(sheds[0][1]), (1, filled, gaps, weeks, edge, on, C5), sheds, year, *k(*four), *[x for a, n, b in (drought, others) for x in (*k(a), n, *k(b))], *k(harder, trend_), *counts, *k(*shares))
    for on, h in ((0, -1), (1, 1), (2, NONE)):
        six('17.8', tanks, on, 3, (0, 0, 10000, 2500), (600000, 1, 30), (750000, 2, 15), h, NONE, (1, 2, 0), behind); six('17.8 nonzero', tanks, on, 2, (50, 50000, 10000, 2500), (600000, 1, 30), (750000, 2, 15), h, NONE, (1, 2, 0), behind, filled=0)
    alone_ = (833333, 333333, 83333, 800000, 200000, BLANK, NONE, NONE, NONE)
    for on in (0, 1, 2): six('17.14', tanks[:1], on, 3, (0, 0, 10000, 2500), (666667, 2, 30), (NONE, 1, 0), (NONE, 1, NONE)[on], NONE, (2, 1, 0), alone_, weeks=4); six('17.15', tanks[:1], on, 3, (0, 0, 10000, 2500), (NONE, 0, NONE), (666667, 3, 20), NONE, NONE, (0, 3, 0), alone_, edge=1)
    rising = lambda *first: [shed((1000,), *[first if first and i == 0 else (100+10*i, 50+10*i, 0, 100+10*i, 5 if i < 2 else 0, 0) for i in range(6)])]; more = [10**6, 545455, 0, 10**6, 583333, 0, 10**6, 615385, 0, 10**6, 642857, 0, 10**6, 666667, 0]; four = (150, 150000, 80000, 0); late = 370370, 4, 50; less = 454545, 1, 50
    for on, h in ((0, 1), (1, 0), (2, 0)): six('17.16', rising(), on, 6, (150, 150000, 75000, 0), (476190, 2, 50), late, h, 1, (2, 4, 0), [10**6, 500000, 0, *more])
    no_rabi, no_kharif = rising(100, BLANK, 0, 100, 5, 0), rising(BLANK, 50, 0, 100, 5, 0); six('17.17', no_rabi, 2, 6, four, less, late, 0, 1, (2, 4, 0), [10**6, BLANK, 0, *more]); six('17.17 strict', no_rabi, 2, 6, (150, 150000, BLANK, 0), (BLANK, 1, BLANK), late, BLANK, 1, (2, 4, 0), [10**6, BLANK, 0, *more], gaps=0)
    six('17.18', no_kharif, 2, 6, (150, 150000, 75000, 0), less, late, 0, 1, (2, 4, 0), [BLANK, 500000, 0, *more])
    for on in (0, 1, 2): six('17.18 strict', no_kharif, on, 6, (150, 150000, 75000, 0), (BLANK, 1, BLANK), late, BLANK, BLANK, (2, 4, 0), [BLANK, 500000, 0, *more], gaps=0)
    for w in ((5, BLANK), (BLANK, 0)): no_weeks = rising(100, 50, 0, 100, *w); six('17.19', no_weeks, 2, 6, (150, 150000, 75000, 0), less, late, 0, 1, (1, 4, 1), [10**6, 500000, 0, *more]); six('17.19 strict', no_weeks, 2, 6, (150, 150000, 75000, 0), (BLANK, 1, BLANK), (BLANK, 4, BLANK), BLANK, 1, (1, 4, 1), [10**6, 500000, 0, *more], gaps=0)
    def falls(name, years, drought, others, *harder):
        for on, h in enumerate(harder): ask(g, name, m.line(17, 306, len(years), (1, 1, 1, 5, 0, on, C5), [shed((0,), *[(a, b, 0, 0, w, 0) for a, b, w in years])]), ('has', [(p+i, x) for p, l in ((10, drought), (15, others)) for i, x in ((0, k(l[0])[0]), (2, l[1]), (3, k(l[2])[0]))]+[(20, k(h)[0])]))
    falls('17.20', ((100, 60, 5), (200, 120, 0), (50, 30, 0)), (400000, 1, 40), (400000, 2, 50), 0, -1, NONE); falls('17.21', ((10, 4, 0), (10, 3, 0)), (NONE, 0, NONE), (650000, 2, 7), NONE, NONE, NONE)
    falls('17.21 more in rabi', ((4, 10, 0), (3, 10, 0)), (NONE, 0, NONE), (-1857143, 2, -6), NONE, NONE, NONE); falls('17.21 no water in kharif', ((0, 7, 5), (10, 10, 0)), (NONE, 1, -7), (0, 1, 0), NONE, -1, NONE)
    # A group with years of which none is used: both falls have the first missing reason, and with no year at all no answer.
    falls('17: 306, years and none used', ((LINE, BLANK, 5), (BLANK, 1, 5), (10, 5, 0)), (LINE, 0, LINE), (500000, 1, 5), LINE, LINE, NONE)
    # Only a rise in the trend takes the falls as areas. In the first example, with a fall, both say 1. With a level trend, and with the fall of the third example, areas and shares do not say the same.
    down = [(100-10*i, 50, 0, 100, 5 if i < 2 else 0, 0) for i in range(6)]; one('17: 306, the trend falls', 306, 6, (1, 1, 1, 5, 0, 2, C5), [shed((1000,), *down)], 6, *k(100, 100000, 50000, 0), *k(473684), 2, *k(45), *k(230769), 4, *k(15), *k(1, -1), 2, 4, 0, *k(*[x for i in range(6) for x in (10**6-100000*i, 500000, 0)]))
    level = [(100, 90, 0, 100, 5, 0), *[(20, 10, 0, 100, 0, 0)]*2, *[(200, 180, 0, 100, 5, 0)]*2, (20, 10, 0, 100, 0, 0)]; falls('17: 306, the trend is level', [(a, b, w) for a, b, _, _, w, _ in level], (100000, 3, 17), (500000, 3, 10), -1, 1, -1)
    # The same share and another area for each year: with a falling trend the shares count, which gives 0. And a rise with no water in kharif in the drought years: the areas are there.
    falls('17: 306, a falling trend with equal shares', ((3, 0, 0), (2, 0, 0), (1, 0, 5), (0, 0, 0), (0, 0, 0)), (10**6, 1, 1), (10**6, 4, 1), 0, -1, 0)
    falls('17: 306, a rising trend and a group without a share', ((0, 0, 5), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0)), (NONE, 1, 0), (10**6, 4, 3), NONE, -1, -1)
    def latest(name, sheds, filled, *l): ask(g, name, m.line(17, 306, len(sheds[0][1]), (1, filled, 1, 5, 0, 0, C5), sheds), ('has', l))
    latest('17: 306, no layer for one watershed, blank for the other', [shed((1,), (LAYER,)*6), shed((1,), (BLANK,)*6)], 1, (1, 0), (2, k(NONE)[0]), (4, k(NONE)[0]))
    latest('17: 306, nonzero by another watershed', [shed((10,), (0, 0, 0, 5, 0, 0), (0,)*6), shed((10,), (0, 0, 0, 3, 0, 0), (0, 0, 0, 4, 0, 0))], 0, (1, 2), (2, k(0)[0]), (4, k(0)[0]))
    latest('17: 306, an area of 0', [shed((0,), (0, 0, 0, 5, 0, 0))], 1, (1, 1), (2, k(5)[0]), (4, k(NONE)[0]), (6, k(NONE)[0]), (8, k(NONE)[0]))
    fields = [shed((100,), (50, 20, 10), (40, 40, BLANK)), shed((300,), (100, 180, 0), (60, 210, 30))]; behind = [1, 0, 1, *k(375000, 500000, 25000, 100000, 200000, 700000, 100000, 0, 1, 3)]
    one('17.9', 304, 2, (1, 300000, 600000, 80, 100), fields, 0, 0, *behind); one('17.9 half', 304, 2, (1, 300000, 600000, 1, 2), fields, 1, 0, *behind)
    # The rest is cut at 0 in the sums: the first watershed has 40 more than its land and the second 60 less, so 20 of 200 are left, and not 60. With `strict` a year with a missing cell has no share at all.
    over = [shed((100,), (100, 30, 10)), shed((100,), (20, 10, 10))]; one('17: 304, the rest is cut in the sums', 304, 1, (1, 300000, 600000, 80, 100), over, 1, 0, 2, 0, 0, *k(600000, 200000, 100000, 100000, 1, 1)); one('17: 304, the rest is cut', 304, 1, (1, 300000, 600000, 80, 100), over[:1], 1, 0, 1, 0, 0, *k(10**6, 300000, 100000, 0, 1))
    one('17: 304 strict', 304, 2, (0, 300000, 600000, 1, 2), fields, 1, 0, 1, 0, 1, *k(375000, 500000, 25000, 100000, BLANK, BLANK, BLANK, BLANK, 1, 3))
    # The share is 0.3000005 of the land, rounded 300,000 and more than that; 0.5999995 is rounded 600,000 and less; both are class 2.
    one('17: 304, the class from the exact share', 304, 1, (1, 300000, 600000, 80, 100), [shed((200003,), (0, 60001, 0))], 2, 0, 0, 1, 0, *k(0, 300000, 0, 700000, 2)); one('17: 304, the class from the exact share, high', 304, 1, (1, 300000, 600000, 80, 100), [shed((10**7,), (0, 5999996, 0))], 2, 0, 0, 1, 0, *k(0, 600000, 0, 400000, 2))
    for i in range(4):
        cells = [50, 20, 10, 100]; cells[i] = BLANK; one(f'17: 304, one of the four cells is missing, {i}', 304, 1, (1, 300000, 600000, 80, 100), [shed(cells[3:], cells[:3]), shed((100,), (10, 70, 10))], *((3, 0, 0, 0, 1) if i in (1, 3) else (0, 0, 1, 0, 1)), *k(100000, 700000, 100000, 100000), *((None, 4) if i in (1, 3) else (1, 0)), 3, 0)
    sides = 160000, 100000
    def slopes(name, rows, single, *a, farms=150000):
        """Watersheds with their trees, shrubs, advice, farmland and whether this is above its limit."""
        one(name, 300, 0, (150000, 100000, farms, single), [shed(r) for r in rows], *[x for r in a for x in k(*r[:3])], *[x for r in a for x in k(*r[3:])])
    ten = lambda *x: [(*sides, *x)]; slopes('17.10', ten(50000, 30000, 60000, 40000, 1), 0, (1, 0, 0, 150000, 0)); slopes('17.10 both', ten(50000, 30000, 60000, 40000, 1), 1, (1, 0, 1, 180000, 1))
    slopes('17.22', [(*sides, 50001, 30000, 60000, 40000, c) for c in (0, 1, 2, 3, BLANK)], 0, *[(1, 0, a, 150001, 1) for a in (0, 1, 0, 1, BLANK)]); slopes('17.22 not above', ten(50000, 30000, 60000, 40000, BLANK), 0, (1, 0, 0, 150000, 0))
    slopes('17.23', [(a, b, 0, 0, 0, 0, 1) for a, b in ((150000, 100000), (150001, 100001), (BLANK, LINE))], 0, (0, 0, 0, 0, 0), (1, 1, 0, 0, 0), (BLANK, LINE, 0, 0, 0))
    for x, a, b in (((BLANK, 60000), (1, 150001, 1), (BLANK,)*3), ((30000, LINE), (LINE,)*3, (LINE,)*3), ((BLANK, LINE), (LINE,)*3, (BLANK,)*3)): slopes('17.24', ten(50001, *x, 40000, 1), 0, (1, 0, *a)); slopes('17.24 both', ten(50001, *x, 40000, 1), 1, (1, 0, *b))
    for s in (0, 1): slopes('17.25', [(*sides, LINE, LINE, LINE, LINE, c) for c in (2, 1, BLANK)], s, *[(1, 0, a, LINE, LINE) for a in (0, LINE, BLANK)])
    for s in (0, 1): slopes('17: 300, class 0 without farmland', [(*sides, LINE, LINE, LINE, LINE, 0)], s, (1, 0, 0, LINE, LINE))
    slopes('17: 300, farmland above 100 percent', ten(10**6, 0, 10**6, 0, 1), 0, (1, 0, 1, 2*10**6, 1))
    def rain(name, years, *a, gaps=1, limits=(740, 960, 1200, 1620)): one(name, 297, len(years[0]), (gaps, *limits), [shed((), *yearly(*y)) for y in years], *[x for c, _, _ in a for x in k(c)], *[x for _, v, n in a for x in (*k(v), n)])
    values = 0, 739, 740, 741, 959, 960, 1199, 1200, 1619, 1620; rain('17.26', [[v] for v in (*values, BLANK)], *[(c, v, 1) for c, v in zip((0, 0, 1, 1, 1, 2, 2, 3, 3, 4), values)], (BLANK, BLANK, 0))
    two_years = (739, 740), (740, 741), (1620, BLANK), (BLANK, LINE); rain('17.27', two_years, (0, 740, 2), (1, 741, 2), (4, 1620, 1), (BLANK, BLANK, 0)); rain('17.27 strict', two_years, (0, 740, 2), (1, 741, 2), (BLANK, BLANK, 1), (BLANK, BLANK, 0), gaps=0)
    rain('17.28', [[5]], (3, 5, 1), limits=(5, 5, 0, 10)); rain('17.28', [[-1]], (0, -1, 1), limits=(5, 5, 0, 10))
    rain('17: 297, limits in no order', [[5]], (2, 5, 1), limits=(10, 5, 3, 7))
    # Just below each limit, by a third of a unit, with the mean rounded to the limit.
    for i, v in enumerate((740, 960, 1200, 1620)): rain('17: 297, below by a third', [(v, v, v-1), (v, v, v+1)], (i, v, 3), (i+1, v, 3))
    one('17.11', 312, 3, (5, 0), [shed((), (3, 2, 1), (0, 0, 6), (0, 5, BLANK))], *k(16667, 0, 30000, 1, BLANK, BLANK)); one('17: 312, the drought year does not name mild', 312, 1, (5, 0), [shed((), (BLANK, 5, 0))], BLANK, 1, 0)
    hills = [shed((1, 10, 800000, 0, 0, 0, 0)), shed((1, 10, 600000, 0, 0, 0, 0)), shed((3, 20, 100000, 0, 0, 0, 0))]; none = [0]*8
    one('17.12', 313, 0, (1, 1), hills, 1, 0, 400000, 0, *none, 2, 3); one('17.12 alike', 313, 0, (1, 0), hills, 1, 0, 500000, 0, *none, 2, 3); one('17.12 with a gap', 313, 0, (1, 1), [*hills[:2], shed((3, 20, BLANK, 0, 0, 0, 0))], 1, 0, 700000, 0, *none, 2, 3)
    forms = [shed((1, 600000, 400000, 0, 0, 0)), shed((3, 200000, 800000, 0, 0, 0))]; one('17.13', 298, 0, (1, 0, 100, 1), forms, *k(1, 1, 2, 1, 2, 1, 1, 300000, 700000, 0, 0, 0)); one('17.13 with a gap', 298, 0, (1, 0, 100, 1), [forms[0], shed((BLANK, 200000, 800000, 0, 0, 0))], *k(0, 1, 2, 1, 1, 2, 1, 600000, 400000, 0, 0, 0))
    # Two missing cells with two reasons: the first in the order of the rule gives its own. And the first and last value of a range, without model.py.
    one('17: 312, moderate before severe', 312, 1, (5, 0), [shed((), (0, LINE, BLANK))], LINE, LINE)
    one('17: 308, kharif before zaid', 308, 1, (5, 0, 1, 0), [shed((), (0, 0, 1, 1, LINE, 1, BLANK))], 0, NONE, 0, NONE, 0, NONE, 0, NONE, 0, 1, 1, 0, 1, LINE, 0, LINE, 0, 10**6, 0, 1, 0)
    one('17: 311, the class before the trend', 311, 1, (K, 1, C5, 0, 0), [shed((10,), (BLANK,))], LINE, LINE, LINE, LINE, LINE, BLANK, labels=['Alluvium', 2])
    one('17.13 strict', 298, 0, (1, 0, 100, 0), [shed((1, 600000, 400000, 0, 0, 0)), shed((BLANK, 200000, 800000, 0, 0, 0))], BLANK, 1, 0, 2, 0, 1, 0, *[BLANK]*8)
    one('17: 313, code 100', 313, 0, (1, 0), [shed((100, 1, 0, 0, 0, 0, 0))], 100, 0, *[0, 0]*5, 1, 1); ask(g, '17: 313, code 101', m.line(17, 313, 0, (1, 0), [shed((101, 1, 0, 0, 0, 0, 0))]), 13)
    ask(g, '17: 300, a share above 100 percent', m.line(17, 300, 0, (0, 0, 0, 0), [shed((10**6+1, *[0]*6))]), 13)
# A question of each entry with two watersheds and, where it has years, six of them, whose figures are there, so that each cell has something to change.
def base():
    l = ['Alluvium', 'Critical', 'Hard-Rock', 'Safe']
    return {307: ((1, 1, C5, 1, 1), 6, [shed((), *yearly(5, 4, 3, 2, 1, -9)), shed((), *yearly(1, 2, 3, 4, 5, 7))]), 305: ((5, 1, C5), 6, [shed((6,), *yearly(60, 50, 40, 30, 20, 10)), shed((5,), *yearly(1, 2, 3, 4, 5, 6))]),
            311: ((1, 1, C5, 1, 0), 6, [shed((10,), *yearly(6, 5, 4, 3, 2, 1)), shed((30,), *yearly(1, 2, 3, 4, 5, 6))], l), 316: ((1, C5, 1, 30, 100), 6, [shed((10,), (10, 60), (8, 50), (1, 40), (5, 30), (0, 20), (0, 10)), shed((30,), *[(3, 10+i) for i in range(6)])]),
            308: ((5, 0, 1, 0), 3, [shed((), (3, 2, 1000, 500, -10, -5, -5), (0, 0, 1200, 900, 30, -10, 4), (0, 0, 1300, 800, 20, -5, -5)), shed((), (9, 2, 10, 5, 1, 2, 3), (1, 0, 12, 9, 3, 1, 4), (7, 0, 13, 8, 2, 5, 5))]),
            306: ((1, 0, 1, 5, 0, 2, C5), 6, [shed((1000,), (50, 20, 5, 60, 3, 2), (52, 10, 3, 50, 4, 0), (54, 30, 2, 70, 0, 1), (56, 20, 4, 60, 9, 0), (58, 33, 1, 80, 2, 2), (61, 30, 7, 90, 1, 5)), shed((3000,), (100, 50, 10, 120, 0, 3), (80, 30, 10, 100, 7, 1), (4, 3, 2, 9, 1, 0), (30, 7, 3, 20, 4, 2), (60, 40, 3, 90, 0, 0), (70, 8, 1, 80, 3, 1))]), 304: ((1, 300000, 600000, 1, 2), 2, [shed((100,), (50, 20, 10), (40, 40, 9)), shed((300,), (100, 180, 0), (60, 210, 20))]),
            300: ((150000, 100000, 150000, 1), 0, [shed((160000, 100001, 50001, 30000, 60000, 40000, 1)), shed((1, 200000, 50000, 60000, 90000, 7, 3))]), 297: ((1, 5, 10, 12, 20), 3, [shed((), *yearly(9, 12, 13)), shed((), *yearly(30, -4, 11))]), 312: ((5, 0), 3, [shed((), (3, 2, 1), (0, 0, 6), (0, 5, 1)), shed((), (3, 7, 1), (9, 0, 6), (0, 5, 4))]),
            313: ((1, 1), 0, [shed((1, 10, 800000, 1, 2, 3, 4)), shed((3, 20, 100000, 5, 6, 7, 8)), shed((3, 7, 100, 5, 9, 7, 8))]), 298: ((1, 0, 100, 1), 0, [shed((1, 600000, 400000, 7, 5, 3)), shed((3, 200000, 800000, 1, 2, 9))])}
def replaced(sheds, w, y, i, c):
    """The watersheds with another cell: number i of those that watershed w has once, or with a y of those of year y."""
    return [s if j != w else ([*s[0][:i], c, *s[0][i+1:]], s[1]) if y is None else (s[0], [t if n != y else [*t[:i], c, *t[i+1:]] for n, t in enumerate(s[1])]) for j, s in enumerate(sheds)]
def places(sheds): return [(w, None, i) for w, s in enumerate(sheds) for i in range(len(s[0]))]+[(w, y, i) for w, s in enumerate(sheds) for y, t in enumerate(s[1]) for i in range(len(t))]
def alone():
    """Each cell missing alone, for every reason, with both kinds of gaps."""
    g = 'one input missing'; GAPS = {307: 1, 305: 1, 311: 1, 316: 0, 308: 2, 306: 2, 304: 0, 313: 0, 298: 3, 297: 0}
    for entry, (arguments, Y, sheds, *labels) in base().items():
        for gaps in (0, 1) if entry in GAPS else (0,):
            a = [gaps if i == GAPS.get(entry) else x for i, x in enumerate(arguments)]
            for turn in (1, 2) if entry in (307, 311) else (a[0],):
                a[0] = turn
                for p in places(sheds):
                    for why in range(1, 6): x = [entry, Y, a, replaced(sheds, *p, (None, why)), *labels]; ask(g, f'{entry} {p} {why}', m.line(17, *x), m.answer(17, *x))
            for i in range(len(labels[0]) if labels else 0):
                for why in range(1, 6): x = [entry, Y, a, sheds, [*labels[0][:i], why, *labels[0][i+1:]]]; ask(g, f'{entry} name {i} {why}', m.line(17, *x), m.answer(17, *x))
    for how in range(1, 8):
        for gaps in (0, 1):
            for i in range(6):
                for why in range(1, 6):
                    for c in (1, 2) if how < 5 else (1,):
                        for j in range(c): row = pairs((3, 2), (1, 5), (4, 1), (6, 3), (5, 7), (9, 4)); row[i][j] = None, why; x = [c, how, gaps, 100, C5, 6, [row]]; ask(g, f'15 {how} {i} {why}', m.line(15, *x), m.answer(15, *x))
def named(entry, W, Y, arguments):
    """The figures of an answer that can be missing: where each begins, and the cells that it names, in the order of the rule. A cell is (watershed, year or None, place), and a name of 311 (watershed, 'name', 0 or 1).
    The cells are written down here a second time, as the statement in Vox and model.py could have the same mistake."""
    all_w, all_y = range(W), range(Y); once = lambda i, l=None: [(w, None, i) for w in (all_w if l is None else l)]; column = lambda w, *i: [(w, y, j) for y in all_y for j in i]; out = {}
    def put(at, *lists): out[at] = [c for l in lists for c in l]
    for w in all_w:
        if entry == 307: put(2*w, column(w, 0)); [put(2*W+7*w+i, column(w, 0)) for i in (0, 2, 4)]
        if entry == 297: put(2*w, column(w, 0)); put(2*W+3*w, column(w, 0))
        if entry == 305: put(6+2*w, column(w, 0))
        if entry == 311:
            a, c = (w, 'name', 0), (w, 'name', 1); put(4+8*w, [c], column(w, 0)); put(8+8*w, [c]); put(10+8*w, column(w, 0))
            put(6+8*w, [a, c] if w == 0 else [a])  # the second watershed has hard rock, whose text needs no class
        if entry == 316: put(4+6*w, column(w, 0, 1)); put(6+6*w, column(w, 0, 1)); put(8+6*w, column(w, 1))
        if entry == 308:
            for i, mine in enumerate(((0,), range(1, Y))): put(26*w+13*i+1, column(w, 0, 1), [(w, y, 2) for y in mine]); [put(26*w+13*i+n, column(w, 0, 1), [(w, y, j) for y in mine for j in (4, 5, 6)]) for n in (4, 7)]; put(26*w+13*i+10, column(w, 0, 1), [(w, y, j) for y in mine for j in (2, 3)])
        if entry == 304: put(5+8*Y+2*w, [c for y in all_y for c in ((w, y, 1), (w, None, 0))])
        if entry == 300: crops = once(2, [w])+once(3, [w])*arguments[3]+once(4, [w])+once(5, [w]); put(6*w, once(0, [w])); put(6*w+2, once(1, [w])); put(6*w+4, once(6, [w]), crops); put(6*W+4*w, crops); put(6*W+4*w+2, crops)
        if entry == 312: [(put(4*(Y*w+y), [(w, y, i) for i in (0, 1, 2)]), put(4*(Y*w+y)+2, [(w, y, i) for i in (1, 2)])) for y in all_y]
    if entry == 305: put(1, *[column(w, 0) for w in all_w])
    if entry in (311, 316): put(0, *[[*out[4+(8 if entry == 311 else 6)*w], (w, None, 0)] for w in all_w]); put(2, out[0])
    if entry == 304: put(0, *[out[5+8*Y+2*w] for w in all_w]); [put(5+8*y+2*i, [c for w in all_w for c in (*[(w, y, j) for j in (0, 1, 2)], (w, None, 0))]) for y in all_y for i in range(4)]
    if entry == 306:
        w = arguments[0]-1; area = (w, None, 0); weeks = column(w, 4, 5); last = [(w, Y-1, 3)]; put(1, last); put(3, last, [area]); [put(5+2*i, [c for y in all_y for c in ((w, y, 1+i), area)]) for i in (0, 1)]
        for at, mine in ((9, (0, 1)), (14, range(2, Y))): fall = [(w, y, j) for y in mine for j in (0, 1)]; put(at, weeks, fall); put(at+3, weeks, fall)
        put(19, column(w, 0) if arguments[5] == 2 else [], out[9], out[14]); put(21, column(w, 0)); [put(26+6*y+2*i, [c for s in all_w for c in ((s, y, i), (s, y, 3))]) for y in all_y for i in range(3)]
    if entry == 313: put(0, once(0)); means = [[c for w in all_w for c in ((w, None, i), *[(w, None, 1)]*arguments[1])] for i in range(2, 7)]; [put(2+2*i, l) for i, l in enumerate(means)]
    if entry == 298: own = [(arguments[0]-1, None, i) for i in range(1, 6)]; means = [[c for w in all_w for c in ((w, None, i), (w, None, 0))] for i in range(1, 6)]; put(0, own, *means); [put(at, own) for at in (2, 4, 6)]; [put(at, *means) for at in (8, 10, 12)]; [put(14+2*i, l) for i, l in enumerate(means)]
    return out
def steady():
    """A question of each entry in which every figure is known, each with the places of `gaps` and the values of the other arguments that say which cells are named."""
    fall = yearly(9, 8, 7, 6, 5); below = yearly(-5, -6, -7, -8, -9); l = ['Alluvium', 'Critical', 'Hard-Rock', 'Critical']; b = base(); rising = [(100+10*i, 50+9*i, 5+i, 200+i, 5 if i < 2 else 0, 0) for i in range(5)]
    return {307: [((t, 0, C5, 1, 1), [shed((), *fall)]*2) for t in (1, 2)], 305: [((5, 0, C5), [shed((6,), *fall), shed((9,), *fall), shed((1,), *fall)])], 311: [((t, 0, C5, 0, u), [shed((10,), *below), shed((30,), *below)], l) for t in (1, 2) for u in (0, 1)],
            316: [((0, C5, 0, 30, 100), [shed((10,), *[(1, 20-i) for i in range(5)]), shed((30,), *[(2, 30-i) for i in range(5)])])], 308: [((5, 0, 0, r), b[308][2][:1]*2) for r in (0, 1)], 306: [((w, f, 0, 5, 0, on, C5), [shed((1000,), *rising), shed((3000,), *rising)]) for w in (1, 2) for f in (0, 1) for on in (0, 1, 2)],
            304: [((0, 300000, 600000, 1, 2), b[304][2])], 300: [((1, 1, 1, s), [shed((9, 9, 8, 7, 6, 5, 1)), shed((9, 9, 8, 7, 6, 5, 3))]) for s in (0, 1)], 312: [((5, 0), b[312][2])], 313: [((0, w), b[313][2]) for w in (0, 1)], 298: [((w, o, 100, 0), b[298][2]) for w in (1, 2) for o in (0, 1)], 297: [((0, 5, 10, 12, 20), b[297][2])]}
def names_first():
    """With `strict` each cell missing alone, and each two of them with two reasons: every figure has the reason of the first one that it names, and is known when it names none. With `skip` all cells of a figure missing: it has the reason of the first."""
    g = 'the first missing cell'; WEEKS_AT = {308: (0, 1), 306: (4, 5)}
    for entry, questions in steady().items():
        for arguments, sheds, *labels in questions:
            W, Y = len(sheds), len(sheds[0][1]); table = named(entry, W, Y, arguments); every = places(sheds)+[(w, 'name', i) for w in range(W) for i in (0, 1)]*len(labels)
            def without(missing, a=arguments):
                s, n = sheds, list(labels[0]) if labels else None
                for c, r in missing.items():
                    if c[1] == 'name': n[2*c[0]+c[2]] = r
                    else: s = replaced(s, *c, (None, r))
                return m.line(17, entry, Y, a, s, *([n] if labels else []))
            def has(name, missing, figures, a=arguments): ask(g, f'{entry} {name}', without(missing, a), ('names', [(at+1, next((missing[c] for c in l if c in missing), 0)) for at, l in figures.items()]))
            has('nothing missing', {}, table)
            for i, c in enumerate(every):
                has(c, {c: 3}, table)
                for d in every[i+1:]:
                    # Without the whole of the last year in both watersheds the latest year is an earlier one.
                    if not (entry == 306 and c[1:] == d[1:] == (Y-1, 3)): has((c, d), {c: 2, d: 4}, table)
            at = {307: 1, 305: 1, 311: 1, 316: 0, 308: 2, 306: 2, 304: 0, 313: 0, 298: 3, 297: 0}.get(entry)
            for place, l in table.items():
                l = [c for c in l if c[1] in (None, 'name') or c[2] not in WEEKS_AT.get(entry, ())]
                if at is not None: has(f'skip {place}', {**dict.fromkeys(l, 4), l[0]: 2}, {place: l}, [1 if i == at else x for i, x in enumerate(arguments)])
def both_ends():
    """Each argument and each cell at both ends of its range has an answer, and one further a refusal. The ranges of the cells are written down here a second time."""
    g = 'the ends of each range'; area, amount, share, weeks = (0, A14), (-A14, A14), (0, 10**6), (0, 100)
    cells = {307: ([], [amount]), 305: ([area], [area]), 311: ([area], [amount]), 316: ([area], [area]*2), 308: ([], [weeks]*2+[amount]*5), 306: ([area], [area]*4+[weeks]*2), 304: ([area], [area]*3), 300: ([share]*6+[(0, 3)], []), 312: ([], [weeks]*3), 313: ([(0, 100), area]+[share]*5, []), 298: ([area]+[share]*5, []), 297: ([], [amount])}
    for entry, (arguments, Y, sheds, *labels) in base().items():
        put = lambda name, a, s, want: ask(g, f'{entry} {name}', m.line(17, entry, Y, a, s, *labels), want)
        for w, y, i in places(sheds):
            low, high = cells[entry][y is not None][i]
            for v, want in ((low, ('begins', '0')), (high, ('begins', '0')), (low-1, 13), (high+1, 13)): put((w, y, i, v), arguments, replaced(sheds, w, y, i, (v, 0)), want)
        at = 0
        for good, wrong in ARGUMENTS[entry]:
            n = len(good[0]) if isinstance(good[0], tuple) else 1
            for l, want in ((good, ('begins', '0')), (wrong, 11)):
                for v in l: put((at, v), [*arguments[:at], *(v if n > 1 else (v,)), *arguments[at+n:]], sheds, want)
            at += n
CRIT = (0, 10**9), (-1, 10**9+1); TURN = (1, 2), (0, 3)
SHARES = (0, 10**6), (-1, 10**6+1); WEEKS = (0, 100), (-1, 101)
ARGUMENTS = {307: [TURN, FLAG, CRIT, FLAG, FLAG], 305: [((0, A14), (-1, A14+1)), FLAG, CRIT], 311: [TURN, FLAG, CRIT, FLAG, FLAG], 316: [FLAG, CRIT, FLAG, QUORUM], 308: [WEEKS, FLAG, FLAG, FLAG], 306: [((1, 2), (0, 3, -1)), FLAG, FLAG, WEEKS, FLAG, ((0, 1, 2), (-1, 3)), CRIT], 304: [FLAG, SHARES, SHARES, QUORUM], 300: [SHARES]*3+[FLAG], 297: [FLAG]+[((0, A14), (-1, A14+1))]*4,
             312: [WEEKS, FLAG], 313: [FLAG, FLAG], 298: [((1, 2), (0, 3, -1)), FLAG, ((0, 1000), (-1, 1001)), FLAG]}
def refusals():
    g = 'refused beside each choice'
    def flat(a): return [y for x in a for y in (x if isinstance(x, tuple) else (x,))]
    for entry, (_, Y, sheds, *labels) in base().items():
        sheds = [(a, b[:1]) for a, b in sheds[:2]]; Y = len(sheds[0][1]); once, years = m.CELLS[entry]; ranges = {**{(None, i): r for i, r in enumerate(once)}, **{(0, i): r for i, r in enumerate(years or [])}}; bad = []
        for w in (0, 1):
            for (y, i), r in ranges.items(): bad += [((Y, replaced(sheds, w, y, i, c), *labels), 13) for c in no_cells(*r)]
        two = [(2*Y, [(a, b*2) for a, b in sheds], *labels)]*bool(years)  # two years, and a cell of the second that is none
        for Y2, one, *l in two: bad += [((Y2, replaced(one, 0, 1, i, c), *l), 13) for i, r in enumerate(years) for c in no_cells(*r)]
        if labels:
            for i in range(4): bad += [((Y, sheds, [*labels[0][:i], x, *labels[0][i+1:]]), 13) for x in (0, 6, -1, [1114112], [115, -1])]+[((Y, sheds, [*labels[0][:i], x, *labels[0][i+1:]]), 12) for x in ('s'*1001, [-1]*1001)]
        other = (0, [(a, []) for a, _ in sheds]) if years else (1, sheds)  # a list of years too short, or one for an entry without
        sizes = [((*other, *labels), 12), ((2 if not years else 101, [(a, (b or [[]])*(2 if not years else 101)) for a, b in sheds], *labels), 12)]
        beside(entry, lambda a, d: m.line(17, entry, d[0], flat(a), *d[1:]), [(good[:1] if entry == 306 and good in (WEEKS[0], CRIT[0]) else good, wrong) for good, wrong in ARGUMENTS[entry]], [(Y, sheds, *labels), *two], bad+sizes, g)
        # Without a watershed: w can be none then, and in the other entries there is one too few.
        for choice in itertools.product(*[good for good, _ in ARGUMENTS[entry]]): [ask(g, f'{entry} W = 0', m.line(17, entry, y, flat(choice), [], *[[] for _ in labels]), 11 if entry in (298, 306) else 12) for y in (Y, 2)]
        if entry == 306: ask(g, '306 of 100,001 watersheds with two years', m.line(17, 306, 2, flat([good[0] for good, _ in ARGUMENTS[306]]), two[0][1][:1]*(10**5+1)), 12)
        one = replaced(sheds[:1], 0, None, 0, (None, 1)) if entry == 313 else sheds[:1]  # no code: with one for each of 100,001 the program would take minutes where it accepts them
        a = flat([good[0] for good, _ in ARGUMENTS[entry]]); w = [m.line(17, entry, Y, a, sheds, *labels).split(), m.line(17, entry, Y, a, one*(10**5+1), *[l[:2]*(10**5+1) for l in labels]).split()]
        ask(g, f'{entry} W = 100,001', ' '.join(w[1]), 12); w[1][4] = '-1'; ask(g, f'{entry} argument and W = 100,001', ' '.join(w[1]), 11)
        for x in (w[0][:-1], w[0]+['0'], w[0]+['0', '0'], [*w[0][:2], '3', *w[0][3:]], [*w[0][:2], '1', *w[0][3:]], [*w[0][:2], '-2', *w[0][3:]], [*w[0][:2], 'M', *w[0][3:]], [*w[0][:3], '-1', *w[0][4:]], [*w[0][:3], 'M', *w[0][4:]], [w[0][0], str(entry+1000), *w[0][2:]], [w[0][0], 'M', *w[0][2:]], w[0][:4]): ask(g, f'{entry} no question', ' '.join(x), 2)
        ask(g, f'{entry} another number of years', ' '.join([*w[0][:3], str(Y+2), *w[0][4:]]), 2 if years else 12)
        for i in range(4, 4+len(a)): x = w[0][:]; x[i] = 'M'; ask(g, f'{entry} a mark for argument {i}', ' '.join(x), 11)
        if entry in (304, 316): x = w[0][:]; x[7:9] = '0', 'M'; ask(g, f'{entry} a mark for d, and c = 0', ' '.join(x), 11)
    for entry in (295, 296, 299, 301, 302, 303, 309, 310, 314, 315, 317, 0): ask(g, f'no table for {entry}', f'17 {entry} 1 1 1 1 1 1 1 0 1 0', 2)
    # Section 15.
    rows = lambda a, d: m.line(15, d[0], *a, *d[1:]); good = (1, [ones(1, 2)[:n] for n in (1,)]), (0, [[]]); wide = [((n, [ones(*range(n))]), 12) for n in (1001,)]
    for c in (1, 2):
        for hows in ((1, 2, 3), (4,), (5, 6, 7) if c == 1 else ()):
            if not hows: continue
            n = 101 if hows[0] == 4 else 1001; bad = [((c, 1, []), 12), ((c, 0, []), 12)]+[((c, n, [pairs(*[(1, 1)]*n)]*r_), 12) for r_ in (1, 2)]*(hows[0] != 1)+[((c, 2, [pairs((3, 2), (4, 5)), [[x, (1, 0)], k(1, 2)]]), 13) for x in no_cells(-A14, A14)]
            if c == 2: bad += [((c, 2, [pairs((3, 2), (4, 5)), [k(1, 2), [(1, 0), x]]]), 11 if (x[0] or 0) < 0 else 13) for x in [*no_cells(0, A14), (-1, 4), (-A14, 0), (0, 4)]]
            beside(15, rows, [(hows, (0, 8, *((5, 6, 7) if c == 2 else ()))), FLAG, ((1, 10**6), (0, 10**6+1, -1)), CRIT], [(c, 1, [pairs((1, 1))]), (c, 0, [[]])], bad, g)
    for l in (f'15 1 1 0 1 0 1 1 5', f'15 1 1 0 1 0 1 1 5 0 1', f'15 1 1 0 1 0 1 1', f'15 2 1 0 1 0 1 1 5 0', f'15 1 1 0 1 0 1 1 5 0 1 0', '15 1 1 0 1 0 -1 0', '15 1 1 0 1 0 1 -1', '15 1 1 0 1 0 M 1 5 0', '15 1 1 0 1 0 1 M 5 0', '15 M 1 0 1 0 1 1 5 0', '15 1 1 0 1 0', '15', '15 1 1 0 1 0 2 1 5 0'): ask(g, '15 no question', l, 2)
    for i in range(2, 6): x = '15 1 1 0 1 0 1 1 5 0'.split(); x[i] = 'M'; ask(g, '15 a mark for an argument', ' '.join(x), 11)
    for r, n, why in ((10**6+1, 0, 12), (10**14, 0, 12), (0, 10**14, 12), (0, 1, 12), (0, 2, 12), (0, 0, 12)): ask(g, f'15 of {r} rows of {n}', f'15 1 1 0 1 0 {r} {n}', why); ask(g, f'15 argument and {r} rows of {n}', f'15 1 8 0 1 0 {r} {n}', 11)
    ask(g, '15 size and range', m.line(15, 1, 5, 0, 1, 0, 1001, [ones(A14+1, *[1]*1000)]), 12)
    # Section 16.
    beside(16, lambda a, d: m.line(16, *a, d), [FLAG], [['safe'], [4, 'hard rock', '']], [([], 12), (['safe', 'a'*1001], 12), ([0, 'a'*1001], 12), *[(x, 13) for w in (0, 6, -1, [1114112], [-1], [97, 1114112]) for x in ([w], ['safe', w], [1, w, 'x'])]], g)
    for t in (0, 1): ask(g, '16 of 100,001 names', m.line(16, t, [1]*(10**5+1)), 12)
    for l in ('16', '16 0', '16 0 1', '16 0 1 0', '16 0 1 2 1', '16 0 1 1 2 97', '16 0 1 1 1 97 98', '16 0 1 1 -1', '16 0 1 1 M', '16 0 1 M 1', '16 0 -1', '16 0 M', '16 0 0 0', '16 0 1 -1 1', f'16 0 {10**14} 0 1'): ask(g, '16 no question', l, 2)
    ask(g, '16 a mark for the table', '16 M 1 0 1', 11); ask(g, '16 a mark for a reason', '16 0 1 0 M', 13); ask(g, '16 a mark for a letter', '16 0 1 1 1 M', 13)
def ends():
    """The first two and the last two values of each range, in questions whose answers have to be different for the two, or alike where the rule cannot tell them apart."""
    g = 'ends of ranges'; T = A14
    def two(kind, make, v, w, alike=False):
        a, b = m.answer(kind, *make(v)), m.answer(kind, *make(w)); as_said = (a == b) == alike and a.split()[0] == b.split()[0] == '0'
        if not as_said: a = b = f'an answer by model.py, {"alike" if alike else "another"} for the two'  # no answer of the program is this text
        for x, said in ((v, a), (w, b)): ask(g, f'{kind}: {str(x)[:20]} of {str(v)[:20]} and {str(w)[:20]}', m.line(kind, *make(x)), said)
    # 15. Rows and entries of 0, 1, 2 and 3, and the ends of the numbers of entries. A row of 1,000,000 entries, and as many rows, are in runner_test.py.
    for how in range(1, 8):
        for gaps in (0, 1):
            for c in (1, 2) if how < 5 else (1,):
                row = lambda n, c=c: pairs(*[(7*i % 10-4, i % 3 if c == 2 else 1) for i in range(n)])
                for n in range(8): x = [c, how, gaps, 1000, C5, n, [row(n)]]; ask(g, f'15: {how} of {n}', m.line(15, *x), m.answer(15, *x)); x = [c, how, gaps, 1, C5, 3, [row(3)]*n+[row(6)[3:]]]; ask(g, f'15: {how}, {n+1} rows', m.line(15, *x), m.answer(15, *x))
                last = 100 if how == 4 else 1000; two(15, lambda n: [c, how, gaps, 1, C5, n, [row(n)]], last-1, last)
                for v, w in ((-T, -T+1), (-1, 0), (0, 1), (T-1, T)): two(15, lambda x: [c, how, gaps, 1, C5, 5, [pairs((x, 1), (w, 1), (v, 1), (w, 1), (v, 1))]], v, w, how > 5)
            if how < 5: two(15, lambda y: [2, how, gaps, 1000, 0, 2, [pairs((3, y), (1, 1))]], 0, 1); two(15, lambda y: [2, how, gaps, 1, 0, 2, [pairs((3, y), (1, 1))]], T-1, T)
    two(15, lambda s: [2, 3, 0, s, 0, 1, [pairs((T, 1))]], 1, 2); two(15, lambda s: [2, 3, 0, s, 0, 1, [pairs((T, 1))]], 10**6-1, 10**6)
    # `crit` where 18 (|S| - 1)^2 10^8 and crit V are next to each other: at 486,000,000 for five values, and at the ends of its range for rows of so many values with this S.
    def rising(size, tied, s):
        """A row whose first values are equal in groups of these sizes, and all others larger one by one, in an order with the sum of signs [s]."""
        l = [i for i, n in enumerate(tied) for _ in range(n)]; whole = size*(size-1)//2-sum(n*(n-1)//2 for n in tied); down = (whole-s)//2
        for v in range(len(l), size): d = min(down, len(l)); l.insert(len(l)-d, v); down -= d
        return ones(*l)
    for size, tied, s, v in ((1000, (), 2, 0), (872, (8, 6), 27167, 10**9-1)): two(15, lambda c: [1, 6, 1, 1, c, size, [rising(size, tied, s)]], v, v+1)
    up = ones(1, 2, 3, 4, 5); two(15, lambda c: [1, 6, 1, 1, c, 5, [up]], 485_999_999, 486_000_000); two(15, lambda c: [1, 6, 1, 1, c, 5, [ones(5, 4, 3, 2, 1)]], 485_999_999, 486_000_000)
    two(15, lambda c: [1, 6, 1, 1, c, 5, [ones(2, 1, 1, 1, 1)]], 0, 1, True); x = [1, 6, 1, 1, 10**9, 6, [ones(1, 2, 3, 4, 5, 6)]]; ask(g, '15: the largest crit', m.line(15, *x), m.answer(15, *x)); x = [1, 6, 1, 1, 10**9, 5, [up]]; ask(g, '15: the largest crit', m.line(15, *x), [0, 0, 0, 1, 0, 5])
    # A quarter of a tie, and halves that are rounded up on both sides of 0.
    for a, r in ((1, 1), (-1, 0), (3, 2), (-3, -1)): ask(g, '15: a half', m.line(15, 2, 3, 0, 1, 0, 1, [pairs((a, 2))]), [r, 0, a, 2, 0, 1])
    # 16. The first and the last character, and texts of 0, 1, 999 and 1,000 of them.
    for t in (0, 1):
        for x in ([0], [1], [1114110], [1114111], [115, 97, 102, 101], [32]*999, [32]*1000, [32]*996+[115, 97, 102, 101], [45]*995+[83, 65, 70, 69]+[9], 'x'*1000): y = [t, [x, 'safe', x]]; ask(g, f'16: {x[:9]}', m.line(16, *y), m.answer(16, *y))
        for n in range(1, 4): y = [t, ['critical', 'hard rock', 3][:n]]; ask(g, f'16: {n} names', m.line(16, *y), m.answer(16, *y))
        x = [t, ['safe', 'alluvial', 2, '']*24999+['critical', 'hard rock', 5]]; two(16, lambda n: [t, (x[1]+[1])[:n]], 99_998, 99_999); two(16, lambda n: [t, (x[1]+[1])[:n]], 99_999, 10**5)
    # 17. Watersheds and years of 1, 2 and 3 and the last two numbers, each argument at both ends, and each cell.
    def of(entry, W=None, Y=None):
        arguments, years, sheds, *labels = base()[entry]; W = W or len(sheds); Y = years if Y is None else Y
        return [entry, Y, list(arguments), [(a, [[(v+(w % 7 and i % 3), 0) for v, _ in b[i % years]] for i in range(Y)] if years else []) for w in range(W) for a, b in [sheds[w % len(sheds)]]], *[(l*W)[:2*W] for l in labels]]
    def with_argument(entry, i, v, W=None, Y=None): x = of(entry, W, Y); x[2][i] = v; return x
    for entry, (arguments, Y, sheds, *labels) in base().items():
        for v, w in ((1, 2), (2, 3), (3, 4)): two(17, lambda W: of(entry, W), v, w)
        if Y:
            for v, w in ((1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (98, 99), (99, 100)):
                if entry not in (305, 311, 316): two(17, lambda y: of(entry, None, y), v, w)
                # Only the last five years are known, so each of them is needed for a trend.
                elif v > 4: two(17, lambda y: [entry, y, arguments, [(a, [[(None, 4)]*len(b[0])]*(w-5)+(b[:5]+b[5:]*(y-w+5))[:y-w+5]) for a, b in sheds], *labels], v, w)
                else:
                    for y in (v, w): x = of(entry, None, y); ask(g, f'{entry}: {y} years', m.line(17, *x), m.answer(17, *x))
        for c in places(sheds[:1]):
            w, y, i = c; low, high = m.CELLS[entry][0 if y is None else 1][i]
            for v in (low, low+1, high-1, high, *([-1, 0, 1] if low < 0 else [])): x = [entry, Y, arguments, replaced(sheds, *c, (v, 0)), *labels]; ask(g, f'{entry}: {v} at {c}', m.line(17, *x), m.answer(17, *x)); x = [entry, Y, arguments, replaced(sheds, 1, *c[1:], (v, 0)), *labels]; ask(g, f'{entry}: {v} at {c}', m.line(17, *x), m.answer(17, *x))
        for i, (good, _) in enumerate(ARGUMENTS[entry]):
            for v in {*good, *([good[0]+1, good[-1]-1] if not isinstance(good[0], tuple) else [])}:
                a = [*arguments[:i], *(v if isinstance(v, tuple) else (v,)), *arguments[i+(2 if isinstance(v, tuple) else 1):]]; x = [entry, Y, a, sheds, *labels]
                if m.answer(17, *x) != '11': ask(g, f'{entry}: argument {i} is {v}', m.line(17, *x), m.answer(17, *x))
        # One year each. For 313 all codes but the last ones are missing, as the most frequent value takes a step for each pair of known ones.
        many = [(a, b[:1]) for a, b in sheds[:2]]*50_000
        if entry == 313: many = [(k(BLANK, *a[1:]), b) for a, b in many[:-2]]+many[-2:]
        for W in (99_999, 100_000) if entry in (307, 298) else (100_000,): x = [entry, min(Y, 1), arguments, many[-W:], *[(l*50_000)[-2*W:] for l in labels]]; ask(g, f'{entry}: {W} watersheds', m.line(17, *x), m.answer(17, *x))
    # Arguments beside a figure that is just at them.
    lake = lambda area: [shed((area,), *yearly(6, 5, 4, 3, 2, 1))]; two(17, lambda v: [305, 6, (v, 1, C5), lake(1)], 0, 1); two(17, lambda v: [305, 6, (v, 1, C5), lake(T)], T-1, T)
    for i in range(3):
        cells = lambda v: (*[v if j == i else 5 for j in range(2)], v if i == 2 else 1, 0, 0, 0, 1); two(17, lambda v: [300, 0, [v if j == i else 7 for j in range(3)]+[0], [shed(cells(1))]], 0, 1); two(17, lambda v: [300, 0, [v if j == i else 7 for j in range(3)]+[0], [shed(cells(10**6))]], 10**6-1, 10**6)
    for i in range(4):
        for v in (0, A14-1): two(17, lambda x: [297, 1, [1, *[x if j == i else 7 for j in range(4)]], [shed((), (v,))]], v, v+1)
    two(17, lambda v: [304, 1, (1, v, 10**6, 1, 1), [shed((10**6,), (0, 1, 0))]], 0, 1); two(17, lambda v: [304, 1, (1, v, 10**6, 1, 1), [shed((10**6,), (0, 10**6, 0))]], 10**6-1, 10**6); two(17, lambda v: [304, 1, (1, 0, v, 1, 1), [shed((10**6,), (0, 1, 0))]], 1, 2); two(17, lambda v: [304, 1, (1, 0, v, 1, 1), [shed((10**6,), (0, 10**6-1, 0))]], 10**6-1, 10**6)
    two(17, lambda v: [304, 1, (1, 0, v, 1, 1), [shed((10**6,), (0, 0, 0))]], 0, 1, True)
    parts = lambda a, n: [shed((10,), *[(a, n)]*5)]
    two(17, lambda c: [316, 5, (1, C5, 1, c, 1000), parts(0, 5)], 0, 1, True); two(17, lambda c: [316, 6, (1, C5, 1, c, 1000), [shed((10,), *[(0, 60-i) for i in range(6)])]], 0, 1); two(17, lambda c: [316, 6, (1, C5, 1, c, 1000), [shed((10,), *[(999*(10-i), 1000*(10-i)) for i in range(6)])]], 999, 1000)
    two(17, lambda d: [316, 6, (1, C5, 1, 1, d), [shed((10,), *[(10-i, 2*(10-i)) for i in range(6)])]], 1, 2); two(17, lambda d: [316, 6, (1, C5, 1, 1, d), [shed((10,), *[(10-i, 1000*(10-i)) for i in range(6)])]], 999, 1000)
    for v, w in ((0, 1), (99, 100)): two(17, lambda x: [312, 1, (x, 0), [shed((), (0, v, 0))]], v, w); two(17, lambda x: [312, 1, (x, 1), [shed((), (0, w, 0))]], v, w); two(17, lambda x: [308, 1, (x, 0, 1, 0), [shed((), (v, 0, 7, 5, 1, 1, 1))]], v, w); two(17, lambda x: [308, 1, (x, 1, 1, 0), [shed((), (0, w, 7, 5, 1, 1, 1))]], v, w)
    apart = [shed((1, 1, 0, 0, 0, 0)), shed((T, 0, 1, 0, 0, 0))]
    for on, last in ((0, 832), (1, 693)): two(17, lambda v: [298, 0, (1, on, v, 1), apart], last, last+1); two(17, lambda v: [298, 0, (1, on, v, 1), [shed((1, 10**6, 1, 0, 0, 0)), shed((1, 10**6, 3, 0, 0, 0))]], 0, 1)
    for entry in (298, 306):
        for W in (2, 3): two(17, lambda w: with_argument(entry, 0, w, W), W-1, W)
        for W in (99_999, 100_000): x = with_argument(entry, 0, W, W, min(1, base()[entry][1])); ask(g, f'{entry}: the last of {W}', m.line(17, *x), m.answer(17, *x))
def chance(n=30000, seed=15):
    r = random.Random(seed); flag = lambda: r.randint(0, 1); crit = lambda: r.choice([0, C5, C5, 10**9, r.randint(0, 10**9)])
    texts = ['Alluvium', 'Hard-Rock', 'ALLUVIAL', 'safe', 'Semi_critical', ' critical', 'over  exploited', 'Not-Assessed', 'no data', '', 'other', 'not accessed ', 'SAFE\n', '\tno_data']
    def cell(low, high, miss):
        if r.random() < miss: return None, r.randint(1, 5)
        return r.choice([low, high]) if r.random() < .05 else r.randint(max(low, -9), min(high, 9)) if r.random() < .7 else r.randint(low, high), 0
    name = lambda miss: r.randint(1, 5) if r.random() < miss else r.choice(texts)
    for i in range(n):
        miss = r.choice([0, 0, .05, .2, .6])
        if r.random() < .3:
            c = r.choice([1, 1, 2]); how = r.randint(1, 7 if c == 1 else 4); size = r.randint(0, 9); steady = r.random() < .5; x = lambda j: (None, r.randint(1, 5)) if r.random() < miss else (r.choice([j, -j])*3+r.randint(0, 3), 0) if steady else cell(-A14, A14, 0)
            kind, a = 15, [c, how, flag(), r.choice([1, 100, 10**6]), crit(), size, [[[x(j), cell(0, A14, miss) if c == 2 else (1, 0)] for j in range(size)] for _ in range(r.randint(1, 3))]]
        elif r.random() < .1: kind, a = 16, [flag(), [name(miss) if flag() else ''.join(r.choice(' -_\nsafeSAFEcritical') for _ in range(r.randint(0, 6))) for _ in range(r.randint(1, 5))]]
        else:
            entry = r.choice(list(m.CELLS)); once, years = m.CELLS[entry]; W = r.randint(1, 4); Y = r.randint(1, 8) if years else 0; slope = r.choice([-3, -1, 0, 1, 3]); d = r.randint(1, 9)
            one = lambda ranges, y: [(max(low, min(high, 20+slope*y+r.randint(-1, 1))), 0) if slope and high > 100 and r.random() < .8-miss else cell(low, high, miss) for low, high in ranges]
            share = lambda: r.choice([0, 10**6, 300000, r.randint(0, 10**6)]); arguments = {307: lambda: (r.randint(1, 2), flag(), crit(), flag(), flag()), 305: lambda: (r.randint(0, 9), flag(), crit()), 311: lambda: (r.randint(1, 2), flag(), crit(), flag(), flag()), 316: lambda: (flag(), crit(), flag(), r.randint(0, d), d),
                308: lambda: (r.randint(0, 12), flag(), flag(), flag()), 306: lambda: (r.randint(1, W), flag(), flag(), r.randint(0, 12), flag(), r.randint(0, 2), crit()), 304: lambda: (flag(), share(), share(), r.randint(0, d), d), 300: lambda: (r.randint(0, 9), share(), r.randint(0, 30), flag()), 297: lambda: (flag(), *[r.choice([r.randint(0, 9), r.randint(0, 40), r.randint(0, A14)]) for _ in range(4)]), 312: lambda: (r.randint(0, 12), flag()), 313: lambda: (flag(), flag()), 298: lambda: (r.randint(1, W), flag(), r.choice([0, 1, 50, 100, 300]), flag())}[entry]()
            kind, a = 17, [entry, Y, arguments, [(one(once, 0), [one(years, y) for y in range(Y)]) for _ in range(W)], *([[name(miss/2) for _ in range(2*W)]] if entry == 311 else [])]
        line = m.line(kind, *a); ask('by chance', f'{kind} {i}', line, m.answer(kind, *a)); w = line.split()
        if r.random() < .15: j = r.randrange(1, len(w)); w[j] = r.choice(['M', '-1', '0', '1', '2', '5', '6', '7', str(A14+1), str(-A14-1), 'x', '1000001']); asked.append(('spoiled', f'{kind} {i}', ' '.join(w), ('form', None)))
def main(): rule(); alone(); names_first(); both_ends(); refusals(); ends(); chance(); e.compare('entries')
if __name__ == '__main__': main()
