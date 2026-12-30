"""The built program against answers by hand and against model.py: examples.py PROGRAM [COUNT [SEED]]. by_hand() has the examples of the two rules, long lists where one
value decides, both ends of each range, and two faults at once. Where a score by hand needs the gamma distribution it is that of the rule, or one worked out by a numerical
integration with floating-point numbers, which is no part of model.py."""
import pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; G = 10 ** 9; TOP = 10 ** 7
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def lists(windows, weights, days): return [*windows[0], len(windows) - 1, *(v for w in windows[1:] for v in w), len(weights), *weights, len(days), *(v for d in days for v in d)]
def rain(windows, weights, days, least=3, a=100, b=1, spread=0, flat=0): return [4, least, spread, flat, a, b, *lists(windows, weights, days)]
def area_of(windows, weights, days, least=3, a=100, b=1, short=0, fine=100): return [5, least, short, fine, a, b, *lists(windows, weights, days)]
def years(now, past): return [(len(past), len(past) + 1), *((i, i + 1) for i in range(len(past)))], [[i, *(v if isinstance(v, list) else [v])] for i, v in enumerate([*past, now])]
def one(now, past, weights=(1,), **more):
    """Each window has one day, with this rain. A list is the rain of the cells."""
    w, d = years(now, past); return rain(w, weights, d, **more)
def area(now, past, weights=(1, 1), **more): w, d = years(now, past); return area_of(w, weights, d, **more)
P = [10, 20, 30]; BOTH = [[v, v] for v in P]
def the_rules():
    """Items 4 to 9, 23 and 24 of rule_7.md, as far as they are for `gamma`, and 27 and 28 of rule_10.md with its refusal."""
    for x, dry, k in ((0, 1, -67), (TOP, 0, 475), (0, 0, -475), *((x, 0, k) for x, k in zip((5, 10, 20, 30, 60), (-246, -129, 14, 115, 324))), *((x, 1, k) for x, k in zip((5, 10, 20, 30, 60), (-66, -46, 43, 132, 332)))):
        yield f'{x} after {dry} dry years and 10 20 30', one(x, [0] * dry + P), [0, k, 0, 3 + dry, 3]
        if x < TOP: yield f'the same times 100, {x} {dry}', one(100 * x, [0] * dry + [100 * p for p in P]), [0, k, 0, 3 + dry, 3]
    yield 'three dry of six', one(0, [0, 0, 0, *P]), [0, 0, 0, 6, 3]
    for x, past, a in ((5, [0, 0, 0, 10, 20], [M, 3, 5, 2]), (5, [0, 10, 10, 10], [M, 4, 4, 3]), (0, [0, 10, 10, 10], [M, 4, 4, 3]), (0, [0, 10, 10], [M, 3, 3, 2]), (M, [M, 10, 20], [M, 1, 2, 2]), (5, [M, 10, 20], [M, 2, 2, 2]), (5, [*P, M], [M, 2, 3, 3])): yield f'{x} after {past}', one(x, past), [0, *a]
    yield 'no day at all', rain([(5, 6), (1, 2)], [1], []), [0, M, 1, 0, 0]; yield 'a past day that is not in the list', rain([(5, 6), (1, 3)], [1], [[1, 4], [5, 4]]), [0, M, 2, 0, 0]
    for now, more, a in (([20, 30], {}, [65, 0, 2, 14, 0, 115, 0]), ([20, 30], {'weights': (3, 1)}, [39, 0, 4, 14, 0, 115, 0]), ([5, 28], {}, [-74, 0, 2, -246, 0, 97, 0]), ([5, 28], {'fine': 1000}, [-75, 0, 2, -2459, 0, 967, 0]), ([20, M], {}, [14, 0, 1, 14, 0, M, 1]), ([20, M], {'short': 1}, [M, 2, 1, 14, 0, M, 1]), ([M, M], {}, [M, 1, 0, M, 1, M, 1])):
        yield f'cells {now}, {more}', area(now, BOTH, **more), [0, *a]
    yield 'none is without a score, and short says so', area([20, 30], BOTH, short=1), [0, 65, 0, 2, 14, 0, 115, 0]
    for name, past, why in (('a past year is missing', [M, 20, 30], 2), ('two wet years', [0, 20, 30], 3), ('all alike', [10, 10, 10], 4)): yield f'first cell: {name}', area([20, 30], [[p, q] for p, q in zip(past, P)]), [0, 115, 0, 1, M, why, 115, 0]
    yield 'fine 1,001', area([20, 30], BOTH, fine=1001), [19]
def more_of_each():
    """Long lists, where the last value decides or where equal ones count each for itself; and one that is known of many."""
    dry = [0] * 197
    for x, k in ((0, 217), (20, 248), (5, 217)): yield f'197 dry years, {x}', one(x, dry + P), [0, k, 0, 200, 3]; yield f'197 dry years behind, {x}', one(x, P + dry), [0, k, 0, 200, 3]
    yield 'one of 200 years more is wet', one(5, dry + [0, 10, 20]), [0, M, 3, 200, 2]; yield 'the last of 200 is another one', one(0, [10] * 199 + [20]), [0, -475, 0, 200, 200]; yield 'the first of 200 is another one', one(0, [20] + [10] * 199), [0, -475, 0, 200, 200]
    yield 'the last of 200 is missing', one(20, P * 66 + [20, M]), [0, M, 2, 199, 199]; yield 'one of 200 is there', one(20, [M] * 199 + [20]), [0, M, 2, 1, 1]; yield '200 alike', one(20, [10] * 200), [0, M, 4, 200, 200]; yield '199 alike and a dry one', one(20, [10] * 199 + [0]), [0, M, 4, 200, 199]
    yield '66 times 10 20 30', one(20, P * 66), [0, 14, 0, 198, 198]; yield 'the same and two dry years', one(20, P * 66 + [0, 0]), [0, 16, 0, 200, 198]; yield '100 dry and 99 wet', one(20, [0] * 100 + P * 33), [0, 77, 0, 199, 99]; yield '101 dry and 99 wet', one(0, [0] * 101 + P * 33), [0, 1, 0, 200, 99]
    yield 'equal wet years', one(20, [10, 10, 30]), [0, 53, 0, 3, 3]; yield 'equal wet years, 10', one(10, [10, 10, 30]), [0, -71, 0, 3, 3]; yield 'equal wet years and a dry one', one(0, [0, 10, 10, 20]), [0, -67, 0, 4, 3]; yield 'two wet years', one(20, [10, 30], least=2), [0, 18, 0, 2, 2]
    for x, k in ((9700, -185), (10_000, 1), (10_300, 182)): yield f'a shape of 3,749, {x}', one(x, [9800, 10_000, 10_200]), [0, k, 0, 3, 3]
    for x, k in ((1, -38), (100, 242), (1000, 475)): yield f'a shape of a third, {x}', one(x, [1] * 99 + [1000]), [0, k, 0, 100, 100]
    # Windows of many days: 10, 20, 30 and 20 days with 1 each. And one of 366 days whose last day alone has rain, or is missing.
    days = [[d, 1] for d in range(100)]; w = [(80, 100), (0, 10), (10, 30), (30, 60)]; yield 'long windows', rain(w, [1], days), [0, 14, 0, 3, 3]; yield 'the last day is missing', rain(w, [1], days[:-1]), [0, M, 1, 3, 3]; yield 'a day in between is missing', rain(w, [1], days[:20] + days[21:]), [0, M, 2, 2, 2]; yield 'the last past day is M', rain(w, [1], days[:59] + [[59, M]] + days[60:]), [0, M, 2, 2, 2]
    d = [[i, 0] for i in range(365)] + [[365, 20]] + [[366 + i, p] for i, p in enumerate(P)]; yield '366 days, the last with rain', rain([(0, 366), (366, 367), (367, 368), (368, 369)], [1], d), [0, 14, 0, 3, 3]; yield 'a day of the window and of a past one', rain([(366, 368), (365, 367), (366, 368), (367, 369)], [1], d), [0, -71, 0, 3, 3]
    # Many cells. Their rains are added with weights, or each has its own score.
    n = 1000; zeros = [0] * (n - 1); yield 'the last of 1,000 cells has the rain', one(zeros + [20], [zeros + [p] for p in P], weights=[G] * n), [0, 14, 0, 3, 3]; yield 'the last of 1,000 cells is missing', one(zeros + [M], [zeros + [p] for p in P], weights=[1] * n), [0, M, 1, 3, 3]
    yield 'weights 1 and 9 with 11 and 1', one([11, 1], [[1, 1], [2, 2], [3, 3]], weights=(1, 9)), [0, 14, 0, 3, 3]; yield 'weights that the past needs', one([2, 1], [[1, 0], [0, 1], [6, 0]], weights=(5, 10)), [0, 66, 0, 3, 3]
    n = 40; same = [[p] * n for p in P]; yield '40 cells, the last has 115', area([20] * (n - 1) + [30], same, weights=[1] * (n - 1) + [39]), [0, 65, 0, 78, *[14, 0] * (n - 1), 115, 0]; yield 'one cell of 40 is known', area([M] * (n - 1) + [30], same, weights=range(1, n + 1)), [0, 115, 0, 40, *[M, 1] * (n - 1), 115, 0]
    yield 'the last cell of 40 is not known', area([30] * (n - 1) + [M], same, weights=[2] * n, short=1), [0, M, 2, 78, *[115, 0] * (n - 1), M, 1]; yield 'cells alike', area([20] * 3, [[p] * 3 for p in P], weights=(7, 7, 7)), [0, 14, 0, 21, *[14, 0] * 3]
    yield 'one cell', area([20], [[p] for p in P], weights=(G,)), [0, 14, 0, G, 14, 0]; yield 'cells with different reasons', area([20, M, 20, 20, 20], [[10, 10, M, 0, 7], [20, 20, 20, 20, 7], [30, 30, 30, 30, 7]], weights=(1,) * 5), [0, 14, 0, 1, 14, 0, M, 1, M, 2, M, 3, M, 4]
    # Large weights, fine scales and many years in an area. No cell counts less for its weight, and none is asked for another number of years or scale than it would be alone.
    yield 'weights 3,000,000 and 1,000,000', area([20, 30], BOTH, weights=(3_000_000, 1_000_000)), [0, 39, 0, 4_000_000, 14, 0, 115, 0]; yield 'weights 5,000 and 15,000', area([20, 30], BOTH, weights=(5_000, 15_000)), [0, 90, 0, 20_000, 14, 0, 115, 0]
    # The same in a score of several cells: the totals are 10, 20 and 30 times one number only with the weights as they are.
    for name, w, past in (('3,000,000 and 1,000,000', (3_000_000, 1_000_000), [[3, 1], [2, 14], [10, 0]]), ('5,000 and 15,000', (5_000, 15_000), [[1, 3], [14, 2], [0, 10]])): yield f'one score, weights {name}', one([5, 5], past, weights=w), [0, 14, 0, 3, 3]
    yield 'a cell of 200 years, three of them wet', area([20], [[p] for p in dry + P], weights=(1,)), [0, 248, 0, 1, 248, 0]
    for short, a in ((0, [14, 0]), (1, [M, 2])): yield f'a missing cell with fine 1,000, short {short}', area([20, M], BOTH, fine=1000, short=short), [0, *a, 1, 144, 0, M, 1]; yield f'a cell with years alike, short {short}', area([20, 20], [[p, 7] for p in P], short=short), [0, *a, 1, 14, 0, M, 4]
    for fine, k in ((500, 72), (37, 5)): yield f'fine {fine}', area([20], [[p] for p in P], weights=(1,), fine=fine), [0, 14, 0, 1, k, 0]
    # A shape above 10,001: 10^6 and 10^6 + 1. Such a cell leaves the area without a mean, also beside others and with either `short`.
    near = [10 ** 6, 10 ** 6, 10 ** 6 + 1]; yield 'a shape of 10^12', one(10 ** 6, near), [0, M, 5, 3, 3]; yield 'the same in a dry window', one(0, [0, *near]), [0, -67, 0, 4, 3]
    for short in (0, 1): yield f'a cell without bounds, short {short}', area([20, 10 ** 6, M], [[p, q, p] for p, q in zip(P, near)], weights=(1, 2, 4), short=short), [0, M, 3, 1, 14, 0, M, 5, M, 1]
    yield 'only a cell without bounds', area([10 ** 6], [[q] for q in near], weights=(1,)), [0, M, 3, 0, M, 5]
def longest():
    """The largest numbers of cells, of past windows and of days."""
    n = 1000; yield 'the last of 1,000 cells has 115', area([M] * (n - 1) + [30], [[p] * n for p in P], weights=range(1, n + 1)), [0, 115, 0, n, *[M, 1] * (n - 1), 115, 0]
    yield '1,000 cells and 200 past windows', area_of([(3, 4)] + [(0, 1)] * 200, [1] * n, []), [0, M, 1, 0, *[M, 1] * n]
    for kind, make, a in (('a score', rain, [0, M, 3, 1, 0]), ('an area', area_of, [0, M, 1, 0, M, 3])): yield f'84,005 days, {kind}', make([(84_004, 84_005), (0, 1)], [1], [[i, 0] for i in range(84_005)]), a
def scales():
    """The scale is asked for once, and halves go up. Without rain the score needs no gamma distribution: z is -4.753424, -0.674490 or 0."""
    dry = [0, *P]; half = [0, 0, 0, *P]
    for past, a, b, k in ((dry, 1, 1, -1), (dry, 2, 1, -1), (dry, 1000, 1, -674), (dry, G, 10 ** 6, -674), (dry, 1, G, 0), (dry, 100, 3, -22), (P, 1, 1, -5), (P, 1000, 1, -4753), (P, 10, 1, -48), (P, 1, 2, -2), (P, 7, 11, -3), (half, 1000, 1, 0), (half, 1, G, 0), (half, 1, 1, 0), (half, G, 10 ** 6, 0)): yield f'{a} / {b} after {past}', one(0, past, a=a, b=b), [0, k, 0, len(past), 3]
    yield 'the upper cut in thousandths', one(TOP, P, a=1000), [0, 4753, 0, 3, 3]; yield 'the least of 2 is met', one(0, [0, 10, 20], least=2), [0, -43, 0, 3, 2]
    # Scores -475 and 0, or -67 and 0. Their means with other scales: -237.5, a half of 1, and a third.
    cells = [[p, 0 if i < 3 else p] for i, p in enumerate([10, 20, 30, 10, 20, 30])]; yield 'a half of a hundredth', area([0, 0], cells), [0, -237, 0, 2, -475, 0, 0, 0]; yield 'a half of one', area([0, 0], cells, a=20, b=95), [0, 0, 0, 2, -475, 0, 0, 0]; yield 'a third', area([0, 0], cells, weights=(1, 2)), [0, -158, 0, 3, -475, 0, 0, 0]
    yield 'fine 1', area([0, 0], cells, fine=1), [0, -250, 0, 2, -5, 0, 0, 0]; yield 'fine 1 and b 3', area([0, 0], cells, fine=1, b=3), [0, -83, 0, 2, -5, 0, 0, 0]; yield 'a below b', area([0, 0], cells, a=1), [0, -2, 0, 2, -475, 0, 0, 0]; yield 'the largest weights', area([0, 0], cells, weights=(G, G), a=G, b=10 ** 6), [0, -2375, 0, 2 * G, -475, 0, 0, 0]
TIES = [([0, *P], 0, 735072257, 991597406), ([0, *P], -1, 521649784, 234564955), ([0, 10, 20, 30, 40], 0, 402696731, 677836239), ([0, 10, 20, 30, 40], -1, 402696731, 225945413), ([0, 0, *P], 0, 486891032, 246704865), ([0, 0, *P], -1, 486891032, 82234955)]
def beside_ties():
    """In a dry window H is the share of dry years. For 1/4, 1/5 and 2/5 a fraction b / a was looked for whose edge at k has N(e) within 10^-18 of H. With one more or one less for b it is 10^-10 away
    or more, so there has to be an index: k when N(e) is below H, and k - 1 when it is above."""
    for past, k, a, b in TIES: yield f'b = {b + 1}', one(0, past, a=a, b=b + 1), [0, k, 0, len(past), len(past) - past.count(0)]; yield f'b = {b - 1}', one(0, past, a=a, b=b - 1), [0, k - 1, 0, len(past), len(past) - past.count(0)]
def ties():
    """There the rule allows reason 5, and an index too. The bounds do not decide."""
    for past, k, a, b in TIES: assert abs(model.normal(model.F((2 * k - 1) * b, 2 * a)) - model.D(past.count(0)) / len(past)) < model.D('1e-18'); yield f'the edge of {k} with b = {b}', one(0, past, a=a, b=b), [0, M, 5, len(past), len(past) - past.count(0)]
NAMES = dict(Size=11, Window=12, Day=13, Rain=14, Weight=17, Least=18, Scale=19)
def limits():
    """Both ends of each range, for a score and for an area; then each two faults at once."""
    base = dict(windows=[(3, 4), (0, 1), (1, 2), (2, 3)], weights=[1], days=[[0, 10], [1, 20], [2, 30], [3, 20]]); d = base['days']; ok = {4: [0, 14, 0, 3, 3], 5: [0, 14, 0, 1, 14, 0]}
    for make, kind in ((rain, 4), (area_of, 5)):
        ask = lambda **more: make(**{**base, **more}); good = ok[kind]; tail = lambda a: a if kind == 4 else [0, a[1], a[2] if a[2] in (0, 1) else 1, 1 if a[2] == 0 else 0, a[1], a[2]]
        yield f'{kind}: as it is', ask(), good
        for name, more, a in (
            ('no cell', dict(weights=[], days=[[i] for i in range(4)]), 11), ('no cell and no day', dict(weights=[], days=[]), 11), ('no past window', dict(windows=[(3, 4)]), 11), ('201 past windows', dict(windows=[(3, 4)] + [(0, 1)] * 201), 11), ('201 past windows and no day', dict(windows=[(3, 4)] + [(0, 1)] * 201, days=[]), 11), ('1,001 cells and no day', dict(weights=[1] * 1001, days=[]), 11),
            ('84,006 days', dict(days=[[i, 1] for i in range(84_006)]), 11), ('an empty window', dict(windows=[(3, 3), *base['windows'][1:]]), 12), ('a window backwards', dict(windows=[(3, 2), *base['windows'][1:]]), 12), ('367 days', dict(windows=[(3, 370), *base['windows'][1:]]), 12), ('from -1', dict(windows=[(-1, 1), *base['windows'][1:]]), 12), ('to 84,006', dict(windows=[(84_005, 84_006), *base['windows'][1:]]), 12),
            ('an empty past window', dict(windows=[*base['windows'], (3, 3)]), 12), ('a past window of 367 days', dict(windows=[*base['windows'], (3, 370)]), 12), ('a past window from -1', dict(windows=[*base['windows'], (-1, 3)]), 12), ('a past window to 84,006', dict(windows=[*base['windows'], (84_000, 84_006)], days=[]), 12), ('the first past window is bad', dict(windows=[(3, 4), (2, 2), (1, 2), (2, 3)]), 12),
            ('a day twice', dict(days=[*d, [3, 20]]), 13), ('a day below the one before', dict(days=[*d, [2, 20]]), 13), ('day -1', dict(days=[[-1, 0], *d]), 13), ('day 84,005', dict(days=[*d, [84_005, 0]]), 13), ('day 84,004', dict(days=[*d, [84_004, 0]]), 0), ('rain above 10^7', dict(days=[*d, [9, TOP + 1]]), 14), ('rain of 10^7', dict(days=[*d, [9, TOP]]), 0), ('rain of -1', dict(days=[*d, [9, -1]]), 14), ('M on another day', dict(days=[*d, [9, M]]), 0),
            ('rain in the first day', dict(days=[[0, TOP + 1], *d[1:]]), 14), ('(M, -1)', dict(weights=[1, 0], days=[[0, M, -1]]), 14), ('weight 0', dict(weights=[0]), 17), ('weight 10^9 + 1', dict(weights=[G + 1]), 17), ('weight 0 and no day', dict(weights=[0], days=[]), 17), ('the last weight is 0', dict(weights=[1, 1, 0], days=[]), 17), ('least 1', dict(least=1), 18), ('least 201', dict(least=201), 18), ('a = 0', dict(a=0), 19), ('b = 0', dict(b=0), 19), ('a = 1,001', dict(a=1001), 19), ('a = 1,000', dict(a=1000), None), ('b = 10^9 + 1', dict(b=G + 1), 19),
            ('a = 10^9 + 1', dict(a=G + 1, b=10 ** 7), 19), ('a = -1', dict(a=-1), 19), ('b = -1', dict(b=-1), 19), ('least 200', dict(least=200), [0, M, 3, 3, 3]), ('no day', dict(days=[]), [0, M, 1, 0, 0]), ('least 4', dict(least=4), [0, M, 3, 3, 3])):
            if a is not None: yield f'{kind}: {name}', ask(**more), good if a == 0 else tail(a) if isinstance(a, list) else [a]
        yield f'{kind}: a window of 366 days at the end', ask(windows=[(83_639, 84_005), *base['windows'][1:]]), tail([0, M, 1, 3, 3]); yield f'{kind}: 200 past windows', ask(windows=[(3, 4), *base['windows'][1:] * 66, (0, 1), (1, 2)], days=[]), tail([0, M, 1, 0, 0])
        yield f'{kind}: 1,000 cells and no day', ask(weights=[1] * 1000, days=[]), [0, M, 1, 0, 0] if kind == 4 else [0, M, 1, 0, *[M, 1] * 1000]
        faults = [('Size', dict(windows=[(3, 4)] + [(0, 1)] * 201)), ('Window', dict(windows=[(3, 3), (0, 1)])), ('Day', 0), ('Rain', 0), ('Weight', dict(weights=[0])), ('Least', dict(least=1)), ('Scale', dict(b=0))]
        for i, (x, m) in enumerate(faults):
            for y, n in faults[i + 1:]:
                more = {**(n or {}), **(m or {})}
                if (x, y) == ('Size', 'Window'): more = dict(windows=[(3, 3)] + [(0, 1)] * 201)
                extra = [[9, -1]] if 'Rain' in (x, y) else []; more['days'] = ([d[1], d[0]] if 'Day' in (x, y) else d[:]) + extra; yield f'{kind}: {x} and {y}', ask(**more), [NAMES[x]]
    for fine, a in ((0, [19]), (1001, [19]), (-1, [19]), (1000, [0, 14, 0, 1, 144, 0]), (1, [0, 0, 0, 1, 0, 0])): yield f'fine {fine}', area_of(**base, fine=fine), a
    yield 'fine 0 and weight 0', area_of(**{**base, 'weights': [0]}, fine=0), [17]; yield 'fine 0 and least 1', area_of(**base, fine=0, least=1), [18]; yield 'fine 0 and no cell', area_of(**{**base, 'weights': [], 'days': []}, fine=0), [11]
    for s in (0, 1):
        for f in (0, 1): yield f'spread {s} and flat {f} have no effect', one(20, P, spread=s, flat=f), [0, 14, 0, 3, 3]; yield f'spread {s} and flat {f}, all alike', one(20, [20] * 3, spread=s, flat=f), [0, M, 4, 3, 3]
def no_questions():
    """Lines that say no question: another kind, a word too few or too many, M where there has to be a number."""
    for q in (one(20, P), area([20, 30], BOTH)):
        for k in (0, 1, 2, 3, 6, 4 if q[0] == 5 else 5, -4, M): yield f'{q[0]} as {k}', [k, *q[1:]], [19] if k == 5 else [2]   # with 5 in front `flat` is `fine`
        for n in range(len(q)): yield f'{n} words of {q[0]}', q[:n], [2]
        yield f'a word more, {q[0]}', q + [1], [2]; yield f'M more, {q[0]}', q + [M], [2]
        values = [len(q) - 1 - i * 2 for i in range(4)] if q[0] == 4 else [len(q) - 1 - i * 3 - j for i in range(4) for j in (0, 1)]
        for i in range(1, len(q)):
            if i not in values: yield f'M at {i} of {q[0]}', q[:i] + [M] + q[i + 1:], [2]
        for i in ((2, 3) if q[0] == 4 else (2,)):
            for v in (2, -1): yield f'{v} at {i} of {q[0]}', q[:i] + [v] + q[i + 1:], [2]
        for i in (8, 15 if q[0] == 4 else 15):
            for v in (-1, 0, 99, 10 ** 30): yield f'{v} at {i} of {q[0]}', q[:i] + [v] + q[i + 1:], [2]
def by_hand(): return [x for part in (the_rules, more_of_each, scales, beside_ties, limits, no_questions, longest) for x in part()]
def shapes(r):
    """Shapes of all sizes, which model.py answers: spread by many powers of ten, and near to each other."""
    for n in (2, 3, 5, 12, 40, 200):
        for name, f in (('wide', lambda: int(10 ** r.uniform(0, 7))), ('one large', lambda: r.choice((1,) * 9 + (TOP,))), ('even', lambda: r.randint(0, 300_000)), ('dry', lambda: max(0, r.randint(-900, 300))), ('near', lambda: 10 ** 6 + r.randint(-9000, 9000)), ('nearer', lambda: 10 ** 6 + r.randint(-14_500, 14_500)), ('nearest', lambda: TOP - r.randint(0, 3))):
            for _ in range(3): past = [f() for _ in range(n)]; yield f'{name}, {n} years', one(r.choice((f(), past[0], sum(past) // n)), past, least=2, a=r.choice((100, 100, 1000, 7)), b=1)
    # The smallest shape for windows of one day and one cell, 0.114, and a smaller one, 0.083. The smallest that the ranges allow, 0.0491, is in long_lines.py.
    big = [[0, TOP], [1, 1]]; w = [(0, 1)] + [(1, 2)] * 199 + [(0, 1)]
    for x in ((0, 1), (1, 2)): yield f'the smallest shape of one day, {x}', rain([x, *w[1:]], [G], big)
    days = [[i, *[TOP] * 5] for i in range(366)] + [[400, 1, 0, 0, 0, 0]]; yield 'a small shape', rain([(400, 401), *[(400, 401)] * 199, (0, 366)], [G] * 5, days)
def chance(r, n):
    few = lambda *l: r.choice(l)
    for i in range(n):
        y = few(1, 2, 3, 4, 5, 9, 30, 44); m = few(1, 1, 1, 2, 5); top = few(1, 2, 30, 300, 300_000, TOP); lost = few(0, 0, 0, 0, .02, .2); dry = few(0, 0, .2, .6); long = few(1, 1, 2, 7)
        v = lambda: M if r.random() < lost else 0 if r.random() < dry else r.randint(0, top); days = [[d, *(v() for _ in range(m))] for d in range(long * (y + 1)) if r.random() > few(0, 0, 0, .01)]; w = [(j * long, (j + 1) * long) for j in range(y + 1)]; r.shuffle(w)
        a, b = few((100, 1), (100, 1), (1000, 1), (1, 1), (7, 3), (3, 100), (G, 10 ** 6)); weights = [few(1, 1, r.randint(1, 9), r.randint(1, G)) for _ in range(m)]; more = dict(least=few(2, 3, 3, 3, 20), a=a, b=b)
        q = rain(w, weights, days, spread=few(0, 1), flat=few(0, 1), **more) if r.random() < .5 else area_of(w, weights, days, short=few(0, 1), fine=few(100, 100, 1000, 1, 37), **more)
        if r.random() < .1: j = r.randrange(min(len(q), 24)); q[j] = few(M, 0, 1, 2, 3, 4, 5, -1, 201, G, G + 1, (q[j] or 0) + 1, (q[j] or 0) - 1)
        yield f'by chance, {i}', q
def everything(n=1_000, seed=1):
    """Name, question and answer. The first ones are by hand."""
    r = random.Random(seed); return by_hand() + [*ties()] + [(name, q, model.rain_scores(q)) for name, q in [*shapes(r), *chance(r, n)]]
def answers(run, lines, seconds=600):
    with tempfile.TemporaryDirectory(prefix='rain-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for q in lines)); subprocess.run([run, a, b], check=True, capture_output=True, timeout=seconds); return b.read_text().split('\n')[:-1]
def check(run, n=1_000, seed=1):
    hand = by_hand(); wrong = [(name, q, a, model.rain_scores(q)) for name, q, a in hand if model.rain_scores(q) != a]
    for name, q, a, b in wrong[:5]: print(f'model.py is not as by hand: {name}: {text(q)[:120]}: {text(b)[:80]} and not {text(a)[:80]}')
    every = [(name, text(q), text(a)) for name, q, a in everything(n, seed)]; s = text(one(20, P)).split()
    every += [('blanks and zeros', '  ' + '\t'.join('00' + x for x in s) + ' ', '0 14 0 3 3')] + [(f'{x} at {i}', ' '.join(s[:i] + [x] + s[i + 1:]), '2') for x in ('x', '1.0', '+1', '-', 'm', 'NaN') for i in (0, 1, 6, 8, len(s) - 1)]
    got = answers(run, [q for _, q, _ in every])
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[2] != g]
    for (name, q, w), v in bad[:10]: print(f'WRONG {name}: {q[:160]}\n  {v[:80]} and not {w[:80]}')
    count = {}
    for (_, q, _), g in zip(every, got): g = g.split(); k = 'refused or no question' if len(g) == 1 else ('score' if q.split()[0].lstrip('0') == '4' else 'area') + ' with reason ' + g[2]; count[k] = count.get(k, 0) + 1
    print(f'examples: {len(hand)} by hand, {len(every) - len(hand)} more; ' + ', '.join(f'{v} {k}' for k, v in sorted(count.items())) + f'; the nearest edge {model.nearest_edge[0]:.1e} from H; {len(bad) + len(wrong)} wrong'); return len(bad) + len(wrong)
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
