def others():
    """What a condition more, a cap or a value that is read as another one would change, each at the place where it begins to matter."""
    g = 'one step further'; R = (TREND, 1, 0, [1]); T = lambda name, l, last: [value(g, f'{name}, {t}{", no trend" if c > last else ""}', 0 if c > last else t, R, [l if t > 0 else l[::-1]], crit=c) for t in (1, -1) for c in (last, last + 1)]
    # The last crit with a trend is below 18 (|S| - 1)^2 . 10^8 / V. The values of S and V are 4 and 5 . 4 . 15 = 300, and 28 and 9 . 8 . 23 - 4 . 3 . 13 = 1,500.
    T('a small crit', [1, 4, 2, 5, 3], 53_999_999); T('four equal of 9 years', [1, 2, 2, 2, 2, 4, 3, 5, 6], 874_799_999)
    # 11 years with S = 37 and V = 11 . 10 . 27 = 2,970: 18 . 36^2 . 10^8 / 2,970 = 785,454,545.45.
    T('11 years', [2, 1, 5, 3, 7, 4, 9, 8, 6, 11, 10], 785_454_545); value(g, 'the first year as low as the last', 1, R, [[*range(1, 12), 1]]); value(g, '70 rising years and 30 equal ones', 1, R, [[*range(70), *[69] * 30]]); value(g, '30 equal years and 70 falling ones', -1, R, [[70] * 30 + [*range(70, 0, -1)]])
    V = lambda name, v, a, op, up=0: one(g, name, v, lists=[(1, [5])], values=[[(5, a)]], figure=(VILLAGE, 1, 0, [1]), condition=(op, up, 1))
    V('an amount of 0 is known', 1, 0, 1); V('0 is not above 0', 0, 0, 3); V('0 is below 1', 1, 0, 4, 1); one(g, '0 and a blank differ', DIFFER, lists=[(1, [5])], values=[[(5, 0), (5, None)]], figure=(VILLAGE, 1, 0, [1]), condition=(1, 0, 1))
    value(g, 'a sum of 20,000 cells', 20_000 * A14, (TOTAL, 1, 0, list(range(1, 21))), [[A14] * 1000] * 20); value(g, 'the last of 1,001 columns', 7, (TOTAL, 1, 0, [1001]), [[1]] * 1000 + [[7]]); value(g, 'column 100 beside 1,001', 1, (TOTAL, 1, 0, [100]), [[1]] * 1000 + [[7]])
    value(g, 'the last of 300 columns of names', 2, (NAME, 1, 1, [300]), names=[['safe']] * 299 + [['critical']]); one(g, 'the last of 300 layers', 1, lists=[(1, [5])], values=[[(5, 1)]] * 299 + [[(5, 18)]], figure=(VILLAGE, 1, 0, [300]), condition=(3, 17, 1))
    ask(g, 'a year behind the hundredth in the first of two watersheds', m.line([[[0] * 100 + [5], [0] * 101]], [], None, [], [(TOTAL, 1, 0, [1])], [(1, [(1, 1, 5, 1)])]), answer([([(1, 1)], 1, 0), ([(0, 0)], 0, 0)], [(1, 0)]))
    one(g, '20,000 lines of lists', 1, lists=[(2, [1])] * 20_000 + [(1, [5])], values=[[(4, 1)] * 20_000 + [(5, 18)]], figure=(VILLAGE, 1, 0, [1]), condition=(3, 17, 1))
    for i in range(1, 6): value(g, f'column {i} of five', i, (MEAN, 1, 0, [i]), [[1], [2], [3], [4], [5]])
    W = 100_000; ask(g, 'the last of 100,000 watersheds holds', m.line([[[0]] * (W - 1) + [[1]]], [], None, [], [(MEAN, 1, 0, [1])], [(1, [(1, 1, 1, 1)])]), answer([([(0, 0)], 0, 0)] * (W - 1) + [([(1, 1)], 1, 0)], [(1, 0)]))
