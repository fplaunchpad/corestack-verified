import sys,pathlib,difflib
p=pathlib.Path(sys.argv[1])/'native/image_chains/examples.py'; a=p.read_text()
new='''def many_and_few():
    """Mistakes that show only with many images, sensors or maps, with few known ones, with several images at one time, or with two parts of a rule at once. Each answer is
    worked out beside it, and none is that of model.py."""
    global group; group = 'many and few'; one_ = lambda x: (x,) * 4
    # One index of eleven is there.
    v('one known of eleven', ask(MIDDLE, (3, 1), *[(M, 1)] * 10), 0, 500_000, 0, 11, 1); v('one known of eleven, mean', ask(AVERAGE, (3, 1), *[(M, 1)] * 10), 0, 500_000, 0, 11, 1)
    # 2^53 + 1 is no number of 64 bits. (2^53 + 1) / 10^9 10^5 - 900,719,925,474 = 0.0993, and q is 993 / 10^4.
    v('2^53 + 1', ask(MIDDLE, (2 ** 53 + 1, 993), sensors=[sensor(p=[forth(1, 0, G), forth(10 ** 5, -900_719_925_474, 1)], q=[UNIT4])]), 0, 0, 0, 1, 1)
    v('the line of sensor 8', ask(MIDDLE, (3, 2, 0, 8), sensors=[PLAIN] * 7 + [sensor(q=[forth(1, 0, 2)])]), 0, 500_000, 0, 1, 1)
    # 1/2 and 0 at one time, by two sensors.
    v('two sensors at one time', ask(MIDDLE, (3, 1, 0, 1), (1, 1, 0, 2), sensors=[PLAIN] * 2), 0, 250_000, 0, 2, 2)
    # 33 indices are 0 and 33 are 1/2: the two in the middle are 0 and 1/2. tanh(1/4) / 2 = 0.1224593.
    l = [(1, 1), (3, 1)] * 33; v('the median of 66', ask(MIDDLE, *l), 0, 250_000, 0, 66, 66); v('kernel of 66', ask(KERNEL, *l), 0, 122_459, 0, 66, 66)
    v('the third line of q', ask(MIDDLE, (3, 2), sensors=[sensor(q=[forth(1, 0, 1), forth(1, 0, 1), forth(1, 0, 2)])]), 0, 500_000, 0, 1, 1)
    v('the third line of p', ask(MIDDLE, (6, 1), sensors=[sensor(p=[forth(1, 0, 1), forth(1, 0, 1), forth(1, 0, 2)])]), 0, 500_000, 0, 1, 1)
    # Day 1 of a clock that is 345 minutes ahead begins 345 minutes before day 1 in UTC, and ends 345 minutes before day 2.
    t = DAY - 345 * 60_000; v('a zone of 345 minutes', ask(MIDDLE, (1, 1, t - 1), (3, 1, t), (1, 1, t + DAY), w=one(1, 2), zone=345), 0, 500_000, 0, 1, 1)
    # P = (9 + 4) / 5 and Q = 4 / 4: (8/5) / (18/5) = 4/9.
    v('five images, q is missing in one', ask(MEANS, (9, M), *[(1, 1)] * 4), 0, 444_444, 0, 5, 5, 4)
    # Two of the eight days: 80 2 / 8. All eight days of the window are there, and that is less than nine.
    c('a window inside an image', cell((0, 8, one_(80)), w=one(2, 4), days=1, mean=0), 0, 20, 0, 1, 2); c('least above the days of the window', cell((0, 8, one_(80)), w=one(0, 8), days=1, least=9), 0, M, 3, 1, 8)
    # Window 20 begins on day 17,348 + 7,280, and 1 July 2037 is day 17,348 + 7,305: so it begins on 6 June 2037.
    d('window 20', dated((1,), [(2037, (8,)), (2030, (6,))], [(A0 + 7281, (5,))]), *told((2037,), [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, 1, 1, 10 ** 6, 1), (0, 0, 0, 0, 0))))
    d('map 65', dated((1,), [*((y, (6,)) for y in range(2100, 2164)), (2017, (8,))], [(A0, (5,))]), *told((2017,), [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, 0, 0, 0, 0),) * 64 + ((0, 1, 1, 10 ** 6, 1),)))
    d('two images of one day', dated((3, 1), [(2017, (8, 8))], [(A0, (10, 20)), (A0, (20, 20))]), *told((2017,) * 2, [(13, 0, 2, 4, 10 ** 6), (20, 0, 2, 4, 10 ** 6)], heads=((0, 2, 4, 10 ** 6, 4),)))
    d('a class that is missing is not 0', dated((3, 1), [(2017, (None, 8))], [(A0, (10, 20))], lists=((0, 8),)), *told((2017,), [(20, 0, 1, 1, 10 ** 6)], heads=((3, 1, 1, 250_000, 1),)))
    # 1 January 2003 is day 12,053: 33 years with 8 leap days, 33 365 + 8.
    d('a window from 1 January', dated((1,), [(2002, (6,)), (2003, (8,))], [(12_053, (5,))], A=12_053), *told((2003,), [(5, 0, 1, 1, 10 ** 6)], W=1, n=1, heads=((0, 0, 0, 0, 0), (0, 1, 1, 10 ** 6, 1))))

'''
k='def by_chance(count, seed):'; assert a.count(k)==1; b=a.replace(k,new+k); q='refusals(); by_chance(count, seed)'; assert b.count(q)==1; b=b.replace(q,'refusals(); many_and_few(); by_chance(count, seed)')
sys.stdout.writelines(difflib.unified_diff(a.splitlines(1),b.splitlines(1),'a/native/image_chains/examples.py','b/native/image_chains/examples.py'))
