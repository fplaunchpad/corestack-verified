"""Every worked example of rule_1.md, section 10, and the numbers in its text that can be
worked out from it. Prints which agree."""
from zones import *

good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name
          + ('' if ok else f': program {got}, rule {expected}'))


def nano(*values):
    return tuple(int(Fraction(v) * 10**9) for v in values)


# the table of section 2
for y, kx, ky in (('0', 111319491, 110574276), ('13.5', 108263475, 110634813),
                  ('-13.5', 108263475, 110634813), ('28.6', 97811668, 110829194),
                  ('60', 55800002, 111412287)):
    check_that(f'scales at {y}', scales(Fraction(y)), (kx, ky))

GRID = ('78', '13.5', '0.0001', '0.0001')
ROWS = [1_200_000, 1_200_001, 1_200_002]


def run(maps, inside=None, **changed):
    inside = inside or [[True] * len(maps[0][0]) for _ in maps[0]]
    return from_maps(maps, GRID, inside, ROWS[:len(maps[0])], **changed)['bodies']


def pixels(*args, **changed):
    return [b['pixels'] for b in run(*args, **changed)]


one = [[2, 6, 6, 8], [6, 3, 6, 6], [6, 6, 6, 4]]
b = run([one])
check_that('1', [(x['pixels'], x['area'], x['centre']) for x in b],
           [([(0, 0), (1, 1)], 2_400_001, nano('78.0001', '13.4999')),
            ([(2, 3)], 1_200_002, nano('78.00035', '13.49975'))])
check_that('2', pixels([one], join=4), [[(0, 0)], [(1, 1)], [(2, 3)]])
check_that('3', pixels([one], least=2), [[(0, 0), (1, 1)]])
three = [[[2, 6, 6, 6]], [[6, 6, 6, 6]], [[6, 6, 6, 4]]]
check_that('4', pixels(three), [[(0, 0)], [(0, 3)]])
check_that('5', pixels(three, years='but_last'), [[(0, 0)]])
two = [[[2, 2]], [[0, 6]]]
check_that('6', [(x['pixels'], x['area']) for x in run(two)], [([(0, 0), (0, 1)], 2_400_000)])
check_that('7', pixels(two, gap='strict'), [[(0, 1)]])
check_that('8', pixels([[[2, 2, 2]]], [[True, False, True]]), [[(0, 0)], [(0, 2)]])
check_that('9', run([[[1, 5, 6, 13]]]), [])


def ring(*corners):
    return [(Fraction(x), Fraction(y)) for x, y in corners]


def box(x1, y1, x2, y2):
    return ring((x1, y1), (x2, y1), (x2, y2), (x1, y2))


Q = box('78', '13', '78.002', '13.001')
for name, parts, centre, area in (
        ('10', [[Q]], ('78.001', '13.0005'), 240_033_954),
        ('10 turned round', [[Q[::-1]]], ('78.001', '13.0005'), 240_033_954),
        ('10 closed', [[Q + Q[:1]]], ('78.001', '13.0005'), 240_033_954),
        ('11', [[Q, box('78.0002', '13.0002', '78.0006', '13.0006')]],
         ('78.001052174', '13.000508696'), 220_831_230),
        ('12', [[Q], [box('78.004', '13', '78.005', '13.001')]],
         ('78.002166667', '13.0005'), 360_050_931),
        ('13', [[ring(('78', '13'), ('78.001', '13'), ('78', '13.001'))]],
         ('78.000333333', '13.000333333'), 60_008_528),
        ('16', [[ring(('78', '13'), ('78.002', '13.001'), ('78.002', '13'), ('78', '13.0005'))]],
         ('78.002', '13.0005'), 60_008_489)):
    try:
        got = outline(parts)
    except Refused as e:
        got = str(e)
    check_that(name, got, (nano(*centre), area))
check_that('14', watershed([[ring(('78', '13'), ('78.001', '13'), ('78.002', '13'))]]),
           {'refused': 'no area'})
check_that('15', watershed([[ring(('78', '13'), ('78.001', '13.001'), ('78.001', '13'),
                                  ('78', '13.001'))]]), {'refused': 'no area'})
for number, text, area in (('17', '0.5222651771', 52_226_518), ('18', '0.000000005', 1),
                           ('18', '0.000000004', 77), ('19', 'N/A', 77), ('19', '', 77),
                           ('19', '0', 77), ('19', '-1', 77)):
    check_that(f'{number} {text!r}', area_for_zone(text, 77, 'stored'), area)

for number, area, none, second, whole_, over in (
        (20, 1, (3595, 0), (3591, 0), (4000, 1), False),
        (21, 970_000, (26087, 21), (26079, 21), (26000, 21), False),
        (22, 10_000_000, (143551, 647), (143983, 651), (144000, 651), False),
        (23, 19_317_544, (244868, 1884), (245365, 1891), (245000, 1886), False),
        (24, 19_340_929, (245273, 1890), (244856, 1884), (245000, 1886), False),
        (25, 20_000_000, (256826, 2072), (256866, 2073), (257000, 2075), False),
        (26, 100_000_000, (506831, 8070), (507000, 8075), (507000, 8075), False),
        (27, 5_000_000_000, (1047823, 34493), (1048000, 34504), (1048000, 34504), False),
        (28, 61_400_000_000, (1398811, 61471), (1399000, 61487), (1399000, 61487), False),
        (29, 61_500_000_000, (1399038, 61491), (1399000, 61487), (1399000, 61487), True),
        (30, 10**15, (2756533, 238713), (2757000, 238794), (2757000, 238794), True)):
    for round, expected in (('none', none), ('second', second), ('whole', whole_)):
        z = zone(nano('78', '13'), area, round)
        check_that(f'{number} {round}', (z['radius'], z['zone area'], z['sure']),
                   expected + (True,))
        if round == 'none':
            check_that(f'{number} beyond', z['beyond'], over)

C = (Fraction('78.001'), Fraction('13.0005'))
check_that('31 scales', scales(C[1]), (108_484_539, 110_630_490))
check_that('31', [inside_zone((C[0], Fraction('13.0015')), C, 110_630),
                  inside_zone((C[0], Fraction('13.0015')), C, 110_631),
                  inside_zone((C[0], Fraction('14.0005')), C, 110_630_490),
                  inside_zone((C[0], Fraction('14.0005')), C, 110_630_489)],
           [False, True, True, False])

no = None
for number, first, last, answers in (
        (32, [2017, 7, 1], [2018, 6, 30], ((2017, 2017),) * 3),
        (33, [2018, 6, 30], [2018, 7, 1], ((2017, 2018), no, no)),
        (34, [2017, 7, 1], [2017, 7, 1], ((2017, 2017), no, no)),
        (35, [2017, 8, 1], [2020, 6, 29], ((2017, 2019), (2018, 2018), no)),
        (36, [2018, 7, 1], [2018, 6, 30], (no, no, no))):
    for part, expected in zip(('accept', 'whole', 'refuse'), answers):
        got = window(first, last, part=part)
        got = (got['years'][0], got['years'][-1]) if 'years' in got else no
        check_that(f'{number} {part}', got, expected)

# numbers in the text of section 6
check_that('text: s at 0.1 and 0.3 ha', [f'{curve(a)[0]:.4f}' for a in (10**7, 3 * 10**7)],
           ['0.0067', '0.9933'])
check_that('text: metres at 0.1, 0.3, 100, 1000 and 10000 ha',
           [nearest(f_metres(a)) for a in (10**7, 3 * 10**7, 10**10, 10**11, 10**12)],
           [144, 352, 1145, 1467, 1789])
check_that('text: at 0', f'{f_metres(0):.2f}', '3.59')
check_that('text: one more square metre at 0', f'{f_metres(10**4) - f_metres(0):.2f}', '0.25')
check_that('text: smaller than the body from 614.9 ha',
           [beyond(radius(a, 'none')[0], a) for a in (61_480_000_000, 61_490_000_000)],
           [False, True])
check_that('text: circle of 1000 ha', nearest(Fraction(area_of_zone(radius(10**11, 'none')[0]), 100)), 676)
step = max(f_metres(a + 10**4) - f_metres(a) for a in range(15 * 10**6, 25 * 10**6, 10**4))
check_that('text: one square metre around 0.2 ha', f'{step:.2f}', '0.18')
# the two ends of one piece of the curve between two jumps, the longest fall that there is
falls = [first_term(a) + nearest(second_term(a)) for a in (21_193_464, 21_218_993)]
check_that('text: `second` falls by up to 0.58 m', f'{falls[0] - falls[1]:.2f}', '0.58')

# section 11
square, eight = [box('0', '0', '1', '1')], ring(('1.5', '0'), ('2', '1'), ('2', '0'), ('1.5', '1'))
check_that('section 11, 1', [outline([square, [e]]) for e in (eight, eight[::-1])],
           [outline([square])] * 2)
check_that('section 11, 2', watershed([[ring(('0', '0'), ('1', '1'), ('1', '0'), ('0', '1.001'))]]),
           {'refused': 'a corner out of range'})
wide = from_maps([[[2, 2, 2, 6, 2]]], (0, 0, 1, 1), [[True] * 5], [5])['bodies']
check_that('section 11, 3', [b.get('refused', b.get('area')) for b in wide],
           ['more than 2 degrees across', 5])
check_that('section 11, 4', [stored_area(v) for v in
           ('0.123456785', 0.123456785, ' +.5 ', '5.', '.', '1_0', '\t1', '1' + ' ' * 39, '1' + ' ' * 40)],
           [12_345_679, 12_345_679, 50_000_000, 500_000_000, None, None, None, 10**8, None])
tiny = [[box('0', '0', '0.0000000001', '0.0000000001')]]
check_that('section 11, 5', [from_outline(tiny, v).get('area', 'refused') for v in ('1', None)],
           [10**8, 'refused'])
check_that('section 11, 6', window([2017, 7, 1], [2018, 6, 30], y1='x', y2=10**9), {'years': [2017]})
check_that('section 11, 7', from_maps([[]], GRID, [], []), {'refused': 'rows or columns of a map'})
print(f'{good} agree, {bad} differ')
raise SystemExit(bad > 0)
