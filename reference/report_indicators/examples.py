"""Every worked example of rule_1.md and rule_2.md, other sentences of the words, and limits
and refusals worked out by hand. Prints what differs, and a count."""
import sys

import rule_1 as one
import rule_2 as two
from rule_1 import M, R

HA = 100_000_000
KM = 1_000
NO_LAYER, NO_LINE, DIFFER, BLANK, NO_ANSWER, NO_NAME = 1, 2, 3, 4, 5, 6

tally = {'example': [0, 0], 'text': [0, 0], 'own': [0, 0]}


def check(kind, name, got, expected):
    """`example`: a worked example. `text`: another sentence of the words. `own`: worked out
    by hand for this file, from the words."""
    ok = got == expected
    tally[kind][not ok] += 1
    if not ok:
        print(f'DIFFERS  {kind}  {name}: program {got}, expected {expected}')


def why(function, *args, **named):
    try:
        function(*args, **named)
    except one.Refused as e:
        return str(e)
    return 'accepted'


def ok(v):
    return v, 0


def no(reason):
    return M, reason


def ha(*values):
    return [v if v == M else round(v * 100) * 1_000_000 for v in values]


def line(key, *values):
    return (key, *ha(*values))


# ================================================================ rule 1

for source in ('rule 1', 'rule 2'):
    check('text', f'1 R, {source}', [R(1, 2), R(-1, 2), R(-3, 2)], [1, 0, -1])
check('own', '1 R', [R(0, 7), R(1, 3), R(2, 3), R(-2, 3), R(-1, 3), R(7, 1)], [0, 0, 1, -1, 0, 7])

# ---- section 2, the same in both rules
LAYER = [(1, 50), (2, M), (3, 7), (3, 8), (4, 6), (4, 6), (9, 1)]
check('example', '2.1', [one.cell_of(4, w, LAYER) for w in (1, 2, 3, 4)],
      [ok(50), no(BLANK), no(DIFFER), ok(6)])
check('example', '2.2', one.cell_of(4, 1, []), no(NO_LINE))
check('example', '2.3', one.cell_of(4, 1, None), no(NO_LAYER))
check('example', '2.4', one.read([0, -1, -9999, None], [-1, -9999]), [0, M, M, M])
check('example', '2.5 mark', one.write([0, M], -9999), [0, -9999])
check('example', '2.5 none', one.write([0, M], None), [0, None])
check('example', '2.6', why(one.write, [-1, M], -1), 'Clash')
check('text', '2 a blank and a known value differ', one.cell_of(4, 1, [(1, M), (1, 5)]), no(DIFFER))
check('text', '2 two blanks', one.cell_of(4, 1, [(1, M), (1, M)]), no(BLANK))
check('text', '2 lists in another order differ', one.cell_of(4, 1, [(1, [2, 3]), (1, [3, 2])]), no(DIFFER))
check('text', '2 a list with a missing entry is no missing list', one.cell_of(4, 1, [(1, [M]), (1, [M])]), ok([M]))
check('text', '2 0 is known', one.cell_of(4, 1, [(1, 0)]), ok(0))
check('text', '2 -1 can be a real value', one.read([-1, 5], [-9999]), [-1, 5])
check('own', '2 a watershed without a line, though key 9 has one', one.cell_of(9, 5, LAYER), no(NO_LINE))
check('own', '2 write without a missing value', one.write([1, 2], 3), [1, 2])
places = [ok(4), no(DIFFER), no(NO_LINE), ok(6)]
check('own', '2 strict', one.with_gaps(places, 'strict', sum), (M, DIFFER, 2, 4))
check('own', '2 skip', one.with_gaps(places, 'skip', sum), (10, 0, 2, 4))
check('own', '2 skip, none known', one.with_gaps(places[1:3], 'skip', sum), (M, DIFFER, 0, 2))
check('own', '2 no place', [one.with_gaps([], gaps, sum) for gaps in ('skip', 'strict')], [(M, NO_ANSWER, 0, 0)] * 2)
check('own', '2 the first missing one', one.figure([ok(1), no(BLANK), no(NO_LAYER)], lambda *v: 0), no(BLANK))

# ---- section 3
LIMIT = 30 * HA


def worse(farmland, crops):
    """The area, and the flag with `all` and with `less`."""
    got = [one.cropping_worse(1, 1, farmland, crops, LIMIT, second) for second in ('all', 'less')]
    assert got[0]['area'] == got[1]['area']
    return [got[0]['area'], got[0]['flag'], got[1]['flag']]


check('example', '3.1', worse([line(1, 1, 2)], [line(1, 3, 4, 5, 20)]), [ok(15 * HA), ok(0), ok(0)])
check('example', '3.2', worse([line(1, 1, M)], [line(1, 3, 4, 5, 20)]), [no(BLANK)] * 3)
check('example', '3.3', worse([line(1, 10, 20)], [line(1, 31, 0, 0, 31)]), [ok(61 * HA), ok(0), ok(0)])
check('example', '3.4', worse([(1, 10 * HA, 20 * HA + 1)], [line(1, 10, 10, 10, 31)]),
      [ok(60 * HA + 1), ok(1), ok(0)])
check('example', '3.5', worse([line(1, 20, 20)], [line(1, 10, 10, 11, M)]), [ok(71 * HA), no(BLANK), ok(1)])
check('example', '3.6', worse([line(1, 1, 2)], None), [no(NO_LAYER)] * 3)
check('example', '3.7', worse([line(1, 0, 0)], [line(1, 0, 0, 0, 0)]), [ok(0)] * 3)
check('own', '3 the order of the cells', worse([(1, 5, 5), (1, 5, 6)], []), [no(DIFFER)] * 3)
check('own', '3 fs before the crops', worse([(1, 5, M)], None), [no(BLANK)] * 3)
check('own', '3 fb before fs', worse([(1, 5, M), (1, 6, M)], None), [no(DIFFER)] * 3)
check('own', '3 a blank part of fewer crops', worse([line(1, 20, 20)], [line(1, M, 10, 11, 40)]),
      [no(BLANK), ok(1), no(BLANK)])
check('own', '3 both areas exactly above', worse([(1, LIMIT, 1)], [(1, LIMIT, 1, 0, LIMIT + 1)]),
      [ok(2 * LIMIT + 2), ok(1), ok(1)])
check('own', '3 the second area exactly the limit', worse([(1, LIMIT, 1)], [(1, LIMIT, 0, 0, LIMIT)]),
      [ok(2 * LIMIT + 1), ok(0), ok(0)])
check('own', '3 the largest', one.cropping_worse(1, 1, [(1, 10**14, 10**14)], [(1, *[10**14] * 4)], 10**14, 'less'),
      {'area': ok(5 * 10**14), 'flag': ok(1)})

# ---- section 4


def fourth(down, part=75):
    return one.tree_cover(1, 1, [(1, 0)], [(1, down, 0)], part)['part of down']


check('example', '4.1', fourth(10 * HA), ok(750_000_000))
check('example', '4.2', fourth(2), ok(2))
check('example', '4.3', fourth(0), ok(0))
check('example', '4.4', one.tree_cover(1, 1, [line(1, 1)], [line(1, M, 3)], 75),
      {'up': ok(HA), 'down': no(BLANK), 'farm': ok(3 * HA), 'part of down': no(BLANK)})
check('own', '4 the parts 0 and 100', [fourth(7, 0), fourth(7, 100), fourth(1, 49), fourth(1, 50)],
      [ok(0), ok(7), ok(0), ok(1)])
check('own', '4 no layer of gain', one.tree_cover(1, 1, None, [(1, 4, 5)], 75),
      {'up': no(NO_LAYER), 'down': ok(4), 'farm': ok(5), 'part of down': ok(3)})

# ---- section 5
check('example', '5.1', one.code_of('Hard-Rock', 'aquifer'), ok(0))
check('example', '5.2', one.code_of(' Semi_ Critical ', 'groundwater'), ok(1))
check('example', '5.3', one.code_of('SAND', 'texture'), ok(0))
check('example', '5.4', [one.code_of(v, 'texture') for v in ('Clay (heavy)', 'Clay heavy')], [ok(3), no(NO_NAME)])
check('example', '5.5', [one.code_of(v, table) for v in (None, '', '--', 'No Data') for table in one.TABLES],
      [no(BLANK)] * 16)
check('example', '5.6', one.code_of('Basalt', 'aquifer'), no(NO_NAME))
check('example', '5.7', one.name_of_landform(-1), no(NO_NAME))
NAMES = {'aquifer': 'hard rock 0; alluvium, alluvial 1',
         'groundwater': 'safe 0; semi critical 1; critical 2; over exploited 3; not assessed, not accessed 4',
         'drainage': 'excessively drained, somewhat excessively drained 0; well drained, moderately well '
                     'drained 1; poorly drained, very poorly drained 2; imperfectly drained 3',
         'texture': 'sand, loamy sand, sandy loam 0; silt, silt loam, loam 1; sandy clay loam, silty clay '
                    'loam, clay loam 2; clay (heavy), silty clay, clay, sandy clay 3'}
for table, text in NAMES.items():         # the table of the words, letter for letter
    every = {}
    for group in text.split('; '):
        names, code = group.rsplit(' ', 1)
        for name in names.split(', '):
            every[name] = int(code)
            check('text', f'5 {name}', one.code_of(name.upper().replace(' ', '_-\t\n\r'), table), ok(int(code)))
    check('text', f'5 the table {table} has no other name', one.TABLES[table], every)
check('text', '5 landforms', [one.name_of_landform(v) for v in (0, 1, 2, 3, 4, M)],
      [ok('Broad Sloppy and Hilly'), ok('Mostly Plains'), ok('Mostly Hills and Valleys'),
       ok('Broad Plains and Slopes'), no(NO_NAME), no(BLANK)])
check('own', '5 no data in any spelling', one.code_of('\tNO_-data\r\n', 'aquifer'), no(BLANK))
check('own', '5 a name of another table', one.code_of('sand', 'aquifer'), no(NO_NAME))
check('own', '5 no space is not a space', [one.code_of(v, 'aquifer') for v in ('HardRock', 'nodata')], [no(NO_NAME)] * 2)
check('own', '5 only A to Z change: a Kelvin sign is no k', one.code_of('hard roc\u212a', 'aquifer'), no(NO_NAME))
check('own', '5 only five signs are spaces', [one.code_of(v, 'aquifer') for v in (
    'hard\u00a0rock', 'hard\u2013rock', 'hard\x0brock', 'hard.rock')], [no(NO_NAME)] * 4)

# ---- section 6


def cover(A, years, gaps='skip', C=0):
    return one.land_cover(1, 1, len(years), [line(1, A, *years)], [line(1, C)], gaps)


check('example', '6.1', cover(100, [10, 20, 30])['mean share'], (2000, 0, 3, 3))
check('example', '6.2', [cover(100, [10, M, 30], gaps)['mean share'] for gaps in ('skip', 'strict')],
      [(2000, 0, 2, 3), (M, BLANK, 2, 3)])
check('example', '6.3', cover(100, [M, M])['mean share'], (M, BLANK, 0, 2))
check('example', '6.4', cover(100, [])['mean share'], (M, NO_ANSWER, 0, 0))
check('example', '6.5', [cover(0, years, gaps)['mean share'] for gaps in ('skip', 'strict')
                         for years in ([10, 20, 30], [10, M, 30], [M, M], [])],
      [(M, NO_ANSWER, 3, 3), (M, NO_ANSWER, 2, 3), (M, NO_ANSWER, 0, 2), (M, NO_ANSWER, 0, 0)] * 2)
check('example', '6.6', cover(3, [], C=1)['cropped share'], ok(3333))
check('example', '6.7', cover(200, [], C=0.01)['cropped share'], ok(1))
check('example', '6.8', cover(90, [], C=M)['cropped share'], no(BLANK))
check('text', '6 a share above 100 percent', cover(1, [3], C=2), {'mean share': (30000, 0, 1, 1), 'cropped share': ok(20000)})
check('text', '6 n without a layer', one.land_cover(1, 1, 4, None, None, 'skip'),
      {'mean share': (M, NO_LAYER, 0, 4), 'cropped share': no(NO_LAYER)})
check('own', '6 A before the years', one.land_cover(1, 1, 2, [(1, 5, M, 1), (1, 6, M, 1)], [(1, 1)], 'strict'),
      {'mean share': (M, DIFFER, 1, 2), 'cropped share': no(DIFFER)})
check('own', '6 only one year differs', one.land_cover(1, 1, 2, [(1, 4, 2, 1), (1, 4, 3, 1)], [(1, 1)], 'skip'),
      {'mean share': (2500, 0, 1, 2), 'cropped share': ok(2500)})
check('own', '6 A is 0 and C is missing', cover(0, [], C=M)['cropped share'], no(BLANK))

# ---- section 7


def up(entries, fires=0, quiet=1):
    return one.upstream_and_fires(4, 1, [(1, entries)], [(1, fires)], quiet)


check('example', '7.1', up([2, 3])['upstream'], ok(2))
check('example', '7.2', up([2, 2, 1])['upstream'], ok(1))
check('example', '7.3', up([])['upstream'], ok(0))
check('example', '7.4', up(M)['upstream'], no(BLANK))
check('example', '7.5', [up([], 150, quiet)['fires'] for quiet in (0, 1)], [ok(150)] * 2)
check('example', '7.6', [up([], M, quiet)['fires'] for quiet in (1, 0)], [ok(0), no(BLANK)])
check('example', '7.7', [one.upstream_and_fires(1, 1, None, None, quiet)['fires'] for quiet in (0, 1)], [no(NO_LAYER)] * 2)
check('text', '7 a missing number in the list', up([2, M, 3])['upstream'], no(BLANK))
check('text', '7 the other reasons stay', [one.upstream_and_fires(1, 1, None, lines, 1)['fires'] for lines in (
    [], [(1, 0), (1, M)], [(1, M), (1, M)])], [no(NO_LINE), no(DIFFER), ok(0)])
check('own', '7 only itself', up([1, 1])['upstream'], ok(0))
check('own', '7 any number counts', up([0, -5, 9 * 10**15])['upstream'], ok(3))

# ---- section 8
V = [200_000 + 10_000 * i for i in range(11)]


def low(v, t=280_000, C=100 * HA):
    """Percent, bounds and area with `with` and with `below`."""
    return [tuple(one.low_in_nutrient(1, 1, [(1, *v)], [(1, C)], t, edge).values()) for edge in ('with', 'below')]


def four(percent, a, b, area):
    return ok(percent), ok(a), ok(b), ok(area)


def moved(by):
    return [v + by for v in V]


check('example', '8.1', low(V), [four(8000, 80, 90, 80 * HA), four(8000, 70, 80, 80 * HA)])
check('example', '8.2', low(V, 285_000), [four(8500, 80, 90, 85 * HA)] * 2)
check('example', '8.3', low(moved(81_000)), [four(0, 0, 5, 0)] * 2)
check('example', '8.4', low([280_000] * 11), [four(10000, 95, 100, 100 * HA), four(0, 0, 5, 0)])
check('example', '8.5', low(moved(80_000)), [four(500, 5, 10, 5 * HA), four(0, 0, 5, 0)])
check('example', '8.6', low(moved(-20_000)), [four(10000, 95, 100, 100 * HA), four(9500, 90, 95, 95 * HA)])
check('example', '8.7', low(V[:2] + [M] + V[3:]), [(no(BLANK),) * 4] * 2)
check('example', '8.8', low(V[:2] + [205_000] + V[3:]), [(no(NO_ANSWER),) * 4] * 2)
check('example', '8.9', low(V, C=M), [(ok(8000), ok(80), ok(90), no(BLANK)), (ok(8000), ok(70), ok(80), no(BLANK))])
check('own', '8 the exact percent for the area', low([0] + [3] * 10, 1, 7 * HA),   # 5 + 5/3 percent
      [four(667, 5, 10, 46_666_667)] * 2)
check('own', '8 several values equal to the limit', low([1, 2, 5, 5, 5, 6, 7, 8, 9, 10, 11], 5),
      [four(4000, 40, 50, 40 * HA), four(2000, 10, 20, 20 * HA)])
# A missing area comes before "no answer", by the general rule of section 2: see README.md.
check('own', '8 falling values and no area', low(V[:2] + [205_000] + V[3:], C=M),
      [(no(NO_ANSWER),) * 3 + (no(BLANK),)] * 2)
check('own', '8 missing and falling', low([M] + V[:0:-1]), [(no(BLANK),) * 4] * 2)

# ---- section 9


def forest(years, d, g=0, gaps='skip'):
    return tuple(one.trees(1, 1, [(1, *years)], [(1, d, g)], gaps).values())


check('example', '9.1', forest(ha(30, 60, 90), 5 * HA), ((60 * HA, 0, 3, 3), ok(833), ok(0)))
check('example', '9.2', [forest(ha(30, M, 90), 5 * HA, 0, gaps) for gaps in ('skip', 'strict')],
      [((60 * HA, 0, 2, 3), ok(833), ok(0)), ((M, BLANK, 2, 3), no(BLANK), no(BLANK))])
check('example', '9.3', forest([0, 0, 0], 5 * HA), ((0, 0, 3, 3), no(NO_ANSWER), no(NO_ANSWER)))
check('example', '9.4', forest(ha(30, 60, 90), M), ((60 * HA, 0, 3, 3), no(BLANK), ok(0)))
check('example', '9.5', forest([1, 1, 0], 1), ((1, 0, 3, 3), ok(15000), ok(0)))
check('text', '9 its own cell before no trees', forest([0, 0, 0], M, 1), ((0, 0, 3, 3), no(BLANK), no(NO_ANSWER)))
check('own', '9 no year', one.trees(1, 1, None, [(1, 1, M)], 'skip'),
      {'mean': (M, NO_LAYER, 0, 3), 'loss': no(NO_LAYER), 'gain': no(NO_LAYER)})
check('own', '9 no layer of change', one.trees(1, 1, [(1, 1, 1, 1)], None, 'skip'),
      {'mean': (1, 0, 3, 3), 'loss': no(NO_LAYER), 'gain': no(NO_LAYER)})

# ---- section 10


def length(entries):
    return one.streams(1, 1, [(1, entries)])['length']


check('example', '10.1', length([1_500_000, 250_000]), ok(1_750_000))
check('example', '10.2', length([]), ok(0))
check('example', '10.3', length([1_500_000, M]), no(BLANK))
check('example', '10.4', length(M), no(BLANK))
check('own', '10 the largest', length([10**10] * 1000), ok(10**13))

# ---- section 11


def cropped(areas, s, e=2025):
    """The answers with `asked` and with `latest`."""
    return [tuple(one.ever_cropped(1, 1, list(areas), [(1, *areas.values(), s)], e, year).values())
            for year in ('asked', 'latest')]


check('example', '11.1', cropped({2025: 50 * HA}, 10_000), [(ok(50 * HA), 2025)] * 2)
check('example', '11.2', cropped({2024: 40 * HA}, M), [(no(BLANK), M), (ok(40 * HA), 2024)])
check('example', '11.3', cropped({}, 750_000), [(ok(75 * HA), 0)] * 2)
check('example', '11.4', cropped({2025: 0}, 10_000), [(ok(0), 2025)] * 2)
check('example', '11.5', cropped({2026: 60 * HA}, M), [(no(BLANK), M)] * 2)
check('own', '11 the asked year is blank', cropped({2023: 7, 2025: M, 2022: 9, 2026: 8}, 1),
      [(ok(10_000), 0), (ok(7), 2023)])
check('own', '11 no layer', one.ever_cropped(1, 1, [2025], None, 2025, 'latest'), {'area': no(NO_LAYER), 'year': M})
check('own', '11 a year that differs is not known', one.ever_cropped(
    1, 1, [2024, 2025], [(1, 5, 6, 0), (1, 5, 7, 0)], 2025, 'latest'), {'area': ok(5), 'year': 2024})

# ---- section 12


def weeks(labels):
    return list(one.drought_weeks(1, 1, [(1, labels)]).values())


check('example', '12.1', weeks([0, 1, 2, 3, 3]), [ok(1), ok(1), ok(1), ok(2), ok(0)])
check('example', '12.2', weeks([]), [no(NO_ANSWER)] * 5)
check('example', '12.3', weeks([0, -1, 2, M]), [ok(1), ok(0), ok(1), ok(0), ok(2)])
check('example', '12.4', weeks(M), [no(BLANK)] * 5)

# ================================================================ rule 2

check('example', 'rule 2, 2.1', [one.cell_of(4, w, LAYER) for w in (1, 2, 3, 4)],
      [ok(50), no(BLANK), no(DIFFER), ok(6)])
check('example', 'rule 2, 2.2', one.cell_of(4, 1, []), no(NO_LINE))
check('example', 'rule 2, 2.3', one.cell_of(4, 1, None), no(NO_LAYER))

# ---- section 3
DISTANCES = [(11, KM, 2 * KM, 3 * KM, 4 * KM), (12, 7 * KM, 8 * KM, 9 * KM, 10 * KM), (13, KM, M, 2 * KM, M)]
HERDS = [(11, 10, M), (12, 1, 2)]


def of_villages(name, entries=(11, 12, 13), of='all', over='largest', gaps='skip', people=None):
    entries = entries if entries == M else list(entries)
    return two.villages(1, 1, [(1, entries)], DISTANCES, HERDS, people, of, over, gaps)[name]


check('example', 'rule 2, 3.1', [of_villages('bank', of=of, over='first') for of in ('all', 'any')],
      [(3 * KM, 0, 1, 3), (KM, 0, 1, 3)])
check('example', 'rule 2, 3.2', [of_villages('bank', of=of) for of in ('all', 'any')],
      [(9 * KM, 0, 2, 3), (7 * KM, 0, 2, 3)])
check('example', 'rule 2, 3.3', [of_villages('cooperative', gaps=gaps) for gaps in ('skip', 'strict')],
      [(10 * KM, 0, 2, 3), (M, BLANK, 2, 3)])
check('example', 'rule 2, 3.4', of_villages('bank', (13, 11), over='first'), (M, BLANK, 0, 2))
check('example', 'rule 2, 3.5', of_villages('cooperative', (0, 11, 11)), (4 * KM, 0, 1, 1))
check('example', 'rule 2, 3.6', [of_villages('cooperative', v) for v in ((14,), (), M)],
      [(M, NO_LINE, 0, 1), (M, NO_ANSWER, 0, 0), (M, BLANK, 0, 0)])
check('example', 'rule 2, 3.7', of_villages('animals', (11, 12)), (5, 0, 1, 2))
check('own', 'rule 2, 3 the first village with first', of_villages('cooperative', (0, M, 12, 11, 12), over='first'),
      (10 * KM, 0, 1, 2))
check('own', 'rule 2, 3 only entries that are no village', of_villages('bank', (0, M, -3), over='first'), (M, NO_ANSWER, 0, 0))
check('own', 'rule 2, 3 groups', of_villages('groups', (11, 12), people=[(12, 7), (11, 0)]), (7, 0, 2, 2))
check('own', 'rule 2, 3 groups without a layer', of_villages('groups', (11, 12), gaps='strict'), (M, NO_LAYER, 0, 2))
check('own', 'rule 2, 3 gaps plays no part with first', of_villages('cooperative', over='first', gaps='strict'), (4 * KM, 0, 1, 3))
check('own', 'rule 2, 3 no layer of lists', two.villages(1, 1, None, None, None, None, 'all', 'first', 'skip')['bank'],
      (M, NO_LAYER, 0, 0))

# ---- section 4


def counted(W, S, layer):
    got = two.features(W, S, layer)
    return got['flags'], got['numbers'], got['sectors'] + [got['without']]


def oks(*values):
    return [ok(v) for v in values]


check('example', 'rule 2, 4.1', counted(3, 2, [(1, 1, 2), (1, 1, M), (3, 1, 1), (9, 1, 1)]),
      (oks(1, 0, 1), oks(2, 0, 1), oks(1, 1, 1)))
check('example', 'rule 2, 4.2', counted(3, 2, [(1, 1, 2), (2, 0, M)]), (oks(1, 0, 0), oks(1, 0, 0), oks(0, 1, 0)))
check('example', 'rule 2, 4.3', counted(3, 2, [(1, 0, M), (2, 0, M), (3, 0, M)]), ([no(NO_LAYER)] * 3,) * 3)
check('example', 'rule 2, 4.4', counted(3, 2, []), (oks(0, 0, 0),) * 3)
check('example', 'rule 2, 4.5', counted(3, 2, None), ([no(NO_LAYER)] * 3,) * 3)
check('own', 'rule 2, 4 a full line outside the tehsil', counted(1, 1, [(1, 0, M), (2, 1, 1)]), (oks(0), oks(0), oks(0, 0)))
check('own', 'rule 2, 4 no sector', counted(1, 0, [(1, 1, M)]), (oks(1), oks(1), oks(1)))

# ---- section 5


def metres(*values):
    return [v if v == M else 1000 * v for v in values]


HEIGHTS = [(1, *metres(700, 800, 750)), (2, *metres(600, 640, 610))]
FALL = [ok(100_000), ok(40_000), no(NO_LINE)]


def heights(W, lines, gaps='skip', weigh='equal', areas=None):
    got = two.relief(W, lines, areas, weigh, gaps)
    return got['relief'], got['mean'], got['relative']


check('example', 'rule 2, 5.1', heights(3, HEIGHTS), (FALL, (680_000, 0, 2, 3), [ok(70_000), ok(-70_000), no(NO_LINE)]))
check('example', 'rule 2, 5.2', heights(3, HEIGHTS, 'strict'), (FALL, (M, NO_LINE, 2, 3), [no(NO_LINE)] * 3))
AREAS = [line(1, 3), line(2, 1), line(3, 1)]
check('example', 'rule 2, 5.3', heights(3, HEIGHTS, weigh='area', areas=AREAS),
      (FALL, (715_000, 0, 2, 3), [ok(35_000), ok(-105_000), no(NO_LINE)]))
check('example', 'rule 2, 5.4', heights(2, [(1, 0, 0, 3000), (2, 0, 0, -3000)])[1:], ((0, 0, 2, 2), [ok(3000), ok(-3000)]))
check('example', 'rule 2, 5.5', heights(2, [(1, 0, 0, 1), (2, 0, 0, 2)])[1:], ((2, 0, 2, 2), [ok(0), ok(1)]))
check('example', 'rule 2, 5.6', heights(1, [(1, 5, 4, 5)])[0], [no(NO_ANSWER)])
check('own', 'rule 2, 5 hi before lo', heights(1, [(1, M, 4, 5), (1, M, 5, 5)])[0], [no(DIFFER)])
check('own', 'rule 2, 5 all areas 0', heights(2, HEIGHTS, weigh='area', areas=[(1, 0), (2, 0)])[1:],
      ((M, NO_ANSWER, 2, 2), [no(NO_ANSWER)] * 2))
check('own', 'rule 2, 5 one area is missing', heights(2, HEIGHTS, weigh='area', areas=[(1, 5), (2, M)])[1:],
      ((750_000, 0, 1, 2), [ok(0), ok(-140_000)]))
check('own', 'rule 2, 5 the height before the area', heights(1, [(1, 0, 0, M)], weigh='area')[1:],
      ((M, BLANK, 0, 1), [no(BLANK)]))
check('text', 'rule 2, 5 the areas are not looked at', why(heights, 1, [], areas=[(0, -1)]), 'accepted')
check('own', 'rule 2, 5 below 0', heights(2, [(1, 0, 0, -1), (2, 0, 0, -2)])[1:], ((-1, 0, 2, 2), [ok(1), ok(0)]))

# ---- section 6
SOURCE = [(101, 9), (102, 9), (103, 10), (104, M), (105, 10), (M, 77), (301, 77), (0, 9)]


def gps(ours, source):
    return tuple(two.panchayats(ours, source).values())


check('example', 'rule 2, 6.1', gps([101, 103, 104, 200], SOURCE),
      ([(1, 101, 9), (2, 102, 9), (1, 103, 10), (2, 105, 10), (3, 104, M), (3, 200, M)], 0, 0))
check('example', 'rule 2, 6.2', gps([101, M, 0], SOURCE), ([(1, 101, 9), (2, 102, 9)], 2, 0))
check('example', 'rule 2, 6.3', gps([101, 101], SOURCE + [(101, 10)]),
      ([(1, 101, 9), (2, 102, 9), (1, 101, 10), (2, 103, 10), (2, 105, 10)], 0, 1))
check('example', 'rule 2, 6.4', gps([200, 200], []), ([(3, 200, M)], 0, 0))
check('example', 'rule 2, 6.5', gps([], SOURCE), ([], 0, 0))
check('text', 'rule 2, 6 each pair once', gps([5], [(5, 1), (5, 1), (6, 1), (6, 1)]), ([(1, 5, 1), (2, 6, 1)], 0, 0))
check('own', 'rule 2, 6 a GP of 0', gps([5, -4], [(5, 0), (6, 0)]), ([(3, 5, M)], 1, 0))
check('own', 'rule 2, 6 each of ours that is M is counted', gps([M, M, 0, 0, 5], []), ([(3, 5, M)], 4, 0))
check('own', 'rule 2, 6 one step only', gps([1], [(1, 5), (2, 5), (2, 6), (3, 6)]), ([(1, 1, 5), (2, 2, 5)], 0, 0))

# ================================================================ what is refused

A14 = 10**14


def limits(name, reason, function, good, *changes):
    """Each change is refused with the reason."""
    check('own', f'{name}: the input without a fault', why(function, **good), 'accepted')
    for change in changes:
        check('own', f'{name}: {change}', why(function, **{**good, **change}), reason)


def accepts(name, function, good, *changes):
    for change in changes:
        check('own', f'{name}: {change}', why(function, **{**good, **change}), 'accepted')


class Long(list):
    """A list that says it is one line longer than the most."""
    def __len__(self):
        return 10_000_001


ASKED = dict(W=4, w=2)
EMPTY = {                                 # each function with empty layers
    'cell': (one.cell_of, dict(ASKED, layer=[])),
    'cropping': (one.cropping_worse, dict(ASKED, farmland=[], crops=[], L=0, second='all')),
    'tree cover': (one.tree_cover, dict(ASKED, gained=[], lost=[], part=75)),
    'land cover': (one.land_cover, dict(ASKED, n=1, cover=[], cropped=[], gaps='skip')),
    'upstream': (one.upstream_and_fires, dict(ASKED, upstream=[], fires=[], quiet=1)),
    'nutrient': (one.low_in_nutrient, dict(ASKED, soil=[], cropped=[], t=5, edge='with')),
    'trees': (one.trees, dict(ASKED, cover=[], change=[], gaps='skip')),
    'streams': (one.streams, dict(ASKED, lengths=[])),
    'ever cropped': (one.ever_cropped, dict(ASKED, years=[2020], areas=[], e=2025, year='asked')),
    'drought': (one.drought_weeks, dict(ASKED, labels=[])),
    'villages': (two.villages, dict(ASKED, lists=[], distances=[], animals=[], people=[], of='all',
                                    over='first', gaps='skip')),
    'features': (two.features, dict(W=4, S=2, layer=[])),
    'relief': (two.relief, dict(W=4, heights=[], areas=[], weigh='area', gaps='skip'))}
# the fields of each layer, with the least and the most of each. None is no range, and a
# number after a list is its most entries.
FIELDS = {
    'cell': dict(layer=[('list', None, None, 1000)]),
    'cropping': dict(farmland=[(0, A14)] * 2, crops=[(0, A14)] * 4),
    'tree cover': dict(gained=[(0, A14)], lost=[(0, A14)] * 2),
    'land cover': dict(cover=[(0, A14)] * 2, cropped=[(0, A14)]),
    'upstream': dict(upstream=[('list', None, None, 1000)], fires=[(0, 10**9)]),
    'nutrient': dict(soil=[(0, 10**9)] * 11, cropped=[(0, A14)]),
    'trees': dict(cover=[(0, A14)] * 3, change=[(0, A14)] * 2),
    'streams': dict(lengths=[('list', 0, 10**10, 1000)]),
    'ever cropped': dict(areas=[(0, A14), (0, 10**10)]),
    'drought': dict(labels=[('list', None, None, 60)]),
    'villages': dict(lists=[('list', None, None, 1000)], distances=[(0, 10**8)] * 4, animals=[(0, 10**7)] * 2,
                     people=[(0, 10_000)]),
    'features': dict(layer=[(0, 1), (1, 2)]),
    'relief': dict(heights=[(-10**6, 10**7)] * 3, areas=[(0, 10**13)])}

for name, (function, good) in EMPTY.items():
    if 'w' in good:
        limits(name, 'Argument', function, good, dict(w=0), dict(w=5), dict(w=-1), dict(W=0), dict(W=100_001, w=100_002))
        limits(name, 'Size', function, good, dict(W=100_001))
        accepts(name, function, good, dict(W=100_000, w=100_000), dict(W=1, w=1))
    else:
        limits(name, 'Size', function, good, dict(W=0), dict(W=100_001))
        accepts(name, function, good, dict(W=1), dict(W=100_000))
    for layer, fields in FIELDS[name].items():
        blank = [M] * len(fields)
        if name == 'features':
            blank = [0, M]
        accepts(name, function, good, {layer: None}, {layer: [(1, *blank)]}, {layer: [(10**15, *blank)]})
        limits(name, 'Range', function, good, {layer: [(0, *blank)]}, {layer: [(M, *blank)]},
               {layer: [(1, *blank), (-3, *blank)]})
        limits(name, 'Size', function, good, {layer: Long([(1, *blank)])})
        for i, field in enumerate(fields):
            def with_value(v):
                return {layer: [(7, *blank[:i], v, *blank[i + 1:])]}
            if field[0] == 'list':
                _, least, most, longest = field
                limits(name, 'Size', function, good, with_value([1] * (longest + 1)))
                accepts(name, function, good, with_value([1] * longest), with_value([M]))
                wrap = lambda v: with_value([v])  # noqa: E731
            else:
                least, most = field
                wrap = with_value
            if least is None:
                accepts(name, function, good, wrap(-10**15), wrap(10**15))
            else:
                limits(name, 'Range', function, good, wrap(least - 1), wrap(most + 1))
                accepts(name, function, good, wrap(least), wrap(most))

f, good = EMPTY['cropping']
limits('cropping', 'Argument', f, good, dict(L=-1), dict(L=A14 + 1), dict(L=M), dict(second='both'), dict(second=None))
accepts('cropping', f, good, dict(L=A14), dict(second='less'))
f, good = EMPTY['tree cover']
limits('tree cover', 'Argument', f, good, dict(part=-1), dict(part=101))
accepts('tree cover', f, good, dict(part=0), dict(part=100))
f, good = EMPTY['land cover']
limits('land cover', 'Argument', f, good, dict(gaps='zero'))
limits('land cover', 'Size', f, good, dict(n=101))
accepts('land cover', f, good, dict(n=0), dict(n=100), dict(n=100, cover=[(1, 5, *[1] * 100)]))
f, good = EMPTY['upstream']
limits('upstream', 'Argument', f, good, dict(quiet=2), dict(quiet=-1))
f, good = EMPTY['nutrient']
limits('nutrient', 'Argument', f, good, dict(t=-1), dict(t=10**9 + 1), dict(edge='at'))
accepts('nutrient', f, good, dict(t=0), dict(t=10**9))
f, good = EMPTY['trees']
limits('trees', 'Argument', f, good, dict(gaps='zero'))
f, good = EMPTY['ever cropped']
limits('ever cropped', 'Argument', f, good, dict(e=1999), dict(e=2101), dict(year='last'))
accepts('ever cropped', f, good, dict(e=2000), dict(e=2100), dict(years=[]), dict(years=[2000, 2100]),
        dict(years=list(range(2000, 2100))))
limits('ever cropped', 'Size', f, good, dict(years=[2020, 2020]), dict(years=list(range(2000, 2101))), dict(years=[1, 1]))
limits('ever cropped', 'Range', f, good, dict(years=[1999]), dict(years=[2101]), dict(years=[M]))
f, good = EMPTY['villages']
limits('villages', 'Argument', f, good, dict(of='some'), dict(over='last'), dict(gaps='zero'))
f, good = EMPTY['features']
limits('features', 'Argument', f, good, dict(S=-1), dict(S=1001))
accepts('features', f, good, dict(S=0), dict(S=1000))
limits('features', 'Range', f, good, dict(layer=[(1, M, M)]), dict(S=0, layer=[(1, 1, 1)]), dict(layer=[(1, 0, 3)]))
f, good = EMPTY['relief']
limits('relief', 'Argument', f, good, dict(weigh='mean'), dict(gaps='zero'))
limits('panchayats', 'Size', two.panchayats, dict(ours=[1], source=[(1, 1)]), dict(ours=Long([1])), dict(source=Long([(1, 1)])))
accepts('panchayats', two.panchayats, dict(ours=[1], source=[(1, 1)]), dict(ours=[-10**15, 10**15]), dict(source=[(-10**15, 10**15)]))

check('own', '2 a mark that is M', [why(one.read, [1], [5, M]), why(one.write, [1], M)], ['Argument'] * 2)
check('own', '5 no such table', why(one.code_of, None, 'soil'), 'Argument')
check('text', '13 an argument before a range', why(one.tree_cover, 1, 1, [(1, -1)], [], 101), 'Argument')
check('text', '13 an area of 10^14, and of one more', [why(one.tree_cover, 1, 1, [(1, v)], [], 75) for v in (A14, A14 + 1, -1)],
      ['accepted', 'Range', 'Range'])
check('text', '13 a line that is not used is looked at', why(one.streams, 1, 1, [(9, [-1])]), 'Range')


def in_order(name, function, argument, size, bad_range):
    """All three faults, then without the first, then without the first two."""
    good = {**EMPTY[name][1]}
    check('own', f'order, {name}', [why(function, **{**good, **bad_range, **size, **argument}),
                                    why(function, **{**good, **bad_range, **size}),
                                    why(function, **{**good, **bad_range})], ['Argument', 'Size', 'Range'])


for name, (function, good) in EMPTY.items():
    layer = list(FIELDS[name])[0]
    in_order(name, function, dict(w=0) if 'w' in good else dict(S=-1) if name == 'features' else dict(weigh='x'),
             dict(W=100_001), {layer: [(0, *([0, M] if name == 'features' else [M] * len(FIELDS[name][layer])))]})

for kind, name in (('example', 'the worked examples'), ('text', 'other sentences of the words'),
                   ('own', 'worked out by hand here')):
    right, wrong = tally[kind]
    print(f'{right:4} of {right + wrong} checks agree: {name}')
sys.exit(any(wrong for _, wrong in tally.values()))
