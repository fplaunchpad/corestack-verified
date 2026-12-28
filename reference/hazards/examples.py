"""The worked examples of the rule, with the numbers written out. Prints which agree."""
import sys
from fractions import Fraction

from hazards import M, Refused, areas, balance, fire, kinds_and_z, pixel, place, rounded, rounded_root

good = bad = 0
E, N, O, U = 'event', 'normal', 'neither', 'unknown'


def check(name, expected, f, *args, **named):
    global good, bad
    try:
        got = f(*args, **named)
    except Refused as r:
        got = 'refused: ' + str(r)
    except Exception as e:
        got = f'an error: {e!r}'
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


FIRE = dict(way=0, edge=1000, spread=0, start=1, reach=2, fill=0, latest=0, always=0, least=1)


def run(index, tree=None, green=None, want=None, **changed):
    """The arguments of the code for fire, but with `stop` and `end` the last year."""
    Y = len(index)
    result = pixel(index, [1] * Y if tree is None else tree, [500_000] * (Y + 1) if green is None else green,
                   **{**FIRE, 'stop': Y, 'end': Y, **changed})
    return result if want is None else [result[w] for w in want]


def kinds(index, **changed):
    a = {**FIRE, 'stop': len(index), **changed}
    return kinds_and_z(index, a['way'], a['edge'], a['spread'], a['start'], a['stop'])


# ---------------------------------------------------------------- section 1
check('R(1, 2)', 1, rounded, 1, 2)
check('R(-1.5)', -1, rounded, -3, 2)
check('R(-1.5), from its signed square', -1, rounded_root, Fraction(-9, 4))

# ---------------------------------------------------------------- 1 to 5: z and the kinds
check('1 z', ([N, N, N, E], [-577, -577, -577, 1732]), kinds, [0, 0, 0, 10])
check('1 spread 1', ([N, N, N, E], [-500, -500, -500, 1500]), kinds, [0, 0, 0, 10], spread=1)
check('2 at the limit', ([O] * 4, [-1000, 1000, -1000, 1000]), kinds, [0, 10, 0, 10])
check('2 no baseline', [M, 0, [2, 2, 2, 2]], run, [0, 10, 0, 10], want=['baseline', 'normal_years', 'state'])
check('3 after the baseline', ([N, N, N, E, E, U], [-577, -577, -577, 1732, 22_517, M]),
      kinds, [0, 0, 0, 10, 100, M], stop=4)
check('4 no spread', ([U] * 5, [M] * 5), kinds, [7, 7, 7, 7, 900], stop=4)
check('4 one value', ([U] * 4, [M] * 4), kinds, [M, M, M, 4])
check('5 wind', ([N, E], [M, M]), kinds, [15_000, 15_001], way=1, edge=15_000)
check('5 SPEI', ([N, E], [M, M]), kinds, [-1_000_000, -1_000_001], way=2, edge=-1_000_000)
check('5 way 3', ([E, O, N, N, O], [M] * 5), kinds, [1_000_001, 1_000_000, 999_999, -999_999, -1_000_000],
      way=3, edge=1_000_000)
check('step 1, one event in 21 years', 4472, lambda: kinds([0] * 20 + [1])[1][20])   # 1000 times the root of 20
check('step 1, a first fire is no event', [1] * 22, lambda: run([0] * 21 + [500], stop=21)['state'])

# ---------------------------------------------------------------- 6 and 7: the forest
for name, tree, named, expected in (
        ('6 gap of four', [1, 0, 0, 0, 0, 1], {}, [6, 1, 6]),
        ('6 gap of five', [1, 0, 0, 0, 0, 0, 1], {}, [3, 5, 7]),
        ('6 gap of four, fill 1', [1, 0, 0, 0, 0, 1], {'fill': 1}, [1, 6, 6]),
        ('6 gap of two, fill 1', [1, 0, 0, 1], {'fill': 1}, [4, 1, 4]),
        ('7 lost', [1, 1, 1, 0, 0], {}, [5, 1, 5]),
        ('7 lost longer', [1, 1, 1, 0, 0, 0], {}, [0, 0, 0]),
        ('7 lost longer, latest 1', [1, 1, 1, 0, 0, 0], {'latest': 1}, [5, 1, 5]),
        ('7 missing', [1, M, 1], {}, [3, 1, 3])):
    check(name, expected, lambda: run([0] * len(tree), tree, **named)['period'])
check('step 2, gap of three, fill 1', [1, 0, 1, 0, 1], lambda: run([0] * 5, [1, 0, 0, 0, 1], fill=1)['forest'])

# ---------------------------------------------------------------- 8 to 13: events
WIND = dict(way=1, edge=10)
FOUR = ['resistance', 'resilience', 'resistance_class', 'resilience_class']
for g, h, *expected in (
        (400_000, 450_000, -5_000, -2_000, 1, 2),
        (400_000, 400_000, -5_000, -1_000, 1, 1),
        (400_000, 500_000, -5_000, 100_000_000, 1, 4),
        (474_999, 475_000, -19_999, -1_000, 1, 3),
        (0, 525_000, -1_000, 20_000, 1, 5),
        (475_000, 1, -20_000, M, 2, 0),
        (500_000, 0, 500_000_000, M, 3, 0),
        (525_000, 0, 20_000, M, 4, 0),
        (400_000, M, M, M, M, M),
        (M, 400_000, M, M, M, M)):
    green = [400_000, 600_000, g, h]
    state = 3 if M in (g, h) else 4
    check(f'8 green {g}, then {h}', [500_000, 2, [2, 2, state]] + [[M, M, v] for v in expected],
          run, [0, 0, 20], None, green, ['baseline', 'normal_years', 'state'] + FOUR, **WIND)
check('9 baseline with a fraction', [500_001, 3, [M, M, M, -500_000_667], [M, M, M, 2]], run, [0, 0, 0, 20], None,
      [500_000, 500_001, 500_001, 500_000, 500_000], ['baseline', 'normal_years', 'resistance', 'resistance_class'], **WIND)
FARM = [0, 0, 0, 0, 20], [0, 0, 0, 1, 1], [200_000, 200_000, 500_000, 500_000, 450_000, 500_000]
check('10 farmland before', [500_000, 1, -10_000, 50_000_000, 1, 4],
      lambda: [v[-1] if isinstance(v, list) else v
               for v in run(*FARM, ['baseline', 'normal_years'] + FOUR, reach=0, **WIND)])
check('10 always 1', [350_000, 4, 3_500, M, 4, 0],
      lambda: [v[-1] if isinstance(v, list) else v
               for v in run(*FARM, ['baseline', 'normal_years'] + FOUR, reach=0, always=1, **WIND)])
check('11 only events', [M, 0, [3, 3]], run, [20, 20], None, None, ['baseline', 'normal_years', 'state'], **WIND)
check('11 greenness 0', [M, 1, [2, 3]], run, [0, 20], None, [0, 400_000, 400_000],
      ['baseline', 'normal_years', 'state'], **WIND)
check('11 least 3', [M, 2, [2, 2, 3]], run, [0, 0, 20], None, [400_000, 600_000, 400_000, 450_000],
      ['baseline', 'normal_years', 'state'], least=3, **WIND)
check('12 several events', [[2, 4, 4, 4, 1, 2], [M, 1, 1, 2, M, M], [M, 1, 3, 0, M, M], [1, 2]],
      run, [0, 20, 20, 20, M, 0], None, [500_000, 400_000, 400_000, 490_000, 500_000, 500_000, 500_000],
      ['state', 'resistance_class', 'resilience_class', 'means'], **WIND)
check('13 half goes up', [[M, 1, M, 2], [M, 4, M, 0], [2, 4]], run, [0, 20, 0, 20], None,
      [500_000, 400_000, 500_000, 490_000, 0], ['resistance_class', 'resilience_class', 'means'], **WIND)
check('step 7, lost much once and gained once', [[M, 1, 4], [M, 5, 0], [3, 5]], run, [0, 20, 20], None,
      [500_000, 400_000, 600_000, 500_000], ['resistance_class', 'resilience_class', 'means'], **WIND)
check('13 one event of class 3', [[M, 3], [M, 0], [3, 0]], run, [0, 20], None, [500_000, 500_000, 500_000],
      ['resistance_class', 'resilience_class', 'means'], **WIND)
check('13 no event', [[M, M]], run, [0, 0], None, None, ['means'], **WIND)

# ---------------------------------------------------------------- 14: areas
PIXELS = [(1, 9_000_000, [4], [1], [2]), (1, 9_000_000, [4], [2], [0]),
          (1, 9_004_999, [3], [M], [M]), (1, 9_000_000, [0], [M], [M])]
FIRST = {'resistance': [[900, 900, 0, 0]], 'resilience': [[0, 900, 0, 0, 0]], 'state': [[900, 0, 0, 900, 1800]]}
NONE = {'resistance': [[M] * 4], 'resilience': [[M] * 5], 'state': [[M] * 5]}
check('14 areas', [FIRST, NONE], areas, 1, 2, PIXELS)

# ---------------------------------------------------------------- 15: refused
check('15 no years', 'refused: number of years; start; stop; end', run, [], stop=1, end=1)
check('15 green too short', 'refused: length of green', run, [0, 0], None, [1, 1])
check('15 stop after the last year', 'refused: stop', run, [0, 0], stop=3)
check('15 negative index', 'refused: value of index', run, [0, -1])

# ---------------------------------------------------------------- sections 7 and 8
REST = [M] * 14
check('7 balance', [-127_500, -96_000, M, M] + REST, balance, 1, [12_500, 0, M, 100_000] + REST,
      [140_000, 96_000, 50_000, M] + REST)
check('7 the last month', 12 * 21 + 6, place, 2004, 2025, 6)
FRP, DAYS = [0, 1000, M, 351], [0, 3, M, 1]
check('8 blank 1', {'mean': 33_775, 'largest': 1_000, 'days': 1_000}, fire, FRP, DAYS, 1)
check('8 blank 0', {'mean': 45_033, 'largest': 1_000, 'days': 1_333}, fire, FRP, DAYS, 0)


# ---------------------------------------------------------------- from the words, not worked in the rule
check('step 4, a normal year without greenness', [500_000, 1], run, [0, 0, 20], None, [500_000, M, 400_000, 400_000],
      ['baseline', 'normal_years'], **WIND)
check('step 2, a tree after `end` fills nothing', [[1, 1, 0]], run, [0] * 5, [1, 0, 0, 1, 1], None, ['forest'],
      end=3, reach=1)
check('step 4, always 1 takes normal years after `end`', [600_000, 2], run, [0, 20, 0], None,
      [500_000, 400_000, 700_000, 0], ['baseline', 'normal_years'], always=1, end=2, **WIND)
check('step 4, always 0 does not', [500_000, 1], run, [0, 20, 0], None,
      [500_000, 400_000, 700_000, 0], ['baseline', 'normal_years'], end=2, **WIND)
check('step 5, an event outside the forest', [[0, 0, 2]], run, [20, M, 0], [0, 0, 1], None, ['state'], reach=0, **WIND)
check('step 8, a half goes up and other pixels do not count', [[1, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
      lambda: [w['state'][0] for w in areas(1, 2, [(0, 9_000_000, [2], [M], [M]), (1, 5_000, [0], [M], [M]),
                                                   (2, 4_999, [1], [M], [M])])])

# ---------------------------------------------------------------- ends of ranges, not worked in the rule
def accepted(f, *args, **named):
    try:
        f(*args, **named)
        return True
    except Refused:
        return False


def ends(name, low, high, f):
    check(f'range of {name}: {low} to {high}', [False, True, True, False],
          lambda: [accepted(f, v) for v in (low - 1, low, high, high + 1)])


for way, low, high in ((0, 1, 10_000), (1, -100_000_000, 100_000_000), (2, -100_000_000, 100_000_000), (3, 1, 100_000_000)):
    ends(f'edge, way {way}', low, high, lambda v: run([0], way=way, edge=v))
for way, low, high in ((0, 0, 10_000_000), (1, -100_000_000, 100_000_000), (3, -100_000_000, 100_000_000)):
    ends(f'index, way {way}', low, high, lambda v: run([v], way=way))
for name, low, high in (('way', 0, 3), ('spread', 0, 1), ('reach', 0, 10), ('fill', 0, 1), ('latest', 0, 1),
                        ('always', 0, 1), ('least', 1, 60), ('start', 1, 2), ('stop', 1, 2), ('end', 1, 2)):
    ends(name, low, high, lambda v: run([0, 0], **{name: v}))
ends('number of years', 1, 60, lambda v: run([0] * v, stop=max(v, 1), end=max(v, 1)))
ends('tree', 0, 1, lambda v: run([0], [v]))
ends('green', 0, 1_000_000, lambda v: run([0], None, [0, v]))
check('start after stop', False, accepted, run, [0, 0], start=2, stop=1)
ends('end, areas', 1, 60, lambda v: areas(v, 1, []))
ends('watersheds', 1, 1_000_000, lambda v: areas(1, v, []))
ends('watershed of a pixel', 0, 2, lambda v: areas(1, 2, [(v, 1, [0], [M], [M])]))
ends('area', 1, 100_000_000_000, lambda v: areas(1, 1, [(1, v, [0], [M], [M])]))
BIG = [(1, 100_000_000_000, [0], [M], [M])] * 10_000_000            # 10**18 cm2, the most in all
check('area in all, the most', [[10**14, 0, 0, 0, 0]], lambda: areas(1, 1, BIG)[0]['state'])
check('area in all, one more', 'refused: area in all', lambda: areas(1, 1, BIG + [(0, 1, [0], [M], [M])]))
ends('years, balance', 1, 60, lambda v: balance(v, [M] * (12 * v + 6), [M] * (12 * v + 6)))
ends('rain', 0, 10_000_000, lambda v: balance(1, [v] * 18, [M] * 18))
ends('PET', 0, 10_000_000, lambda v: balance(1, [M] * 18, [v] * 18))
ends('years, fire', 1, 60, lambda v: fire([M] * v, [M] * v, 1))
ends('FRP', 0, 10_000_000, lambda v: fire([v], [M], 1))
ends('fire days', 0, 366, lambda v: fire([M], [v], 1))
ends('blank', 0, 1, lambda v: fire([0], [0], v))

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
