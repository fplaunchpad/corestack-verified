"""Worked examples for section 8b of rule_4.md. 1 and 34 are those of the section. The others
were worked out by hand from the words, before the program was asked. Prints which agree.

Days are counted from 1 January 1970, day 0. By hand from 1 July 2022, day 19,174:
1 August 19,205, 1 September 19,236, 1 October 19,266, 1 November 19,297, 1 December 19,327,
1 January 2023 19,358, 1 February 19,389, 1 March 19,417, 1 April 19,448, 1 May 19,478,
1 June 19,509, 30 June 19,538, 1 July 2023 19,539; 28 February 2024 19,781."""
import sys

from from_images import answer

good = bad = 0
M, OUT = None, 'out'
MINUTE, DAY = 60_000, 86_400_000
JULY = 19_174


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, by hand {expected}'))


def at(day, *numbers, ms=0):
    """An image `ms` milliseconds after the beginning of a day in UTC."""
    return [day * DAY + ms, *numbers]


def all_numbers(scenes):
    """A scene that is given by its bands alone has 0% clouds and a clear pixel."""
    return [[scene[0], 0, 0, *scene[1:]] if len(scene) == 4 else list(scene) for scene in scenes]


CODE = 10_000_000                                        # `cloud` of the code, 10%


# ------------------------------------------------ a label from images

def label(start, steps, scenes=(), classes=(), y=2022, zone=0, more=(), cloud=CODE):
    """Refusal, or `usual`, `wet index`, `green`, label, last, states, distances."""
    found = answer({'question': 'label from images', 'y': y, 'zone': zone, 'cloud': cloud, 'start': start, 'figures': list(more), 'steps': steps,
                    'scenes': all_numbers(scenes), 'classes': list(classes)})
    return found.get('refused') or tuple(found.values())


CROPS = [([5], 4, 'least', 30_000_000, 6, 'stay'), ([5], 3, 'below', 150_000, 7, 'stay'), ([6], 3, 'below', 300_000, 7, 'stay')]
BUILT = [([0], 1, 'equal', 6, 1, 'drop'), ([1], 2, 'above', 250_000, 0, 'stay'), ([1], 3, 'above', 500_000, 0, 'stay')]
BARREN = [([0], 1, 'equal', 7, 7, 'drop')]
SHRUBS = [([8], 1, 'equal', 5, 12, 'stay')]
WATER_4 = [([2, 3, 4], 2, 'below', 150_000, 0, 'stay')]
SIX = [at(19_236, 6)]                                    # built-up on 1 September 2022

check_that('1 the section', label(0, BUILT, classes=SIX), (6, M, M, 1, 1, [2, 3, 3], [0, M, M]))
NOTHING = (M, M, M, M, 1, [4], [M])
SEVEN = (7, M, M, 7, 1, [2], [0])
for name, day, ms, zone, there in (
        ('1 July begins', JULY, 0, 0, True), ('one before', JULY, -1, 0, False), ('29 June ends', 19_538, -1, 0, True), ('30 June begins', 19_538, 0, 0, False),
        ('330, 18:30 of 30 June UTC', JULY - 1, 1_110 * MINUTE, 330, True), ('330, one before', JULY - 1, 1_110 * MINUTE - 1, 330, False),
        ('330, the end', 19_537, 1_110 * MINUTE, 330, False), ('330, one before the end', 19_537, 1_110 * MINUTE - 1, 330, True),
        ('-720, noon of 1 July UTC', JULY, 720 * MINUTE, -720, True), ('-720, one before', JULY, 720 * MINUTE - 1, -720, False),
        ('840, 10:00 of 30 June UTC', JULY - 1, 600 * MINUTE, 840, True), ('840, one before', JULY - 1, 600 * MINUTE - 1, 840, False)):
    check_that('2 ' + name, label(0, BARREN, classes=[at(day, 7, ms=ms)], zone=zone), SEVEN if there else NOTHING)
check_that('3 a tie of 5 and 6', label(0, BUILT, classes=[at(19_300, 6), at(19_200, 5)]), (5, M, M, 0, 0, [1, 0, 0], [-1, M, M]))
check_that('4 an image without a class', label(0, BUILT, classes=[at(19_200, M)]), (M, M, M, M, 1, [4, 5, 5], [M, M, M]))
check_that('4 three beside one of 6', label(0, BARREN, classes=[at(19_200 + k, M) for k in range(3)] + SIX), (6, M, M, 0, 0, [1], [-1]))
# green (3 - 1) / 4 and (5 - 3) / 8, wet index 0 both times
check_that('5 the larger of two', label(0, BUILT, [at(19_300, 5, 3, 5), at(19_200, 3, 1, 3)], SIX), (6, 0, 500_000, 1, 1, [2, 1, 1], [0, -250_000, 0]))
# green 3 / 5, wet index -2 / 6
check_that('6 too green', label(0, BUILT, [at(19_200, 2, 1, 4)], SIX), (6, -333_333, 600_000, 0, 3, [2, 1, 2], [0, -583_333, 100_000]))
# wet index 2 / 8, and 3 / 7 = 0.42857142...
check_that('7 at the limit', label(0, BUILT, [at(19_200, 5, M, 3)], SIX), (6, 250_000, M, 1, 1, [2, 1, 3], [0, 0, M]))
check_that('7 too wet', label(0, BUILT, [at(19_200, 5, M, 2)], SIX), (6, 428_571, M, 0, 2, [2, 2, 0], [0, 178_571, M]))
FLAT = [10_000_000]
check_that('8 both bands 0 are larger than -0.5', label(5, CROPS, [at(19_200, M, 0, 0), at(19_201, M, 3, 1)], more=FLAT), (M, M, 0, 7, 2, [1, 2, 0], [-20_000_000, -150_000, M]))
check_that('9 a band below 0', label(8, SHRUBS, [at(19_200, -1, 3, 9)], [at(19_200, 5)]), (5, M, 500_000, 12, 1, [2], [0]))
check_that('9 band 8 below 0', label(8, SHRUBS, [at(19_200, 3, 3, -1)], [at(19_200, 4)]), (4, M, M, 8, 0, [1], [-1]))
# 599,998 / 4,000,000 is 149,999.5 millionths, and -2 / 4,000,000 is -0.5
check_that('10 a half goes up', label(5, CROPS, [at(19_200, M, 1_700_001, 2_299_999)], more=FLAT), (M, M, 150_000, 5, 0, [1, 1, 0], [-20_000_000, 0, M]))
check_that('10 a half below 0', label(4, [], [at(19_200, M, 2_000_001, 1_999_999)]), (M, M, 0, 4, 0, [], []))
check_that('11 a steep field', label(5, CROPS, [at(19_200, M, 3, 5)], more=[30_000_000]), (M, M, 250_000, 7, 3, [2, 0, 2], [0, M, -50_000]))
check_that('12 no water by 0.1', label(3, WATER_4, [at(19_200, 11, M, 9)]), (M, 100_000, M, 0, 1, [2], [-50_000]))
check_that('12 from 0', label(0, WATER_4, [at(19_200, 11, M, 9)]), (M, 100_000, M, 0, 0, [0], [M]))
check_that('13 nothing at all', label(4, []), (M, M, M, 4, 0, [], []))
check_that('14 the hundredth figure', label(4, [([4], 100, 'equal', 9, 5, 'stay')], more=[0] * 96 + [9]), (M, M, M, 5, 1, [2], [0]))
check_that('14 98 more', label(4, [], more=[0] * 98), 'Size')
check_that('15 y = 1970', label(0, BARREN, classes=[at(181, 7)], y=1970), SEVEN)
# 31 December 2199 is day 84,005. 1 July 2199 is 83,822, and 30 June 2200 is 84,186.
for day, ms, there in ((83_822, 0, True), (83_822, -1, False), (84_186, -1, True), (84_186, 0, False)):
    check_that(f'15 y = 2199, {day} {ms}', label(0, BARREN, classes=[at(day, 7, ms=ms)], y=2199), SEVEN if there else NOTHING)
check_that('16 y = 2016 with an image of September 2017', label(0, BARREN, classes=[at(17_410, 7)], y=2016), NOTHING)
check_that('16 y = 2017 with it', label(0, BARREN, classes=[at(17_410, 7)], y=2017), SEVEN)


# ------------------------------------------------ water from images

def water(radar=(), classes=(), scenes=(), gap='skip', dry='drop', y=2022, zone=0, cloud=CODE):
    """Refusal, or the votes, `wet index`, label, last, states, distances, seasons."""
    found = answer({'question': 'water from images', 'y': y, 'zone': zone, 'cloud': cloud, 'gap': gap, 'dry': dry, 'radar': list(radar), 'scenes': all_numbers(scenes), 'classes': list(classes)})
    return found.get('refused') or tuple(found.values())


def votes(**arguments):
    return water(**arguments)[0]


WET, DRY = -20_000_000, -10_000_000
NONE, NO = [M] * 4, [0] * 4
RADAR = [at(19_180, WET), at(19_210, WET), at(19_240, WET), at(19_270, DRY)]
SEEN = [at(19_300, 0), at(19_330, 0), at(19_360, 4), at(19_390, 4), at(19_510, 0)]
check_that('17 example 34 from images', water(RADAR, SEEN, [at(19_200, 3, M, 2)]),
           ([1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1], 200_000, 3, 2, [2, 2, 1, 1], [0, 0, -1, 50_000], [1, 1, 0]))
check_that('17 with 0.1', water(RADAR, SEEN, [at(19_200, 11, M, 9)])[1:5], (100_000, 0, 4, [2, 2, 1, 2]))
check_that('18 no image', water(), (NONE + NO + NO, M, M, 1, [4, 5, 5, 5], [M] * 4, [M, 0, 0]))
check_that('18 no image, `stay`', water(dry='stay'), (NONE + NO + NO, M, 0, 0, [3, 1, 1, 0], [M, -1, -1, M], [M, 0, 0]))
check_that('19 November missing', votes(classes=[at(19_300, M)]), NONE + [M, 0, 0, 0] + NO)
check_that('19 missing beside water', votes(classes=[at(19_300, M), at(19_301, 0)]), NONE + [1, 0, 0, 0] + NO)
check_that('20 a tie of the radar', votes(radar=[at(19_180, WET), at(19_181, DRY)]), [0, M, M, M] + NO + NO)
check_that('20 two of three', votes(radar=[at(19_180, WET), at(19_181, DRY), at(19_182, WET)]), [1, M, M, M] + NO + NO)
check_that('20 a tie with water', votes(classes=[at(19_300, 4), at(19_301, 0)]), NONE + [1, 0, 0, 0] + NO)
check_that('20 three classes once', votes(classes=[at(19_300, 4), at(19_301, 1), at(19_302, 6)]), NONE + NO + NO)
check_that('21 the limit', votes(radar=[at(19_180, -16_000_001), at(19_210, -16_000_000), at(19_240, M)]), [1, 0, M, M] + NO + NO)
check_that('22 30 July ends', votes(radar=[at(19_204, WET, ms=-1)]), [1, M, M, M] + NO + NO)
check_that('22 31 July', votes(radar=[at(19_204, WET), at(19_205, WET, ms=-1)]), NONE + NO + NO)
check_that('22 1 August', votes(radar=[at(19_205, WET)]), [M, 1, M, M] + NO + NO)
FEBRUARY = NONE + [0, 0, 0, 1] + NO
check_that('23 27 February 2023', votes(classes=[at(19_416, 0, ms=-1)]), FEBRUARY)
check_that('23 28 February 2023', votes(classes=[at(19_416, 0)]), NONE + NO + NO)
check_that('23 28 February 2024', votes(classes=[at(19_781, 0)], y=2023), FEBRUARY)
check_that('23 29 February 2024', votes(classes=[at(19_782, 0)], y=2023), NONE + NO + NO)
check_that('23 27 and 28 February 2200', [votes(classes=[at(day, 0)], y=2199) for day in (84_063, 84_064)], [FEBRUARY, NONE + NO + NO])
check_that('24 330', votes(radar=[at(JULY - 1, WET, ms=1_110 * MINUTE)], zone=330), [1, M, M, M] + NO + NO)
check_that('25 29 and 30 June', [votes(classes=[at(day, 0)])[-1] for day in (19_537, 19_538)], [1, 0])
check_that('25 a scene of 30 June', water(scenes=[at(19_538, 3, M, 2)])[1], M)
check_that('26 radar in November, class in July', votes(radar=[at(19_300, WET)], classes=[at(19_180, 0)]), NONE + NO + NO)


# ------------------------------------------------ trees from images

def trees(y, classes=(), glc0=M, glc1=M, sat=M, zone=0, **more):
    """Refusal, or `world`, answer, reason, need, the three votes."""
    found = answer({'question': 'trees from images', 'y': y, 'glc0': glc0, 'glc1': glc1, 'sat': sat, 'last': 2022, 'from_world': 2015, 'from_sat': 2017,
                    'needs': [1, 2, 2], 'bands': 'all', 'gap': 'no', 'zone': zone, 'classes': list(classes), **more})
    return found.get('refused') or tuple(found[part] for part in ('world', 'answer', 'reason', 'need', 'products'))


check_that('27 30 June', trees(2022, [at(19_538, 1)], 10, 60, 13), (1, 1, 0, 2, [0, 1, 1]))
check_that('27 30 June ends', trees(2022, [at(19_539, 1, ms=-1)], 10, 60, 13), (1, 1, 0, 2, [0, 1, 1]))
check_that('27 1 July', trees(2022, [at(19_539, 1)], 10, 60, 13), (M, 0, 0, 2, [0, M, 1]))
check_that('27 30 June of y', trees(2022, [at(JULY, 1, ms=-1)], 10, 60, 13), (M, 0, 0, 2, [0, M, 1]))
check_that('28 a tie of 0 and 1', trees(2022, [at(19_200, 1), at(19_201, 0)], 60, 60, 13), (0, 1, 0, 2, [1, 0, 1]))
check_that('28 a tie of 1 and 4', trees(2022, [at(19_200, 4), at(19_201, 1)], 10, 60, 13), (1, 1, 0, 2, [0, 1, 1]))
check_that('29 World is out', trees(2014, [at(16_252, 1)], 60, 10), (1, 1, 0, 1, [1, OUT, OUT]))       # 1 July 2014
check_that('30 no image, `skip`', trees(2022, [], 10, 60, 13, gap='skip'), (M, 0, 0, 2, [0, M, 1]))
check_that('30 no image, `sure`', trees(2022, [], 10, 60, 13, gap='sure'), (M, M, 4, 2, [0, M, 1]))

# ------------------------------------------------ refusals
LATE = 10**13
check_that('31 a class outside every window', label(0, BUILT, classes=[at(5, 256)]), 'Class')
check_that('31 a start and a year', label(256, BUILT, y=1969), 'Label')
check_that('31 a step and a year', label(0, [([0], 4, 'equal', 6, 1, 'drop')], y=1969), 'Step')
check_that('31 a year and a zone', label(0, BUILT, y=2200, zone=841), 'Year')
check_that('32 a zone and a time', water(radar=[[-1, 0]], zone=-721), 'Zone')
check_that('32 a time and a value', water(radar=[[0, -10**12 - 1]], classes=[[LATE + 1, 0]]), 'Time')
check_that('32 the last time', votes(radar=[[LATE, 0]]), NONE + NO + NO)
check_that('32 a value and a class', water(scenes=[[0, 10**9 + 1, 0, 0]], classes=[[0, -1]]), 'Value')
check_that('32 VV at the end', votes(radar=[at(19_180, -10**12)]), [1, M, M, M] + NO + NO)
check_that('32 10,001 scenes and a time', water(scenes=[[-1, 0, 0, 0]] * 10_001), 'Size')
check_that('33 trees', [trees(1999), trees(2022, sat=256, zone=841), trees(2022, needs=[1, 2, 4], zone=841), trees(2022, [[0, 256]], zone=841), trees(2014, [[0, 256]])],
           ['Year', 'Class', 'Need', 'Zone', 'Class'])

# ------------------------------------------------ clouds
def greenness(*its_scenes, cloud=CODE):
    """`green` for scenes of 1 September 2022, each a share, `QA60`, band 4 and band 8."""
    found = label(4, [], [at(19_236, share, qa60, M, b4, b8) for share, qa60, b4, b8 in its_scenes], cloud=cloud)
    return found if isinstance(found, str) else found[2]


for share, qa60, expected in ((9_999_999, 0, 500_000), (10_000_000, 0, M), (M, 0, M), (0, 1_024, M), (0, 2_048, M), (0, 3_072, M), (0, M, M), (0, 1_023, 500_000), (0, 4_096, 500_000),
                              (100_000_001, 0, 'Value')):
    check_that(f'34 the section, {share} {qa60}', greenness((share, qa60, 1000, 3000)), expected)
check_that('34 `cloud` 0', [greenness((share, 0, 1000, 3000), cloud=0) for share in (0, 1, M)], [M, M, M])
check_that('34 `cloud` 0 and a share too large', greenness((100_000_001, 0, 1000, 3000), cloud=0), 'Value')
check_that('35 `cloud` 10^8', [greenness((share, 0, 1000, 3000), cloud=10**8) for share in (99_999_999, 10**8)], [500_000, M])
check_that('35 `cloud` 1', [greenness((share, 0, 1000, 3000), cloud=1) for share in (0, 1)], [500_000, M])
# 65,535 - 3,072 = 62,463; 5,120 = 4,096 + 1,024; 10,240 = 8,192 + 2,048
check_that('36 other bits', [greenness((0, qa60, 1000, 3000)) for qa60 in (512, 62_463, 65_535, 5_120, 10_240, 2_047)], [500_000, 500_000, M, M, M, M])
# 1 - 0 over 1 is 1,000,000; (5 - 3) / 8 = 250,000
check_that('37 the greenest is not seen', [greenness((*first, 0, 7), (0, 0, 3, 5)) for first in ((0, 0), (CODE, 0), (M, 0), (0, 2_048), (0, M))], [1_000_000] + [250_000] * 4)
# wet index (3 - 2) / 5, and (9 - 1) / 10 of a scene of 10%
check_that('38 water, without the wettest', water(RADAR, SEEN, [at(19_200, 3, M, 2), at(19_201, CODE, 0, 9, M, 1)])[1:4], (200_000, 3, 2))
check_that('38 water, clouds only', water(RADAR, SEEN, [at(19_200, 0, 1_024, 11, M, 9)])[1:5], (M, 3, 2, [2, 2, 1, 3]))
check_that('39 `cloud` outside its range', [greenness(cloud=cloud) for cloud in (-1, 10**8 + 1)], ['Value'] * 2)
check_that('39 a share or `QA60` outside its range', [greenness((share, qa60, 0, 0)) for share, qa60 in ((-1, 0), (-1, M), (0, -1), (M, -1), (0, 65_536), (10**8, 65_536))], ['Value'] * 6)
check_that('39 the ends of the ranges', greenness((10**8, 65_535, 0, 0)), M)
check_that('39 a band of a scene that does not count', greenness((M, M, 10**9 + 1, 0)), 'Value')
check_that('39 a time before `cloud`', water(scenes=[[-1, 0, 0, 0, 0, 0]], cloud=-1), 'Time')
check_that('39 `cloud` before a class', label(0, BUILT, classes=[at(5, 256)], cloud=-1), 'Value')
check_that('39 a step before `cloud`', label(0, [([0], 4, 'equal', 6, 1, 'drop')], cloud=-1), 'Step')
check_that('39 10,001 scenes that do not count', water(scenes=[[0, M, 0, 0, 0, 0]] * 10_001), 'Size')

print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
