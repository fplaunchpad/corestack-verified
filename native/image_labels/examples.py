"""The examples of rule_4.md and others at the ends of each range, with answers worked out from the words, and questions made by chance with the answers of
model.py. examples.py PROGRAM runs them all. Each stands as [case(name, question, answer)]; M is missing. The numbers in front of the names of the first group are
those of section 9."""
import datetime, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
from model import SIZE, ZONE, TIME, VALUE, CLASS, LEAST, RANGE, NEED, VOTE, LABEL, FIGURE, STEP, YEAR, NO, SKIP, SURE, ALL
asked = []; group = ''; M = None; D = 86_400_000; NOTHING = 2; BIG = 10 ** 12; MILLION = 10 ** 6; T = 10 ** 13
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def case(name, question, *answer): asked.append((group, name, text(question), text(answer)))
def flat(l): return [v for x in l for v in x]
def at(y, m, d, ms=0): return (datetime.date(y, m, d).toordinal() - 719_163) * D + ms

# {1 The formats, one function for each question}
def vote(v, *ranges): return [1, v, len(ranges), *flat(ranges)]
def count(votes, needs, gap): return [2, gap, len(votes), len(needs), *votes, *needs]
BELOW, MOST, ABOVE, LEAST_, EQUAL = range(5); STAY, DROP = 0, 1
def step(among, figure, test, limit, to, gap=STAY): return [len(among), *among, figure, test, limit, to, gap]
def steps(start, figures, *s): return [3, start, len(figures), len(s), *figures, *flat(s)]
def nearest(series, centres, leave=(10,), least=3): return [4, len(series), len(centres), len(leave), least, *series, *leave, *flat((c, *v) for c, v in centres)]
def water(radar, wet, index=200_000, gap=SKIP, dry=DROP): return [5, gap, dry, index, *radar, *wet]
def of_trees(y, glc0, glc1, sat=8, last=2022, from_world=2015, from_sat=2017, needs=(1, 2, 2), bands=ALL, gap=NO): return [y, glc0, glc1, sat, last, from_world, from_sat, *needs, bands, gap]
def trees(y, glc0, glc1, world=M, sat=8, **more): return [6, *of_trees(y, glc0, glc1, sat, **more), world]
# An image of Sentinel-2 is a time, the share of clouds, QA60 and three bands. One that is written with four words has no cloud: a share of 0 and QA60 0.
def full(scenes): return [v for x in scenes for v in (x if len(x) == 6 else (x[0], 0, 0, *x[1:]))]
CLOUD = 10_000_000
def label(y, start, given, s, scenes, world, zone=0, cloud=CLOUD): return [7, y, zone, cloud, len(given), len(s), len(scenes), len(world), start, *given, *flat(s), *full(scenes), *flat(world)]
def water_of(y, radar, scenes, world, zone=0, gap=SKIP, dry=DROP, cloud=CLOUD): return [8, gap, dry, y, zone, cloud, len(radar), len(scenes), len(world), *flat(radar), *full(scenes), *flat(world)]
def trees_of(y, glc0, glc1, world, sat=8, zone=0, **more): return [9, *of_trees(y, glc0, glc1, sat, **more), zone, len(world), *flat(world)]
# The settings of the code for 171 in the year y: Dynamic World votes in every year, and from 2015 on two have to say yes when two or three products vote.
def of_code(y): return dict(from_world=2000, needs=(1, 1 if y < 2015 else 2, 2))
# The tables of section 6: 87 on slope and green, 88 on usual, wet index and green, 89 and 90 on usual.
CROPS = [step([5], 1, LEAST_, 30 * MILLION, 6), step([5], 2, BELOW, 150_000, 7), step([6], 2, BELOW, 300_000, 7)]
BUILT = [step([0], 1, EQUAL, 6, 1, DROP), step([1], 2, ABOVE, 250_000, 0), step([1], 3, ABOVE, 500_000, 0)]; BARE = [step([0], 1, EQUAL, 7, 7, DROP)]; SHRUBS = [step([8], 1, EQUAL, 5, 12)]

def words():
    """The examples of the rule, by their numbers there."""
    global group; group = 'rule 4'
    for v, w in ((-16_000_001, 1), (-16_000_000, 0), (0, 0), (M, M)): case(f'1 {v}', vote(v, (-BIG, -16_000_001)), 0, w)
    for v, w in ((50, 0), (51, 1), (92, 1), (93, 0)): case(f'2 {v}', vote(v, (51, 92)), 0, w)
    for v, w in ((6, 1), (7, 0), (13, 1)): case(f'3 {v}', vote(v, (6, 6), (13, 13)), 0, w)
    case('4 no range', vote(1), SIZE); case('4 a range 2 to 1', vote(1, (2, 1)), RANGE); case('4 and too large', vote(BIG + 1, (2, 1)), RANGE); case('4 too large', vote(BIG + 1, (1, 2)), VALUE); case('4 overlap', vote(3, (1, 4), (3, 9)), 0, 1)
    three = [3] * 4; gaps = (NO, SKIP, SURE, ALL)
    for g in gaps: case(f'5 gap {g}', count([1, 1, 1, 0], three, g), 0, 1, 0, 3, 1, 0, 3)
    for g, v, why in ((NO, 0, 0), (SKIP, 0, 0), (SURE, M, 4), (ALL, M, 3)): case(f'6 gap {g}', count([1, 1, 0, M], three, g), 0, v, why, 2, 1, 1, 3)
    case('7', count([1, 1, M, M], three, SKIP), 0, 0, 0, 2, 0, 2, 3); case('7 other needs', count([1, 1, M, M], [1, 2, 2, 3], SKIP), 0, 1, 0, 2, 0, 2, 2); case('8', count([1, 0, 0, M], three, SURE), 0, 0, 0, 1, 2, 1, 3)
    for g, v, why in ((NO, 1, 0), (SKIP, 1, 0), (SURE, 1, 0), (ALL, M, 3)): case(f'9 gap {g}', count([1, 1, 1, M], three, g), 0, v, why, 3, 0, 1, 3)
    for g, v, why, k in ((NO, 0, 0, 3), (SKIP, M, 2, M), (SURE, M, 4, 3), (ALL, M, 3, 3)): case(f'10 gap {g}', count([M] * 4, three, g), 0, v, why, 0, 0, 4, k)
    for g in gaps: case(f'11 gap {g}', count([], [], g), 0, M, 1, 0, 0, 0, M)
    case('12', count([M] * 4, [5] * 4, SURE), 0, 0, 0, 0, 0, 4, 5); case('13 101 votes', count([1] * 101, [1] * 101, NO), SIZE); case('13 two needs', count([1], [1, 1], NO), SIZE); case('13 vote 2, need 0', count([2], [0], NO), NEED); case('13 vote 2, need 1', count([2], [1], NO), VOTE)
    case('13 100 votes', count([1] * 100, [100] * 100, NO), 0, 1, 0, 100, 0, 0, 100)
    deg = MILLION
    def crops(name, start, slope, green, *w): case(name, steps(start, [slope, green], *CROPS), 0, *w)
    crops('14', 5, 30 * deg, 200_000, 7, 3, 2, 0, 0, M, 2, -100_000); crops('15', 5, 30 * deg - 1, 200_000, 5, 0, 1, -1, 1, 50_000, 0, M)
    crops('16', 5, 10 * deg, 149_999, 7, 2, 1, -20 * deg, 2, -1, 0, M); crops('16 at the limit', 5, 10 * deg, 150_000, 5, 0, 1, -20 * deg, 1, 0, 0, M)
    crops('17', 6, 45 * deg, 300_000, 6, 0, 0, M, 0, M, 1, 0); crops('17 below', 6, 45 * deg, 299_999, 7, 3, 0, M, 0, M, 2, -1)
    crops('18 no slope', 5, M, 200_000, 5, 0, 3, M, 1, 50_000, 0, M); crops('18 no green', 5, 30 * deg, M, 6, 1, 2, 0, 0, M, 3, M); crops('18 start 7', 7, 45 * deg, 900_000, 7, 0, 0, M, 0, M, 0, M); crops('18 start M', M, 45 * deg, 900_000, M, 0, 5, M, 5, M, 5, M)
    def built(name, usual, wet, green, *w): case(name, steps(0, [usual, wet, green], *BUILT), 0, *w)
    built('19', 6, 250_000, 500_000, 1, 1, 2, 0, 1, 0, 1, 0); built('19 wet', 6, 250_001, 900_000, 0, 2, 2, 0, 2, 1, 0, M); built('19 green', 6, M, 500_001, 0, 3, 2, 0, 3, M, 2, 1); built('19 both M', 6, M, M, 1, 1, 2, 0, 3, M, 3, M)
    built('20 usual 5', 5, 0, 0, 0, 0, 1, -1, 0, M, 0, M); built('20 usual M', M, 0, 0, M, 1, 4, M, 5, M, 5, M)
    for u, *w in ((7, 7, 1, 2, 0), (6, 0, 0, 1, -1), (M, M, 1, 4, M)): case(f'21 usual {u}', steps(0, [u], *BARE), 0, *w)
    for start, u, *w in ((8, 5, 12, 1, 2, 0), (9, 5, 9, 0, 0, M), (8, M, 8, 0, 3, M), (12, 5, 12, 0, 0, M)): case(f'22 {start} with {u}', steps(start, [u], *SHRUBS), 0, *w)
    for start, x, *w in ((3, 149_999, 0, 1, 2, -1), (3, 150_000, 3, 0, 1, 0), (3, M, 3, 0, 3, M), (0, -900_000, 0, 0, 0, M)): case(f'23 {start} with {x}', steps(start, [x], step([2, 3, 4], 1, BELOW, 150_000, 0)), 0, *w)
    for t, w in ((BELOW, 8), (MOST, 12), (ABOVE, 8), (LEAST_, 12), (EQUAL, 12)): case(f'24 test {t}', steps(8, [5], step([8], 1, t, 5, 12)), 0, w, int(w == 12), 1 + (w == 12), 0)
    case('25', steps(4, []), 0, 4, 0); case('26', steps(5, [1], step([5], 1, EQUAL, 1, 5)), 0, 5, 1, 2, 0); none = step([], 1, BELOW, 0, 0)
    case('27 size', steps(256, [0] * 101), SIZE); case('27 label', steps(256, [BIG + 1]), LABEL); case('27 figure', steps(5, [BIG + 1], none), FIGURE); case('27 step', steps(5, [1], none), STEP); case('27 figure 2 of 1', steps(5, [1], step([5], 2, BELOW, 0, 0)), STEP)
    case('27 the largest distance', steps(5, [BIG], step([5], 1, ABOVE, -BIG, 6)), 0, 6, 1, 2, 2 * BIG)
    A, B, C, E = (8, (2, 4, 5)), (9, (2, 4, 7)), (8, (0, 4, 6)), (10, (2, 4, 6)); s = (2, 4, 6)
    case('28', nearest(s, [A, B, C, E]), 0, 8, 0, 1, 1, 9, 1, 3); case('28 leave 12', nearest(s, [A, B, C, E], (12,)), 0, 10, 0, 4, 0, 8, 1, 3); case('28 B before A', nearest(s, [B, A]), 0, 9, 0, 1, 1, 8, 1, 3)
    case('29', nearest((2, M, 6), [A, B, C, E]), 0, M, 1, M, M, M, M, 2); case('29 least 2', nearest((2, M, 6), [A, B, C, E], least=2), 0, 8, 0, 1, 1, 9, 1, 2); case('29 all M', nearest((M,) * 3, [A, B, C, E], least=1), 0, M, 1, M, M, M, M, 0)
    X = [(9, (2, M, 7)), (8, (2, 4, 0))]; case('30', nearest(s, X), 0, 8, 0, 2, 36, M, M, 3); case('30 least 2', nearest((2, M, 6), X, least=2), 0, 9, 0, 1, 1, 8, 36, 2)
    case('31 no centre', nearest(s, []), 0, M, 2, M, M, M, M, 3); case('31 one left out', nearest(s, [E]), 0, M, 2, M, M, M, M, 3); case('32', nearest([MILLION] * 1000, [(1, [-MILLION] * 1000)]), 0, 1, 0, 1, 4 * 10 ** 15, M, M, 1000)
    case('33 size', nearest([], []), SIZE); case('33 class', nearest([MILLION + 1], [(256, [0])], least=1), CLASS); case('33 value', nearest([MILLION + 1], [], least=1), VALUE); case('33 value, least', nearest([MILLION + 1], [], least=2), VALUE); case('33 least', nearest([1], [], least=2), LEAST)
    O = [0] * 4; I = [1] * 4; N = [M] * 4; two = [1, 1, 0, 0]
    case('34', water([1, 1, 1, 0], [1, 1, 0, 0, 0, 0, 0, 1]), 0, 1, 1, 0, 3, 2, 2, 0, 2, 0, 1, -1, 1, 50_000); case('35 rabi', water(O, two + O), 0, 0, 1, 0, 3, 2, 1, -1, 2, 0, 1, -1, 1, 50_000); case('35 zaid', water(O, O + [0, 0, 1, 1]), 0, 0, 0, 1, 4, 3, 1, -1, 1, -1, 2, 0, 1, 50_000)
    case('36', water(N, I + I), 0, M, 1, 1, M, 1, 4, M, 5, M, 5, M, 5, M); case('36 stay', water(N, I + I, dry=STAY), 0, M, 1, 1, 4, 3, 3, M, 2, 0, 2, 0, 1, 50_000)
    case('37', water([1, 1, M, M], O + O), 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M); case('37 sure', water([1, 1, M, M], O + O, gap=SURE), 0, M, 0, 0, M, 1, 4, M, 5, M, 5, M, 5, M)
    case('38', water(I, N + N, 100_000), 0, 1, M, M, 0, 4, 2, 0, 3, M, 3, M, 2, -50_000); case('38 no index', water(I, two + O, M), 0, 1, 1, 0, 3, 2, 2, 0, 2, 0, 1, -1, 3, M); case('39', water([2, 0, 0, 0], O + O, BIG + 1), VOTE); case('39 figure', water(O, O + O, BIG + 1), FIGURE); X = 2
    case('40 2014', trees(2014, 60, 10), 0, 1, X, X, 1, 0, 1, 0, 0, 1); case('40 2015', trees(2015, 60, 10, 5), 0, 1, 0, X, 0, 0, 1, 1, 0, 2); case('40 world 1', trees(2015, 60, 10, 1), 0, 1, 1, X, 1, 0, 2, 0, 0, 2)
    for g, v, why, k in ((NO, 0, 0, 2), (SKIP, 1, 0, 1), (SURE, M, 4, 2)): case(f'41 gap {g}', trees(2015, 60, 60, M, gap=g), 0, 1, M, X, v, why, 1, 0, 1, k)
    case('42 2017', trees(2017, 60, 60, 1), 0, 1, 1, 0, 1, 0, 2, 1, 0, 2); case('42 sat 13', trees(2017, 10, 10, 4, 13), 0, 0, 0, 1, 0, 0, 1, 2, 0, 2); case('42 2022', trees(2022, 10, 60, 1, 13), 0, 0, 1, 1, 1, 0, 2, 1, 0, 2)
    case('42 2023', trees(2023, 60, 60, 1), 0, X, 1, 0, 0, 0, 1, 1, 0, 2); case('42 2023, sat 6', trees(2023, 60, 60, 1, 6), 0, X, 1, 1, 1, 0, 2, 0, 0, 2)
    case('43', trees(2014, 60, M), 0, M, X, X, 0, 0, 0, 0, 1, 1); case('43 bands sure', trees(2014, 60, M, bands=SURE), 0, 1, X, X, 1, 0, 1, 0, 0, 1); case('43 both sure', trees(2014, 10, M, bands=SURE, gap=SURE), 0, M, X, X, M, 4, 0, 0, 1, 1)
    case('44', trees(2014, 60, 60, last=2010), 0, X, X, X, M, 1, 0, 0, 0, M); case('44 year', trees(1999, 256, 10), YEAR); case('44 sat', trees(2014, 60, 60, M, 256), CLASS); case('44 world', trees(2014, 60, 60, 256), CLASS); case('44 need', trees(2014, 60, 60, needs=(1, 2, 4)), NEED)

def of_images():
    """Entries 88 to 92 and 171 from images. A day is 86,400,000 thousandths of a second."""
    global group; group = 'images'; y0, y1 = at(2022, 7, 1), at(2023, 6, 30); d = at(2022, 9, 1)
    # Bands 3, 4 and 8. The wet index is (b3 - b8) / (b3 + b8), green (b8 - b4) / (b8 + b4).
    S = [(d, 1000, 1500, 3000), (d + D, 1500, 2000, 1000)]; six = [(d, 6), (d, 6), (d, 0)]
    # Wet: -500,000 and 200,000. Green: 333,333 and -333,333.
    case('88', label(2022, 0, [], BUILT, S, six), 0, 6, 200_000, 333_333, 1, 1, 2, 0, 1, -50_000, 1, -166_667); case('88 and rounding down', label(2022, 0, [], BUILT, S[1:], six), 0, 6, 200_000, -333_333, 1, 1, 2, 0, 1, -50_000, 1, -833_333)
    case('88 no image', label(2022, 0, [], BUILT, [], []), 0, M, M, M, M, 1, 4, M, 5, M, 5, M); case('88 no scene', label(2022, 0, [], BUILT, [], six), 0, 6, M, M, 1, 1, 2, 0, 3, M, 3, M); case('88 only M', label(2022, 0, [], BUILT, [(d, M, 1, M), (d, 1, M, M)], [(d, M)]), 0, M, M, M, M, 1, 4, M, 5, M, 5, M)
    case('88 two bands of three', label(2022, 0, [], BUILT, [(d, M, 1, 3), (d, 1, M, 3)], six), 0, 6, -500_000, 500_000, 1, 1, 2, 0, 1, -750_000, 1, 0); case('88 a band below 0', label(2022, 0, [], BUILT, [(d, -1, 1, 3), (d, 3, -1, 3), (d, 3, 0, -3)], six), 0, 6, 0, 500_000, 1, 1, 2, 0, 1, -250_000, 1, 0)
    case('88 bands of 0', label(2022, 0, [], BUILT, [(d, 0, 0, 0)], six), 0, 6, 0, 0, 1, 1, 2, 0, 1, -250_000, 1, -500_000); case('88 only below 0', label(2022, 0, [], BUILT, [(d, 1, 3, 1), (d, 1, 5, 2)], six), 0, 6, 0, -428_571, 1, 1, 2, 0, 1, -250_000, 1, -928_571)
    case('88 the green limit', label(2022, 0, [], BUILT, [(d, 1, 1, 3)], six), 0, 6, -500_000, 500_000, 1, 1, 2, 0, 1, -750_000, 1, 0); case('88 above it', label(2022, 0, [], BUILT, [(d, 1, 249_999, 750_001)], six), 0, 6, -999_997, 500_002, 0, 3, 2, 0, 1, -1_249_997, 2, 2)
    # The year begins on 1 July and ends in front of 30 June, by the clock of the zone.
    for t, u in ((y0, 6), (y0 - 1, M), (y1 - 1, 6), (y1, M)): case(f'88 time {t - y0}', label(2022, 0, [], [], [(t, 1, 1, 3)], [(t, 6)]), 0, u, *((-500_000, 500_000) if u else (M, M)), 0, 0)
    for t, u in ((y0 - 330 * 60_000, 6), (y0 - 330 * 60_000 - 1, M), (y1 - 330 * 60_000 - 1, 6), (y1 - 330 * 60_000, M)): case(f'88 zone 330, time {t - y0}', label(2022, 0, [], [], [(t, 1, 1, 3)], [(t, 6)], 330), 0, u, *((-500_000, 500_000) if u else (M, M)), 0, 0)
    case('89', label(2022, 0, [], BARE, [], [(d, 7), (d, 9), (d, 7)]), 0, 7, M, M, 7, 1, 2, 0); case('89 a tie', label(2022, 0, [], BARE, [], [(d, 7), (d, 6)]), 0, 6, M, M, 0, 0, 1, -1); case('89 no class', label(2022, 0, [], BARE, [], [(d, M)]), 0, M, M, M, M, 1, 4, M)
    case('90', label(2022, 8, [], SHRUBS, [], [(d, 5)]), 0, 5, M, M, 12, 1, 2, 0); case('90 no image', label(2022, 8, [], SHRUBS, [], []), 0, M, M, M, 8, 0, 3, M)
    C = [step([5], 4, LEAST_, 30 * MILLION, 6), step([5], 3, BELOW, 150_000, 7), step([6], 3, BELOW, 300_000, 7)]; case('87, the slope given', label(2022, 5, [30 * MILLION], C, [(d, 1, 2, 3)], []), 0, M, -500_000, 200_000, 7, 3, 2, 0, 0, M, 2, -100_000)
    # Water. Months are said by their numbers from July on.
    mid = [at(2022, 7 + k, 10) for k in range(6)] + [at(2023, k, 10) for k in range(1, 7)]; low, high = -16_000_001, -16_000_000; wetscene = [(d, 3, 1, 1)]
    r = [(mid[0], low), (mid[1], low), (mid[2], low), (mid[3], high)]; w = [(mid[k], 0 if k in (4, 5) else 1) for k in range(4, 12)]
    case('91', water_of(2022, r, wetscene, w), 0, 1, 1, 1, 0, 1, 1, *[0] * 6, 500_000, 1, 1, 0, 3, 2, 2, 0, 2, 0, 1, -1, 1, 350_000); case('92', water_of(2022, r, [(d, 1, 1, 1)], w), 0, 1, 1, 1, 0, 1, 1, *[0] * 6, 0, 1, 1, 0, 0, 4, 2, 0, 2, 0, 1, -1, 2, -150_000)
    case('91 nothing', water_of(2022, [], [], []), 0, *[M] * 4, *[0] * 8, M, M, 0, 0, M, 1, 4, M, 5, M, 5, M, 5, M); case('91 nothing, stay', water_of(2022, [], [], [], dry=STAY), 0, *[M] * 4, *[0] * 8, M, M, 0, 0, 0, 0, 3, M, 1, -1, 1, -1, 0, M)
    case('91 only M', water_of(2022, [(t, M) for t in mid], [], [(t, M) for t in mid], dry=STAY), 0, *[M] * 13, *[M] * 3, 0, 0, 3, M, 3, M, 3, M, 0, M)
    a = [(mid[0], low), (mid[0], high), (mid[1], low), (mid[1], high), (mid[1], low), (mid[2], M), (mid[2], low), (mid[3], BIG), (mid[3], -BIG), (mid[3], -BIG)]
    b = [(mid[4], 0), (mid[4], 5), (mid[5], 0), (mid[5], 5), (mid[5], 5), (mid[6], 4), (mid[6], 0), (mid[6], 4), (mid[6], 0), (mid[7], 1), (mid[7], 2), (mid[7], 3), (mid[7], 0), (mid[8], M), (mid[8], 0), (mid[9], 255), (mid[10], M)]
    case('ties: none of the radar is water, and each of Dynamic World with water', water_of(2022, a, [], b), 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, M, 0, M, 1, 1, 0, 3, 2, 2, 0, 2, 0, 1, -1, 3, M)
    names = [31, 31, 30, 31, 30, 31, 31, 28, 31, 30, 31, 30]
    for k in range(12):  # each month without its last day
        y, m = (2022, 7 + k) if k < 6 else (2023, k - 5); first, end = at(y, m, 1), at(y, m, names[k]); one = [M] * 4 + [0] * 8; one[k] = 1; none = [M] * 4 + [0] * 8
        for name, t, v in (('first', first, one), ('before', first - 1, none), ('last', end - 1, one), ('behind', end, none)):
            im = [(t, low)] if k < 4 else [(t, 0)]; q = water_of(2022, im if k < 4 else [], [], [] if k < 4 else im, dry=STAY); kharif = (0 if v[k] == 1 else M) if k < 4 else M; case(f'month {k}, {name}', q, 0, *v, M, kharif, 0, 0, 0, 0, *((1, -1) if kharif == 0 else (3, M)), 1, -1, 1, -1, 0, M)
    f = at(2024, 2, 29); case('February 2024', water_of(2023, [], [], [(f - 1, 0)]), 0, *[M] * 4, 0, 0, 0, 1, *[0] * 4, M, M, 0, 0, M, 1, 4, M, 5, M, 5, M, 5, M); case('29 February', water_of(2023, [], [], [(f, 0)]), 0, *[M] * 4, *[0] * 8, M, M, 0, 0, M, 1, 4, M, 5, M, 5, M, 5, M)
    # Clouds: the examples of section 8b, and the same images for the wet index of question 8. Band 3 is 1,000 too, so that index is -500,000.
    for c, q, s in ((9_999_999, 0, 1), (10_000_000, 0, 0), (M, 0, 0), (0, 1024, 0), (0, 2048, 0), (0, 3072, 0), (0, M, 0), (0, 1023, 1), (0, 4096, 1), (0, 65_535, 0), (0, 62_463, 1), (0, 5120, 0), (0, 6144, 0), (0, 32_768 + 1024, 0), (M, M, 0), (10_000_000, 1024, 0)):
        x = (d, c, q, 1000, 1000, 3000); case(f'share {c}, QA60 {q}', label(2022, 0, [], [], [x], []), 0, M, *((-500_000, 500_000) if s else (M, M)), 0, 0); case(f'water, share {c}, QA60 {q}', water_of(2022, [], [x], [], dry=STAY), 0, *[M] * 4, *[0] * 8, *((-500_000, M, 0, 0, 0, 0, 3, M, 1, -1, 1, -1, 0, M) if s else (M, M, 0, 0, 0, 0, 3, M, 1, -1, 1, -1, 0, M)))
        case(f'share {c}, QA60 {q}, limit 0', label(2022, 0, [], [], [x], [], cloud=0), 0, M, M, M, 0, 0); case(f'water, share {c}, QA60 {q}, limit 0', water_of(2022, [], [x], [], dry=STAY, cloud=0), 0, *[M] * 4, *[0] * 8, M, M, 0, 0, 0, 0, 3, M, 1, -1, 1, -1, 0, M)
    case('a cloudy image hides no other', label(2022, 0, [], [], [(d, 0, 1024, 9, 0, 1), (d, 1, 0, 1, 1, 3), (d, CLOUD, 0, 9, 0, 1)], []), 0, M, -500_000, 500_000, 0, 0); case('only cloudy images: 88 checks neither limit', label(2022, 0, [], BUILT, [(d, 0, 2048, 9, 0, 1), (d, M, 0, 9, 0, 1)], six), 0, 6, M, M, 1, 1, 2, 0, 3, M, 3, M)
    # Trees. This year has 30 June.
    case('171', trees_of(2017, 60, 10, [(d - 1826 * D, 1)]), 0, 1, 1, 1, 0, 1, 0, 2, 1, 0, 2); case('171 no image', trees_of(2015, 60, 60, []), 0, M, 1, M, 2, 0, 0, 1, 0, 1, 2); case('171 a tie', trees_of(2015, 60, 60, [(at(2015, 8, 1), 1), (at(2015, 8, 1), 0)]), 0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 2)
    for t, c in ((at(2016, 7, 1) - 1, 1), (at(2016, 7, 1), M), (at(2015, 7, 1), 1), (at(2015, 7, 1) - 1, M)): case(f'171 time {t}', trees_of(2015, 60, 60, [(t, 1)]), 0, c, 1, c, 2, *((1, 0, 2, 0, 0, 2) if c else (0, 0, 1, 0, 1, 2)))
    # 171 with the settings of the code: the class of Dynamic World, its vote and that of IndiaSat, the label, the reason, yes, no, missing and the need. The images are of 28 June.
    for y, a, b, sat, c, *w in ((2014, 10, 10, 6, 1, 1, 2, 1, 0, 1, 1, 0, 1), (2014, M, M, 6, 1, 1, 2, 1, 0, 1, 0, 1, 1), (2014, 60, 10, 6, 4, 0, 2, 1, 0, 1, 1, 0, 1), (2014, 60, 10, 6, M, M, 2, 1, 0, 1, 0, 1, 1), (2014, 10, 10, 6, M, M, 2, 0, 0, 0, 1, 1, 1),
                                (2004, 60, 10, M, M, M, 2, 1, 0, 1, 0, 1, 1), (2015, 10, 10, 6, 1, 1, 2, 0, 0, 1, 1, 0, 2), (2015, 60, 10, 6, 1, 1, 2, 1, 0, 2, 0, 0, 2), (2016, 60, 10, 6, 4, 0, 2, 0, 0, 1, 1, 0, 2),
                                (2017, 10, 10, 6, 1, 1, 1, 1, 0, 2, 1, 0, 2), (2022, 60, 60, 8, 1, 1, 0, 1, 0, 2, 1, 0, 2), (2023, 60, 60, 6, 1, 1, 1, 1, 0, 2, 0, 0, 2), (2023, 60, 60, 6, 4, 0, 1, 0, 0, 1, 1, 0, 2)):
        glc = 2 if y == 2023 else M if a is M else int(60 in (a, b)); case(f'171 in {y} as the code has it', trees_of(y, a, b, [(at(y + 1, 6, 28), c)], sat, **of_code(y)), 0, c, glc, *w)
    case('GLC and IndiaSat, the second need', trees(2014, 60, 10, sat=6, from_world=2200, from_sat=2000, needs=(1, 2, 3)), 0, 1, 2, 1, 1, 0, 2, 0, 0, 2)
    case('171 world is out', trees_of(2014, 60, 60, [(at(2014, 8, 1), 1)]), 0, 1, 1, 2, 2, 1, 0, 1, 0, 0, 1)

def ends():
    """Each range at its ends, with answers that depend on it, and lists of 0 to 3 things."""
    global group; group = 'ends of ranges'; B = BIG
    for v, w in ((B, (0, 1)), (-B, (0, 1)), (B + 1, (VALUE,)), (-B - 1, (VALUE,))): case(f'vote, figure {v}', vote(v, (-B, B)), *w)
    for p, q, w in ((-B, B, (0, 1)), (-B - 1, B, (RANGE,)), (-B, B + 1, (RANGE,)), (B + 1, B + 2, (RANGE,)), (-B - 2, -B - 1, (RANGE,)), (0, 0, (0, 1)), (1, 0, (RANGE,)), (-1, -1, (0, 0)), (1, 1, (0, 0))): case(f'vote, range {p} {q}', vote(0, (p, q)), *w)
    for n in (1, 2, 3, 19, 20): r = [(10 * i, 10 * i + 1) for i in range(n)]; case(f'vote, the last of {n}', vote(10 * n - 9, *r), 0, 1); case(f'vote, between {n}', vote(10 * n - 11, *r), 0, 0); case(f'vote, the last of {n} is bad', vote(0, *r[:-1], (1, 0)), RANGE)
    case('vote, 21 ranges', vote(0, *[(0, 0)] * 21), SIZE); case('vote, one end each', vote(0, (0, 5), (-5, 0)), 0, 1); case('a vote for M in every range', vote(M, (-B, B)), 0, M)
    for k, w in ((1, 0), (100, 0), (0, NEED), (101, NEED), (-1, NEED)): case(f'need {k}', count([1], [k], NO), *((0, int(k == 1), 0, 1, 0, 0, k) if not w else (w,)))
    for v in (-1, 2, 3): case(f'the vote {v}', count([0, v], [1, 1], NO), VOTE)
    for n in (1, 2, 3, 99, 100):
        case(f'{n} votes, the need is the last', count([1] * n, [1] * (n - 1) + [n], ALL), 0, 1, 0, n, 0, 0, n); case(f'{n} votes, one more needed', count([1] * n, [1] * (n - 1) + [min(n + 1, 100)], ALL), 0, int(n == 100), 0, n, 0, 0, min(n + 1, 100))
        case(f'{n} votes, the last is bad', count([1] * (n - 1) + [2], [1] * n, NO), VOTE); case(f'{n} needs, the last is bad', count([1] * n, [1] * (n - 1) + [0], NO), NEED)
    case('no vote, one need', count([], [1], NO), SIZE); case('101 needs for 100', count([1] * 100, [1] * 101, NO), SIZE)
    # More yes votes take a label away when a missing one begins to count and the need rises by more than one.
    case('skip, 1 M', count([1, M], [1, 3], SKIP), 0, 1, 0, 1, 0, 1, 1); case('skip, 1 1', count([1, 1], [1, 3], SKIP), 0, 0, 0, 2, 0, 0, 3)
    for v, w in ((0, 0), (1, 1), (M, 1)): case(f'sure, one is enough, {v}', count([0, v], [1, 1], SURE), 0, *((M, 4) if v is M else (w, 0)), int(v == 1), 1 + (v == 0), int(v is M), 1)
    case('sure, the need is what is missing', count([M, M], [2, 2], SURE), 0, M, 4, 0, 0, 2, 2); case('sure, the need is one more', count([M, M], [2, 3], SURE), 0, 0, 0, 0, 0, 2, 3); case('sure, enough', count([1, M], [1, 1], SURE), 0, 1, 0, 1, 0, 1, 1); case('skip, only no', count([0, M], [1, 2], SKIP), 0, 0, 0, 0, 1, 1, 1)
    # Steps.
    one = step([0], 1, EQUAL, 0, 9)
    for v, w in ((0, (0, 9, 1, 2, 0)), (255, (0, 255, 0, 0, M)), (-1, (LABEL,)), (256, (LABEL,)), (M, (0, M, 0, 5, M))): case(f'start {v}', steps(v, [0], one), *w)
    for v, w in ((B, 0), (-B, 0), (B + 1, FIGURE), (-B - 1, FIGURE)): case(f'figure {v}', steps(0, [v], one), *((0, 0, 0, 1, v) if not w else (w,)))
    for v, w in ((B, 0), (-B, 0), (B + 1, STEP), (-B - 1, STEP)): case(f'limit {v}', steps(0, [0], step([0], 1, EQUAL, v, 9)), *((0, 0, 0, 1, -v) if not w else (w,)))
    for v, w in ((0, 0), (255, 0), (256, STEP), (-1, STEP)): case(f'to {v}', steps(0, [0], step([0], 1, EQUAL, 0, v)), *((0, v, 1, 2, 0) if not w else (w,))); case(f'among {v}', steps(max(0, min(v, 255)), [0], step([v], 1, EQUAL, 0, 9)), *((0, 9, 1, 2, 0) if not w else (w,)))
    for n in (1, 2, 3, 255, 256): l = [7] * (n - 1); case(f'the last of {n} labels', steps(5, [0], step(l + [5], 1, EQUAL, 0, 9)), 0, 9, 1, 2, 0); case(f'the last of {n} labels is bad', steps(5, [0], step(l + [256], 1, EQUAL, 0, 9)), STEP); case(f'none of {n} labels', steps(5, [0], step(l + [6], 1, EQUAL, 0, 9)), 0, 5, 0, 0, M)
    case('257 labels', steps(5, [0], step([5] * 257, 1, EQUAL, 0, 9)), STEP); case('a label twice', steps(5, [0], step([5, 5], 1, EQUAL, 0, 9)), 0, 9, 1, 2, 0)
    for n in (1, 2, 3, 99, 100): case(f'the last of {n} figures', steps(0, [5] * (n - 1) + [0], step([0], n, EQUAL, 0, 9)), 0, 9, 1, 2, 0); case(f'figure {n + 1} of {n}', steps(0, [0] * n, step([0], n + 1, EQUAL, 0, 9)), STEP); case(f'figure {n} is bad', steps(0, [0] * (n - 1) + [B + 1], one), FIGURE)
    case('figure 0', steps(0, [0], step([0], 0, EQUAL, 0, 9)), STEP); case('figure -1', steps(0, [0], step([0], -1, EQUAL, 0, 9)), STEP); case('a step without figures', steps(0, [], one), STEP); case('101 figures', steps(0, [0] * 101), SIZE); case('101 steps', steps(0, [0], *[one] * 101), SIZE)
    for n in (1, 2, 3, 99, 100): up = [step([i], 1, EQUAL, 0, i + 1) for i in range(n)]; case(f'{n} steps, each once', steps(0, [0], *up), 0, n, n, *[2, 0] * n); case(f'{n} steps, backwards', steps(0, [0], *up[::-1]), 0, 1, n, *[0, M] * (n - 1), 2, 0); case(f'{n} steps, the last is bad', steps(0, [0], *up[:-1], step([0], 1, EQUAL, 0, 256)), STEP)
    for t, name in enumerate(('below', 'most', 'above', 'least', 'equal')):
        for v in (-6, -5, -4): yes = (v < -5, v <= -5, v > -5, v >= -5, v == -5)[t]; case(f'{name}, {v} and -5', steps(1, [v], step([1], 1, t, -5, 2)), 0, 2 if yes else 1, int(yes), 1 + yes, v + 5)
    case('a dropped label stays dropped', steps(1, [M, 0], step([1], 1, EQUAL, 0, 2, DROP), step([1, 2], 2, EQUAL, 0, 3)), 0, M, 1, 4, M, 5, M); case('a missing figure is no 0', steps(1, [M], step([1], 1, LEAST_, -B, 2)), 0, 1, 0, 3, M); case('not asked before missing', steps(2, [M], step([1], 1, EQUAL, 0, 3, DROP)), 0, 2, 0, 0, M)
    case('there and back', steps(0, [0], one, step([9], 1, EQUAL, 0, 0), step([9], 1, EQUAL, 0, 7)), 0, 0, 2, 2, 0, 2, 0, 0, M)
    # Centres.
    for v, w in ((MILLION, 0), (-MILLION, 0), (MILLION + 1, VALUE), (-MILLION - 1, VALUE)): case(f'series {v}', nearest([v], [(1, [0])], (), 1), *((0, 1, 0, 1, 10 ** 12, M, M, 1) if not w else (w,))); case(f'centre {v}', nearest([0], [(1, [v])], (), 1), *((0, 1, 0, 1, 10 ** 12, M, M, 1) if not w else (w,)))
    for v, w in ((0, 0), (255, 0), (-1, CLASS), (256, CLASS)): case(f'class {v}', nearest([0], [(v, [1])], (), 1), *((0, v, 0, 1, 1, M, M, 1) if not w else (w,))); case(f'leave {v}', nearest([0], [(max(0, min(v, 255)), [1])], (v,), 1), *((0, M, 2, M, M, M, M, 1) if not w else (w,)))
    for l, w in ((0, LEAST), (1, 0), (2, 0), (3, LEAST), (-1, LEAST)): case(f'least {l} of 2', nearest([0, M], [(1, [1, 5])], (), l), *((w,) if w else (0, 1, 0, 1, 1, M, M, 1) if l == 1 else (0, M, 1, M, M, M, M, 1)))
    for n in (1, 2, 3, 1000): z = [0] * (n - 1); case(f'the last of {n} dates', nearest(z + [3], [(1, z + [5]), (2, z + [4])], (), n), 0, 2, 0, 2, 1, 1, 4, n); case(f'the last of {n} dates is missing in a centre', nearest(z + [3], [(1, z + [M]), (2, z + [9])], (), n), 0, 2, 0, 2, 36, M, M, n); case(f'the last of {n} dates is bad', nearest(z + [3], [(1, z + [MILLION + 1])], (), n), VALUE)
    for m in (1, 2, 3, 1000): c = [(1, [5])] * (m - 1); case(f'the last of {m} centres', nearest([0], c + [(2, [4])], (), 1), 0, 2, 0, m, 16, *((1, 25) if m > 1 else (M, M)), 1); case(f'the last of {m} centres is bad', nearest([0], c + [(256, [4])], (), 1), CLASS)
    for j in (1, 2, 3, 255, 256): case(f'the last of {j} classes', nearest([0], [(5, [0]), (6, [1])], [7] * (j - 1) + [5], 1), 0, 6, 0, 2, 1, M, M, 1); case(f'the last of {j} classes is bad', nearest([0], [], [7] * (j - 1) + [256], 1), CLASS)
    case('1,001 dates', nearest([0] * 1001, [], (), 1), SIZE); case('1,001 centres', nearest([0], [(1, [0])] * 1001, (), 1), SIZE); case('257 classes', nearest([0], [], [7] * 257, 1), SIZE)
    case('three as near', nearest([0], [(3, [2]), (2, [-2]), (1, [2])], (), 1), 0, 3, 0, 1, 4, 2, 4, 1); case('three as near, the first left out', nearest([0], [(3, [2]), (2, [-2]), (1, [2])], (3,), 1), 0, 2, 0, 2, 4, 1, 4, 1); case('the next is of another class', nearest([0], [(3, [1]), (3, [2]), (1, [9]), (1, [-9])], (), 1), 0, 3, 0, 1, 1, 1, 81, 1)
    case('a number on a date without one in the series', nearest([0, M], [(1, [1, 900]), (2, [2, 0])], (), 1), 0, 1, 0, 1, 1, 2, 4, 1); case('M on such a date', nearest([0, M], [(1, [1, M]), (2, [2, 0])], (), 1), 0, 1, 0, 1, 1, 2, 4, 1); case('below 0', nearest([-5, 5], [(1, [5, -5]), (2, [-4, 4])], (), 2), 0, 2, 0, 2, 2, 1, 200, 2)
    # Water and trees.
    O = [0] * 4; I = [1] * 4
    for v, w in ((B, 0), (-B, 0), (B + 1, FIGURE), (-B - 1, FIGURE)): case(f'water, index {v}', water(I, O + O, v), *((0, 1, 0, 0, 2 if v > 0 else 0, 1 if v > 0 else 4, 2, 0, 1, -1, 1, -1, 1 if v > 0 else 2, v - 150_000) if not w else (w,)))
    for i in range(12):
        for v in (2, -1): l = [0] * 12; l[i] = v; case(f'water, vote {i} is {v}', water(l[:4], l[4:]), VOTE)
    for x, l in ((149_999, 0), (150_000, 4)): case(f'water, index {x}', water(I, I + I, x), 0, 1, 1, 1, l, 3 + (l == 0), 2, 0, 2, 0, 2, 0, 1 + (l == 0), x - 150_000)
    case('two months of kharif', water([1, 1, 0, 0], O + O), 0, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M); case('one month of rabi and of zaid', water(I, [1, 0, 0, 0, 0, 0, 0, 1]), 0, 1, 0, 0, 2, 1, 2, 0, 1, -1, 1, -1, 1, 50_000); case('gap no', water([1, 1, 1, M], [1, 1, M, M, 1, M, M, M], gap=NO), 0, 1, 1, 0, 3, 2, 2, 0, 2, 0, 1, -1, 1, 50_000)
    case('gap all', water([1, 1, 1, M], [1, 1, 0, 0] + O, gap=ALL, dry=STAY), 0, M, 1, 0, 3, 2, 3, M, 2, 0, 1, -1, 1, 50_000)
    for y, w in ((1999, YEAR), (2000, 0), (2199, 0), (2200, YEAR)): case(f'trees, year {y}', trees(y, 60, 60, last=2200, from_world=2200, from_sat=2200), *((0, 1, 2, 2, 1, 0, 1, 0, 0, 1) if not w else (w,)))
    for name in ('last', 'from_world', 'from_sat'):
        for v in (1999, 2201): case(f'trees, {name} {v}', trees(2014, 60, 60, **{name: v}), YEAR)
    case('trees, the first years', trees(2000, 60, 60, 1, 6, last=2000, from_world=2000, from_sat=2000, needs=(3, 3, 3)), 0, 1, 1, 1, 1, 0, 3, 0, 0, 3)
    for last, g in ((2013, 2), (2014, 0), (2015, 1)): case(f'trees, last {last}', trees(2014, 10, 60, last=last), 0, g, 2, 2, *((M, 1, 0, 0, 0, M) if g == 2 else (g, 0, g, 1 - g, 0, 1)))
    for c, v in ((50, 0), (51, 1), (92, 1), (93, 0), (0, 0), (255, 0), (185, 0), (-1, CLASS), (256, CLASS)): case(f'trees, class {c} of GLC', trees(2014, c, 10), *((0, v, 2, 2, v, 0, v, 1 - v, 0, 1) if v != CLASS else (v,))); case(f'trees, class {c} of GLC a year later', trees(2014, 10, c), *((0, v, 2, 2, v, 0, v, 1 - v, 0, 1) if v != CLASS else (v,)))
    for c, v in ((0, 0), (1, 1), (2, 0), (255, 0), (-1, CLASS), (256, CLASS)): case(f'trees, class {c} of Dynamic World', trees(2015, 60, 60, c), *((0, 1, v, 2, v, 0, 1 + v, 1 - v, 0, 2) if v != CLASS else (v,)))
    for c, v in ((5, 0), (6, 1), (7, 0), (12, 0), (13, 1), (14, 0), (0, 0), (255, 0), (-1, CLASS)): case(f'trees, class {c} of IndiaSat', trees(2017, 60, 60, 0, c), *((0, 1, 0, v, v, 0, 1 + v, 2 - v, 0, 2) if v != CLASS else (v,)))
    case('trees, a class of a product that is out', trees(2023, 256, 10), CLASS); case('trees, M from each', trees(2017, M, M, M, M), 0, M, M, M, 0, 0, 0, 0, 3, 2)
    for i in range(3):
        for v, w in ((0, NEED), (4, NEED)): n = [1, 1, 1]; n[i] = v; case(f'trees, need {i} is {v}', trees(2014, 60, 60, needs=n), w)
    case('trees, a need above the votes', trees(2014, 60, 60, needs=(2, 1, 1)), 0, 1, 2, 2, 0, 0, 1, 0, 0, 2); case('trees, the third need', trees(2017, 60, 60, 1, 8, needs=(1, 1, 3)), 0, 1, 1, 0, 0, 0, 2, 1, 0, 3)
    for b, v in ((NO, 0), (SKIP, 0), (SURE, M), (ALL, M)): case(f'trees, bands {b}', trees(2014, 10, M, bands=b), 0, v, 2, 2, 0, 0, 0, int(v is not M), int(v is M), 1)
    # Images.
    for y, w in ((1969, YEAR), (1970, 0), (2199, 0), (2200, YEAR)): case(f'label, year {y}', label(y, 0, [], [], [], [(at(min(y, 2199), 7, 1), 3)]), *((0, 3, M, M, 0, 0) if not w else (w,))); case(f'water, year {y}', water_of(y, [], [], [], dry=STAY), *((0, *[M] * 4, *[0] * 8, M, M, 0, 0, 0, 0, 3, M, 1, -1, 1, -1, 0, M) if not w else (w,)))
    for y, w in ((1999, YEAR), (2000, 0), (2199, 0), (2200, YEAR)): case(f'trees of images, year {y}', trees_of(y, 60, 60, [(at(min(y, 2199) + 1, 6, 30), 1)], last=2000, from_world=2200, from_sat=2200), *((0, 1, 1 if y == 2000 else 2, 2, 2, *((1, 0, 1, 0, 0, 1) if y == 2000 else (M, 1, 0, 0, 0, M))) if not w else (w,)))
    e = at(2022, 7, 1)
    for z, w in ((-720, 0), (840, 0), (-721, ZONE), (841, ZONE)): t = e - z * 60_000; case(f'zone {z}', label(2022, 0, [], [], [], [(t, 3), (t - 1, 2), (t - 1, 2)], z), *((0, 3, M, M, 0, 0) if not w else (w,))); case(f'trees of images, zone {z}', trees_of(2022, M, M, [(t, 3), (t - 1, 2), (t - 1, 2)], zone=z), *((0, 3, M, 0, 0, 0, 0, 0, 2, 1, 2) if not w else (w,)))
    G = 10 ** 9
    for t in (T + 1, -1): case(f'time {t} of a scene', label(2022, 0, [], [], [(t, 1, 1, 1)], []), TIME); case(f'time {t} of a class', label(2022, 0, [], [], [], [(t, 1)]), TIME); case(f'time {t} of the radar', water_of(2022, [(t, 1)], [], []), TIME)
    for t in (T, 0): case(f'time {t}', label(2022, 0, [], [], [(t, 1, 1, 1)], [(t, 1)]), 0, M, M, M, 0, 0); case(f'time {t} of the radar', water_of(2022, [(t, 1)], [], []), 0, *[M] * 4, *[0] * 8, M, M, 0, 0, M, 1, 4, M, 5, M, 5, M, 5, M)
    for i in range(3):
        for v in (G + 1, -G - 1): x = [e, 0, 0, 1, 1, 1]; x[i + 3] = v; case(f'band {i} is {v}', label(2022, 0, [], [], [x], []), VALUE)
    case('the largest bands', label(2022, 0, [], [], [(e, G, 0, G)], []), 0, M, 0, MILLION, 0, 0); case('the lowest bands', label(2022, 0, [], [], [(e, -G, -G, -G)], []), 0, M, M, M, 0, 0); case('only the red one is large', label(2022, 0, [], [], [(e, 0, G, 1)], []), 0, M, -MILLION, -MILLION, 0, 0)
    # The share of clouds, QA60 and the limit: each end, in the year and outside it, and with a limit of 0, with which no image counts.
    for t in (e, 0):
        for c, q in ((10 ** 8 + 1, 0), (-1, 0), (0, 65_536), (0, -1), (M, -1), (-1, M)):
            for limit in (0, CLOUD): case(f'share {c}, QA60 {q}, limit {limit}', label(2022, 0, [], [], [(t, c, q, 1, 1, 3)], [], cloud=limit), VALUE); case(f'water, share {c}, QA60 {q}, limit {limit}', water_of(2022, [], [(t, c, q, 1, 1, 3)], [], cloud=limit), VALUE)
    for v, w in ((-1, VALUE), (0, 0), (10 ** 8, 0), (10 ** 8 + 1, VALUE)): case(f'limit {v}', label(2022, 0, [], [], [], [], cloud=v), *((0, M, M, M, 0, 0) if not w else (w,))); case(f'water, limit {v}', water_of(2022, [], [], [], dry=STAY, cloud=v), *((0, *[M] * 4, *[0] * 8, M, M, 0, 0, 0, 0, 3, M, 1, -1, 1, -1, 0, M) if not w else (w,)))
    for c, limit, s in ((10 ** 8 - 1, 10 ** 8, 1), (10 ** 8, 10 ** 8, 0), (0, 1, 1), (0, 0, 0), (1, 1, 0)): case(f'share {c} with the limit {limit}', label(2022, 0, [], [], [(e, c, 0, 1, 1, 3)], [], cloud=limit), 0, M, *((-500_000, 500_000) if s else (M, M)), 0, 0)
    for v, w in ((BIG, 0), (-BIG, 1), (BIG + 1, VALUE), (-BIG - 1, VALUE)): case(f'radar {v}', water_of(2022, [(e, v)], [], [], dry=STAY), *((0, w, M, M, M, *[0] * 8, M, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M) if w != VALUE else (w,)))
    for c in (-1, 256): case(f'class {c} of an image', label(2022, 0, [], [], [], [(e, c)]), CLASS)
    for c in (0, 255): case(f'class {c} of an image', label(2022, 0, [], [], [], [(e, c)]), 0, c, M, M, 0, 0)
    for n in (1, 2, 3): case(f'the last of {n} scenes', label(2022, 0, [], [], [(e, 1, 1, 0)] * (n - 1) + [(e, 0, 0, 1)], []), 0, M, MILLION if n > 1 else -MILLION, MILLION, 0, 0); case(f'the last of {n} scenes is bad', label(2022, 0, [], [], [(e, 1, 1, 0)] * (n - 1) + [(e, 0, 0, G + 1)], []), VALUE); case(f'the last of {n} times is bad', label(2022, 0, [], [], [(e, 1, 1, 0)] * (n - 1) + [(-1, 0, 0, 1)], []), TIME)
    for n in (0, 1, 97): case(f'{n} figures given', label(2022, 0, [5] * n, [step([0], n + 3, EQUAL, 5, 9)], [], [(e, 5)]), 0, 5, M, M, *((9, 1, 2, 0) if n else (0, 0, 3, M))); case(f'figure {n + 4} of {n + 3}', label(2022, 0, [5] * n, [step([0], n + 4, EQUAL, 5, 9)], [], []), STEP)
    case('98 figures given', label(2022, 0, [5] * 98, [], [], []), SIZE); case('101 steps on images', label(2022, 0, [], [one] * 101, [], []), SIZE); case('100 steps on images', label(2022, 0, [], [step([9], 1, EQUAL, 0, 1)] * 100, [], []), 0, M, M, M, 0, 0, *[0, M] * 100)
    for v, w in ((255, 0), (256, LABEL), (-1, LABEL), (M, 0)): case(f'start {v} on images', label(2022, v, [], [], [], []), *((0, M, M, M, v, 0) if not w else (w,)))
    for v, w in ((BIG, 0), (-BIG, 0), (BIG + 1, FIGURE), (-BIG - 1, FIGURE)): case(f'figure {v} on images', label(2022, 0, [v], [step([0], 4, EQUAL, 0, 1)], [], []), *((0, M, M, M, 0, 0, 1, v) if not w else (w,)))
    many = [(0, 1, 1, 1)] * 10_000; case('10,000 scenes', label(2022, 0, [], [], many, []), 0, M, M, M, 0, 0); case('10,001 scenes', label(2022, 0, [], [], many + many[:1], []), SIZE); many = [(0, 1)] * 100_000; case('100,000 classes', trees_of(2022, 1, 1, many), 0, M, 0, M, 0, 0, 0, 0, 2, 1, 2); case('100,001 classes', trees_of(2022, 1, 1, many + many[:1]), SIZE)
    case('100,000 of the radar', water_of(2022, many, [], [], dry=STAY), 0, *[M] * 4, *[0] * 8, M, M, 0, 0, 0, 0, 3, M, 1, -1, 1, -1, 0, M); case('100,001 of the radar', water_of(2022, many + many[:1], [], []), SIZE)

def sentences():
    """For each sentence of the rule that the examples in front do not hold, a question whose answer another reading of the sentence would change. The answers are fixed."""
    global group; group = 'sentences'; d = at(2022, 9, 1)
    # {1 Rounding, the last year, the zone, and a product without a class}
    case('half of a millionth goes up', [7, 2022, 0, 1, 0, 0, 1, 0, 0, 1661990400000, 0, 0, 129, M, 127], 0, M, 7813, M, 0, 0)
    case('29 June 2200 is in the year 2199, question 7', [7, 2199, 0, 0, 0, 0, 0, 1, 0, 7273670399999, 6], 0, 6, M, M, 0, 0)
    case('June 2200 is a month of 2199, question 8', [8, 0, 0, 2199, 0, 0, 0, 0, 1, 7273670399999, 0], 0, M, M, M, M, 0, 0, 0, 0, 0, 0, 0, 1, M, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M)
    case('radar, zone 330, first moment', [8, 0, 0, 2022, 330, 0, 1, 0, 0, 1656613800000, -16000001], 0, 1, M, M, M, 0, 0, 0, 0, 0, 0, 0, 0, M, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M)
    case('World, zone 330, first moment of November', [8, 0, 0, 2022, 330, 0, 0, 0, 1, 1667241000000, 0], 0, M, M, M, M, 1, 0, 0, 0, 0, 0, 0, 0, M, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M)
    case('wet index, zone 330, first moment', [8, 0, 0, 2022, 330, 1, 0, 1, 0, 1656613800000, 0, 0, 1, M, 0], 0, M, M, M, M, 0, 0, 0, 0, 0, 0, 0, 0, 1000000, 0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M)
    case('GLC, no class at all, skip', [6, 2014, M, M, M, 2022, 2015, 2017, 1, 2, 2, 1, 0, M], 0, M, 2, 2, 0, 0, 0, 0, 1, 1)
    case('GLC, no class at all, no', [6, 2014, M, M, M, 2022, 2015, 2017, 1, 2, 2, 0, 0, M], 0, 0, 2, 2, 0, 0, 0, 1, 0, 1)
    case('zaid with all and one month missing', [5, 3, 0, M, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, M, 0], 0, 0, 0, M, 0, 0, 1, -1, 1, -1, 3, M, 0, M)
    case('half below 0 goes up too', label(2022, 0, [], [], [(d, 127, M, 129)], []), 0, M, -7812, M, 0, 0)
    # {1 Each gap in each season, and in each of the two places of 171}  Enough yes and one missing; nothing known; and a yes that the missing could make enough.
    ones, zeros, gone = (1, 1, 1, 4, 3, 2, 0, 2, 0, 2, 0, 1, 50_000), (0, 0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 0, M), (M, M, M, 0, 0, 3, M, 3, M, 3, M, 0, M)
    for v, no, skip, sure in (([1, 1, 1, M, 1, 1, M, M, M, 1, 1, M], ones, ones, ones), ([M] * 12, zeros, gone, gone), ([1, 1, M, 0, 1, 0, M, M, 0, M, 1, 0], zeros, zeros, gone)):
        for g, w in ((NO, no), (SKIP, skip), (SURE, sure), (ALL, gone)): case(f'the seasons, gap {g}', water(v[:4], v[4:], gap=g, dry=STAY), 0, *w)
    for a, b, *l in ((60, M, 1, 1, 1, M), (10, M, 0, 0, M, M), (M, M, 0, M, M, M), (M, 60, 1, 1, 1, M)):
        for g, v in zip((NO, SKIP, SURE, ALL), l): case(f'GLC {a} and {b}, bands {g}', trees(2014, a, b, bands=g), 0, v, 2, 2, *((0, 0, 0, 0, 1, 1) if v is M else (v, 0, v, 1 - v, 0, 1)))
    for q, *l in ((trees(2017, 60, 60, 1, M), (1, 0, 2), (1, 0, 2), (1, 0, 2), (M, 3, 2)), (trees(2017, 60, 60, M, 8), (0, 0, 2), (0, 0, 2), (M, 4, 2), (M, 3, 2)), (trees(2017, M, M, M, M), (0, 0, 2), (M, 2, M), (M, 4, 2), (M, 3, 2))):
        for g, (v, why, k) in zip((NO, SKIP, SURE, ALL), l): votes = [1 if q[2] == 60 else M, q[-1], 0 if q[4] == 8 else M]; q[12] = g; case(f'171, gap {g}', q, 0, *votes, v, why, votes.count(1), votes.count(0), votes.count(M), k)
    # The needs are taken from their beginning, whichever products are out. A class of GLC that has no meaning is no tree, and one that is not looked at has to be a class.
    case('World alone, the first need', trees(2023, 60, 60, 1, 6, from_sat=2200, needs=(1, 3, 3)), 0, 2, 1, 2, 1, 0, 1, 0, 0, 1); case('without GLC, the second need', trees(2023, 60, 60, 1, 6, needs=(3, 1, 3)), 0, 2, 1, 1, 1, 0, 2, 0, 0, 1)
    case('250 and 0 are no trees', trees(2014, 250, 0), 0, 0, 2, 2, 0, 0, 0, 1, 0, 1); case('the class of a year behind the last', trees(2014, 60, 256, last=2014), CLASS)
    # {1 Centres}  Section 6 for 93: 23 dates, all of them known, without class 12.
    z = [0] * 22; C = [(12, z + [5]), (3, z + [7]), (4, z + [8])]; case('93', nearest(z + [5], C, (12,), 23), 0, 3, 0, 2, 4, 4, 9, 23); case('93, one date missing', nearest(z + [M], C, (12,), 23), 0, M, 1, M, M, M, M, 22); case('no centre, one of two dates', nearest([1, M], [], (), 1), 0, M, 2, M, M, M, M, 1)
    # {1 Images}  In any order; those without a class do not vote; the given figures in their order; and a year before 2017 is that year.
    late = at(2024, 1, 1); case('images in any order', label(2022, 0, [], [], [(late, 1, 1, 1), (d + D, 0, 0, 1), (0, 1, 1, 1), (d, 3, 1, 1)], [(late, 1), (d + D, 5), (0, 1), (d, 4), (late, 1), (d - D, 5)]), 0, 5, 500_000, MILLION, 0, 0)
    case('more images without a class than with one', label(2022, 0, [], [], [], [(d, M), (d, M), (d, 3)]), 0, 3, M, M, 0, 0); case('two given figures', label(2022, 0, [5, 7], [step([0], 5, EQUAL, 7, 8), step([8], 4, EQUAL, 5, 9)], [], []), 0, M, M, M, 9, 2, 2, 0, 2, 0)
    case('2016', label(2016, 0, [], [], [(at(2016, 7, 1), 1, 1, 0)], [(at(2016, 7, 1), 3), (at(2017, 7, 1), 4)]), 0, 3, MILLION, -MILLION, 0, 0); case('2016, water', water_of(2016, [(at(2016, 7, 1), -17 * MILLION)], [(at(2016, 7, 1), 1, 1, 0)], [(at(2016, 11, 1), 0)]), 0, 1, M, M, M, 1, *[0] * 7, MILLION, *zeros)
    # The first and the last moment of a window of question 8, by the clock of the zone: July of the radar, November of Dynamic World, and the year of the wet index.
    none = (M, 0, 0, M, 1, 4, M, 5, M, 5, M, 5, M); a_month = lambda i, v, u=M: [*[M] * 4, *[0] * 8, u][:i] + [v] + [*[M] * 4, *[0] * 8, u][i + 1:]
    for zone in (0, 330, -330):
        for a, b, i in ((at(2022, 7, 1), at(2022, 7, 31), 0), (at(2022, 11, 1), at(2022, 11, 30), 4), (at(2022, 7, 1), at(2023, 6, 30), 12)):
            for t, inside in ((a, 1), (a - 1, 0), (b - 1, 1), (b, 0)):
                t -= zone * 60_000; q = water_of(2022, *[[(t, *x)] if j == i else [] for j, x in ((0, (-17 * MILLION,)), (12, (1, 1, 0)), (4, (0,)))], zone); out = {0: M, 4: 0, 12: M}[i]
                case(f'question 8, zone {zone}, place {i}, {"inside" if inside else "outside"}', q, 0, *a_month(i, (MILLION if i == 12 else 1) if inside else out), *(zeros if i == 0 and inside else none))
    case('the wet index in June 2200', water_of(2199, [], [(at(2200, 6, 30) - 1, 1, 1, 0)], []), 0, *[M] * 4, *[0] * 8, MILLION, *none)

def order():
    """Two reasons at once, for each pair of neighbours in the order of the refusals, and lines that are no question."""
    global group; group = 'two reasons'; bad = step([], 1, BELOW, 0, 0); L = 10 ** 13 + 1; O = [0] * 12; G = 10 ** 10
    case('vote: size, range', vote(0, *[(1, 0)] * 21), SIZE); case('vote: range, value', vote(-BIG - 1, (1, 0)), RANGE); case('count: size, need', count([1], [0, 0], NO), SIZE); case('count: need, vote', count([5], [101], NO), NEED)
    case('steps: size, label', steps(-1, [], *[bad] * 101), SIZE); case('steps: label, figure', steps(-1, [-BIG - 1]), LABEL); case('steps: figure, step', steps(1, [BIG + 1], bad), FIGURE)
    case('nearest: size, class', nearest([], [(256, [])]), SIZE); case('nearest: class, value', nearest([-MILLION - 1], [], (256,), 1), CLASS); case('nearest: value, least', nearest([0], [(1, [MILLION + 1])], (), 0), VALUE); case('nearest: missing, no centre', nearest([M], [], (), 1), 0, M, 1, M, M, M, M, 0)
    case('water: vote, figure', water([-1, 0, 0, 0], O[:8], -BIG - 1), VOTE); case('trees: year, class', trees(2200, -1, 0), YEAR); case('trees: class, need', trees(2014, -1, 0, needs=(0, 1, 1)), CLASS)
    case('label: size, label', label(2022, 256, [0] * 98, [], [], []), SIZE); case('label: label, figure', label(2022, 256, [BIG + 1], [], [], []), LABEL); case('label: figure, step', label(2022, 0, [BIG + 1], [bad], [], []), FIGURE); case('label: step, year', label(1969, 0, [], [bad], [], []), STEP); case('label: year, zone', label(1969, 0, [], [], [], [], 900), YEAR)
    case('label: zone, size', label(2022, 0, [], [], [(L, 1, 1, 1)] * 10_001, [], 900), ZONE); case('label: size, time', label(2022, 0, [], [], [(L, 1, 1, 1)] * 10_001, []), SIZE); case('label: time, value', label(2022, 0, [], [], [(0, G, 1, 1)], [(L, 1)]), TIME); case('label: value, class', label(2022, 0, [], [], [(0, 1, 1, G)], [(0, 256)]), VALUE)
    case('water: year, zone', water_of(2200, [], [], [], -721), YEAR); case('water: zone, size', water_of(2022, [(0, 1)] * 100_001, [], [], -721), ZONE); case('water: size, time', water_of(2022, [(L, 1)] * 100_001, [], []), SIZE); case('water: time, value', water_of(2022, [(L, 10 * G * G)], [], []), TIME); case('water: value, class', water_of(2022, [(0, G * G)], [], [(0, -1)]), VALUE)
    case('trees of images: year, class', trees_of(1999, -1, 1, []), YEAR); case('trees of images: class, need', trees_of(2014, 1, -1, [], needs=(9, 1, 1)), CLASS); case('trees of images: need, zone', trees_of(2014, 1, 1, [], needs=(9, 1, 1), zone=841), NEED); case('trees of images: zone, size', trees_of(2014, 1, 1, [(0, 1)] * 100_001, zone=841), ZONE)
    case('trees of images: size, time', trees_of(2014, 1, 1, [(L, 1)] * 100_001), SIZE); case('trees of images: time, class', trees_of(2014, 1, 1, [(L, 256)]), TIME)
    group = 'no question'; S = step([1], 1, 1, 1, 1); scene = (0, 1, 1, 1)
    def less(l): return l[:-1]
    def put(l, i, v): l = list(l); l[i] = v; return l
    for name, q in {'nothing': [], 'kind 0': [0, 1, 1, 1, 1], 'kind 10': [10], 'kind -1': [-1], 'kind M': [M, 1, 1, 1, 1], 'only the kind': [1], 'vote, one less': less(vote(1, (1, 2))), 'vote, one more': vote(1, (1, 2)) + [1], 'vote, an end M': vote(1, (M, 2)), 'vote, the other end M': vote(1, (1, M)), 'vote, n -1': [1, 1, -1], 'vote, n M': [1, 1, M],
      'count, gap 4': count([1], [1], 4), 'count, gap -1': count([1], [1], -1), 'count, gap M': count([1], [1], M), 'count, a need M': count([1], [M], NO), 'count, one less': less(count([1], [1], NO)), 'count, one more': count([1], [1], NO) + [1], 'count, n -1': [2, 0, -1, 1, 1], 'count, k -1': [2, 0, 1, -1, 1], 'count, n M': [2, 0, M, 0], 'count, k M': [2, 0, 0, M],
      'steps, one less': less(steps(1, [1], S)), 'steps, one more': steps(1, [1], S) + [1], 'steps, test 5': steps(1, [1], step([1], 1, 5, 1, 1)), 'steps, test -1': steps(1, [1], step([1], 1, -1, 1, 1)), 'steps, gap 2': steps(1, [1], step([1], 1, 1, 1, 1, 2)), 'steps, gap -1': steps(1, [1], step([1], 1, 1, 1, 1, -1)), 'steps, k -1': [3, 1, 1, 1, 1, -1, 1, 1, 1, 1, 0],
      **{f'steps, word {i} of a step M': steps(1, [1], put(S, i, M)) for i in range(7)}, 'steps, n -1': [3, 1, -1, 0], 'steps, m -1': [3, 1, 0, -1], 'steps, n M': [3, 1, M, 0], 'steps, m M': [3, 1, 0, M], 'steps, a step and no more': [3, 1, 0, 2, *step([1], 1, 1, 1, 1)],
      'nearest, one less': less(nearest([1], [(1, [1])], (), 1)), 'nearest, one more': nearest([1], [(1, [1])], (), 1) + [1], 'nearest, a class M': nearest([1], [(M, [1])], (), 1), 'nearest, leave M': nearest([1], [], (M,), 1), 'nearest, least M': nearest([1], [], (), M), 'nearest, n -1': [4, -1, 0, 0, 1], 'nearest, m -1': [4, 1, -1, 0, 1, 1], 'nearest, j -1': [4, 1, 0, -1, 1, 1], 'nearest, m M': [4, 1, M, 0, 1, 1],
      'water, gap 4': water(O[:4], O[:8], gap=4), 'water, dry 2': water(O[:4], O[:8], dry=2), 'water, dry -1': water(O[:4], O[:8], dry=-1), 'water, gap M': water(O[:4], O[:8], gap=M), 'water, one less': water(O[:4], O[:7]), 'water, one more': water(O[:4], O[:9]),
      'trees, one less': less(trees(2014, 1, 1)), 'trees, one more': trees(2014, 1, 1) + [1], 'trees, bands 4': trees(2014, 1, 1, bands=4), 'trees, gap 4': trees(2014, 1, 1, gap=4), 'trees, gap -1': trees(2014, 1, 1, gap=-1), **{f'trees, word {i} is M': put(trees(2014, 1, 1), i, M) for i in (1, 5, 6, 7, 8, 9, 10, 11, 12)},
      **{f'label, word {i} is M': put(label(2022, 1, [1], [S], [scene], [(0, 1)]), i, M) for i in (1, 2, 3, 4, 5, 6, 7, 10, 17, 23)}, 'label, one less': less(label(2022, 1, [], [], [scene], [(0, 1)])), 'label, one more': label(2022, 1, [], [], [scene], [(0, 1)]) + [1], 'label, s -1': [7, 2022, 0, 1, 0, 0, -1, 3, 1], 'label, i -1': [7, 2022, 0, 1, 0, 0, 1, -1, 1, 0, 0, 0, 0], 'label, n -1': [7, 2022, 0, 1, -1, 0, 0, 0, 1], 'label, m -1': [7, 2022, 0, 1, 0, -1, 0, 0, 1], 'label, images of four words': [7, 2022, 0, 1, 0, 0, 1, 0, 0, 5, 1, 1, 1],
      **{f'water of images, word {i} is M': put(water_of(2022, [(0, 1)], [scene], [(0, 1)]), i, M) for i in (1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 17)}, 'water of images, r -1': [8, 0, 0, 2022, 0, 1, -1, 0, 1], 'water of images, gap 4': water_of(2022, [], [], [], gap=4), 'water of images, dry 2': water_of(2022, [], [], [], dry=2), 'water of images, one less': less(water_of(2022, [(0, 1)], [scene], [(0, 1)])),
      'trees of images, one less': less(trees_of(2014, 1, 1, [(0, 1)])), 'trees of images, one more': trees_of(2014, 1, 1, [(0, 1)]) + [1], 'trees of images, a time M': trees_of(2014, 1, 1, [(M, 1)]), 'trees of images, zone M': trees_of(2014, 1, 1, [], zone=M), 'trees of images, i M': less(trees_of(2014, 1, 1, [])) + [M], 'trees of images, i -1': less(trees_of(2014, 1, 1, [])) + [-1], 'trees of images, bands 4': trees_of(2014, 1, 1, [], bands=4)}.items(): case(name, q, NOTHING)

def each():
    """Each refusal with each choice of the other arguments, as a limit could be tried for one of them only. [ok] are questions at the limit, with the answers of model.py."""
    global group; group = 'each choice'; B = BIG + 1; G = 10 ** 9 + 1; L = T + 1
    def no(q, *l): [case(f'refused {i}', x, q) for i, x in enumerate(l)]
    def ok(*l): [case(f'at the limit {i}', x, *model.values(list(x))) for i, x in enumerate(l)]
    good = ((1, 4), (3, 9))
    for v in (0, 3, M, BIG, -BIG):
        for n in (1, 2, 19): r = [good[i % 2] for i in range(n)]; no(RANGE, vote(v, *r, (1, 0)), vote(v, (1, 0), *r), vote(v, *r, (-B, 0)), vote(v, *r, (0, B)), vote(v, (-B, B), *r))
        ok(vote(v, *[good[i % 2] for i in range(20)]), vote(v, (-BIG, BIG))); no(SIZE, vote(v), *[vote(v, *[good[i % 2] for i in range(n)]) for n in (21, 22, 40)])
    for r in ([(1, 4)], good, [(-BIG, BIG)], [(0, 0)] * 20): no(VALUE, vote(B, *r), vote(-B, *r))
    for g in range(4):
        for l in ([1] * 100, [0] * 100, [M] * 100, [1, 0, M, 1] * 25): ok(count(l, [100] * 100, g), count(l, [1] * 100, g), count(l, list(range(1, 101)), g)); no(SIZE, count(l + l[:1], [1] * 101, g), count(l, [1] * 99, g), count(l, [1] * 101, g), count(l * 2, [1] * 200, g)); no(NEED, count(l, [101] + [1] * 99, g), count(l, [1] * 99 + [0], g)); no(VOTE, count(l[1:] + [2], [1] * 100, g), count([-1] + l[1:], [1] * 100, g))
        for l in ([1], [0], [M], [1, 0], [M, 1], [M, M], [0, M, 1]):
            for i in range(len(l)):
                for v in (0, 101, -1): k = [1] * len(l); k[i] = v; no(NEED, count(l, k, g))
                for v in (2, -1, 3): x = list(l); x[i] = v; no(VOTE, count(x, [1] * len(l), g), count(x, [100] * len(l), g))
            no(SIZE, count(l, [1] * (len(l) - 1), g), count(l, [1] * (len(l) + 1), g), count([], [1], g))
    for t in range(5):
        for gap in (STAY, DROP):
            f = lambda among=(0,), figure=1, limit=0, to=9: step(list(among), figure, t, limit, to, gap)
            for start in (0, 5, 255, M):
                for v in (0, 7, -7, M, BIG, -BIG):
                    no(LABEL, steps(-1, [v], f()), steps(256, [v], f()), steps(256, [v])); q = lambda s: steps(start, [v], s); no(STEP, q(f([])), q(f([0] * 257)), q(f([0, 256])), q(f([-1, 0])), q(f((0,), 0)), q(f((0,), 2)), q(f((0,), -1)), q(f(limit=B)), q(f(limit=-B)), q(f(to=256)), q(f(to=-1)), steps(start, [v], f(), f(to=256)), steps(start, [v], f([5]), f([5], 2)), steps(start, [], f()))
                    ok(q(f([0] * 256)), q(f([5, 255, 0])), q(f(limit=BIG)), q(f(limit=-BIG)), q(f(to=0)), q(f(to=255)))
                no(FIGURE, steps(start, [B], f()), steps(start, [-B], f()), steps(start, [0, B], f()), steps(start, [M, -B], f()), steps(start, [B]))
            for start in (0, M): one = f(); ok(steps(start, [0] * 100, *[one] * 100), steps(start, [M] * 100, *[one] * 100)); no(SIZE, steps(start, [0] * 101, one), steps(start, [M] * 101, one), steps(start, [0], *[one] * 101), steps(start, [M], *[one] * 101), steps(start, [0] * 101), steps(start, [0] * 101, *[one] * 101))
    for leave in ([], [7], [1], [1, 2]):
        for least in (1, 3):
            for series in ([1, 2, 3], [1, M, 3], [M, M, M]):
                q = lambda c, leave=leave, series=series, least=least: nearest(series, c, leave, least); C = [(1, [1, 1, M]), (2, [5, 5, 5])]; n3 = [0, 0, 0]
                no(CLASS, *[q([*C, (c, n3)]) for c in (-1, 256)], *[q([(c, [M] * 3), *C]) for c in (-1, 256)], q(C, [*leave, 256]), q(C, [-1, *leave]), q([], [*leave, 256]))
                for i in range(3):
                    for v in (MILLION + 1, -MILLION - 1): x = list(series); x[i] = v; no(VALUE, q(C, series=x), q([], series=x)); x = [M] * 3; x[i] = v; no(VALUE, *[q([*C, (c, x)]) for c in (1, 2, 3, 7)], q([(7, x), *C]))
                no(LEAST, q(C, least=0), q(C, least=4), q([], least=0), q([], least=4), q(C, least=-1)); no(SIZE, q(C, [7] * 257), q([], [1] * 257), q([(1, n3)] * 1001), q([(7, [M] * 3)] * 1001)); ok(q(C, [7] * 256), q([(1, n3)] * 1000), q([(7, [M] * 3)] * 1000), q([(1, [MILLION] * 3), (2, [-MILLION] * 3)]), q([(0, n3), (255, n3)]))
        for v in (0, M):
            for least in (1, 1000, 1001): no(SIZE, nearest([v] * 1001, [], leave, least), nearest([v] * 1001, [(1, [0] * 1001)], leave, least), nearest([], [], leave, least), nearest([], [(1, [])], leave, least))
    months = ([1, 1, 1, 0], [0] * 4, [M] * 4, [1, M, M, 0])
    for g in range(4):
        for dry in (STAY, DROP):
            for a in months:
                for b in months:
                    for x in (0, M): q = a + b + a; [no(VOTE, water(p[:4], p[4:], x, g, dry)) for i in range(12) for v in (2, -1) for p in [[*q[:i], v, *q[i + 1:]]]]
                    no(FIGURE, water(a, b + a, B, g, dry), water(a, b + a, -B, g, dry)); ok(water(a, b + a, BIG, g, dry), water(a, b + a, -BIG, g, dry))
    names = ('last', 'from_world', 'from_sat')
    for bands in range(4):
        for gap in range(4):
            for y in (2000, 2014, 2016, 2022, 2199):
                w = dict(bands=bands, gap=gap); T_ = (lambda y, a, b, c, d, **k: trees(y, a, b, c, d, **k), lambda y, a, b, c, d, **k: trees_of(y, a, b, [] if c is M else [(at(min(y, 2199), 8, 1), c)], d, **k))
                for i, q in enumerate(T_):
                    for c in (60, 10, M):
                        no(YEAR, q(1999, c, c, 1, 6, **w), q(2200, c, c, 1, 6, **w), *[q(y, c, c, c and 1, 6, **w, **{k: v}) for k in names for v in (1999, 2201)]); ok(*[q(y, c, c, c and 1, 6, **w, **{k: v}) for k in names for v in (2000, 2200)])
                        no(CLASS, *[q(y, *l, **w) for v in (-1, 256) for l in ((v, c, 1, 6), (c, v, 1, 6), (c, c, 1, v), (c, c, v, 6), (c, c, v, c))]); ok(q(y, 255, 0, 0, 255, **w), q(y, 0, 255, 255, 0, **w))
                    for j in range(3):
                        for v in (0, 4): n = [1, 2, 2]; n[j] = v; no(NEED, q(y, 60, 60, 1, 6, needs=n, **w), q(y, M, M, M, M, needs=n, **w))
    s = at(2022, 8, 1)
    # Images: each limit with the image in the year and outside it, with values and without, and with each of the other lists empty and not.
    for x, out in ((s, 0), (0, 1), (T, 1)):
        for ways, zone in (([], 0), (BUILT, 840), (BARE, -720)):
            one, scene = [(x, 6)], [(x, 1, 1, 3)]; q = lambda sc=(), dw=(), y=2022, z=zone, start=0, given=(): label(y, start, list(given), ways, list(sc), list(dw), z)
            for sc in ([], scene, [(x, M, M, M)]):
                for dw in ([], one, [(x, M)]):
                    for a in (0, M, 7):
                        no(YEAR, q(sc, dw, 1969, start=a), q(sc, dw, 2200, start=a)); no(ZONE, q(sc, dw, z=-721, start=a), q(sc, dw, z=841, start=a)); no(CLASS, *[q(sc, dw + [(t, c)], start=a) for t in (s, 0) for c in (-1, 256)]); no(TIME, *[q(sc, [(t, v), *dw], start=a) for t in (-1, L) for v in (6, M)], *[q([(t, v, v, v), *sc], dw, start=a) for t in (-1, L) for v in (1, M)])
                        no(VALUE, *[q([*sc, (t, *b)], dw, start=a) for b in ((10 ** 8 + 1, 0, 1, 1, 3), (-1, M, M, M, M), (0, 65_536, 1, 1, 3), (M, -1, M, M, M)) for t in (s, 0)], *[q([*sc, (t, *b)], dw, start=a) for t in (s, 0) for i in range(3) for v in (G, -G) for rest in (1, M) for b in [[rest] * i + [v] + [rest] * (2 - i)]]); ok(q(sc, dw, start=a), q([*sc, (s, G - 1, 1 - G, G - 1)], [*dw, (s, 0), (s, 255)], start=a))
                    no(LABEL, q(sc, dw, start=-1), q(sc, dw, start=256)); no(FIGURE, *[q(sc, dw, given=l) for l in ([B], [-B], [M, B], [B, M])]); no(SIZE, q(sc, dw, given=[0] * 98), q(sc, dw, given=[M] * 98))
                    no(STEP, *[label(2022, a, [], [*ways, step([0], k, 4, l, to, gap)], list(sc), list(dw), zone) for a in (0, M) for gap in (0, 1) for k, l, to in ((4, 0, 0), (0, 0, 0), (1, B, 0), (2, -B, 0), (3, 0, 256), (1, 0, -1))])
    for ways in ([], BUILT):
        for t in (0, s):
            for v in (1, M):
                dw, sc = [(t, v)] * 100_001, [(t, v, v, v)] * 10_001
                for other in (0, 1): no(SIZE, label(2022, 0, [], ways, sc[:other], dw), label(2022, M, [], ways, sc, dw[:other]))
                ok(label(2022, 0, [], ways, sc[1:], []))
        for a in (0, M): no(SIZE, label(2022, a, [], [step([0], 1, 4, 6, 1)] * 101, [], []), label(2022, a, [], [step([0], 1, 4, 6, 1)] * 101, [(s, 1, 1, 1)], [(s, 6)]))
    for g in range(4):
        for dry in (STAY, DROP):
            q = lambda r=(), sc=(), dw=(), y=2022, z=0: water_of(y, list(r), list(sc), list(dw), z, g, dry)
            for r in ([], [(s, -17 * MILLION)], [(s, M)]):
                for sc in ([], [(s, 3, 1, 1)]):
                    for dw in ([], [(at(2022, 12, 1), 0)], [(s, M)]):
                        no(YEAR, q(r, sc, dw, 1969), q(r, sc, dw, 2200)); no(ZONE, q(r, sc, dw, z=-721), q(r, sc, dw, z=841)); no(TIME, *[q([*r, (t, v)], sc, dw) for t in (-1, L) for v in (0, M)], *[q(r, [*sc, (t, v, v, v)], dw) for t in (-1, L) for v in (0, M)], *[q(r, sc, [*dw, (t, v)]) for t in (-1, L) for v in (0, M)])
                        no(VALUE, *[q(r, [*sc, (t, *b)], dw) for b in ((10 ** 8 + 1, 0, 1, 1, 3), (-1, M, M, M, M), (0, 65_536, 1, 1, 3), (M, -1, M, M, M)) for t in (s, 0)], *[q([*r, (t, v)], sc, dw) for t in (s, 0) for v in (B, -B)], *[q(r, [*sc, (t, *b)], dw) for t in (s, 0) for i in range(3) for v in (G, -G) for rest in (1, M) for b in [[rest] * i + [v] + [rest] * (2 - i)]]); no(CLASS, *[q(r, sc, [*dw, (t, c)]) for t in (s, 0) for c in (-1, 256)]); ok(q(r, sc, dw), q([*r, (s, BIG), (s, -BIG)], sc, [*dw, (s, 255)]))
            v, t = (0, M)[g % 2], (0, s)[dry]; no(SIZE, q([(t, v)] * 100_001), q((), (), [(t, v)] * 100_001), q((), [(t, v, v, v)] * 10_001))
    for bands in range(4):
        for gap in range(4):
            for y in (2014, 2022):
                for dw in ([], [(at(y, 8, 1), 1)], [(0, M)]): q = lambda l=(), z=0: trees_of(y, 60, M, [*dw, *l], z and 6, z, bands=bands, gap=gap); no(ZONE, q(z=-721), q(z=841)); no(TIME, *[q([(t, v)]) for t in (-1, L) for v in (1, M)]); no(CLASS, *[q([(t, c)]) for t in (0, at(y, 8, 1)) for c in (-1, 256)]); ok(q([(T, 0), (0, 255)]), q(z=840), q(z=-720))
            y, v = ((2014, 1), (2022, M))[(bands + gap) % 2]; no(SIZE, trees_of(y, 60, 60, [(0, v)] * 100_001, bands=bands, gap=gap))

def chance(n, seed):
    """Questions made by chance, small enough that ties, gaps and reasons are common, and some with one word changed. The answers are those of model.py."""
    global group; group = 'by chance'; r = random.Random(seed); few = lambda *l: r.choice(l); some = lambda k, low, high: [M if r.random() < .25 else r.randint(low, high) for _ in range(k)]
    def a_step(n, labels, size): return step([r.randint(0, labels) for _ in range(few(1, 1, 2, 3))], r.randint(1, n), r.randint(0, 4), r.randint(-size, size), r.randint(0, labels), r.randint(0, 1))
    def trees_words(): return dict(last=few(2022, 2014, 2015, r.randint(2010, 2024)), from_world=few(2015, r.randint(2010, 2020)), from_sat=few(2017, r.randint(2010, 2020)), needs=few((1, 2, 2), [r.randint(1, 3) for _ in range(3)]), bands=r.randint(0, 3), gap=r.randint(0, 3))
    def glc(): return few(M, 10, 60, 51, 92, 50, 93)
    def times(y, k): days = [at(y, 7, 1) + D * few(0, 364, 363, -1, 365, r.randint(-5, 370), 31 * r.randint(0, 12) + few(-1, 0, 1)) for _ in range(few(1, 3, k + 1))]; return [few(*days) + few(0, D - 1, D // 2, r.randint(0, D)) for _ in range(k)]
    def scenes(y, k): size = few(2, 10, 5000); return [(t, few(0, 0, M, 9_999_999, 10_000_000, r.randint(0, 10 ** 8)), few(0, 0, 0, M, 1023, 1024, 2048, 4096, r.randint(0, 65_535)), *some(3, few(0, 0, -2), size)) for t in times(y, k)]
    def limit(): return few(CLOUD, CLOUD, 10 ** 8, r.randint(0, 10 ** 8))
    def classes(y, k): top = few(1, 2, 8); return [(t, c) for t, c in zip(times(y, k), some(k, 0, top))]
    def made(kind):
        k = few(0, 1, 2, 3, 4, 6); size = few(1, 3, 10, BIG)
        if kind == 1: return vote(few(M, r.randint(-size, size)), *(sorted((r.randint(-size, size), r.randint(-size, size))) for _ in range(few(1, 2, 3, 5))))
        if kind == 2: n = few(0, 1, 2, 3, 4, 4, 5, 9); return count([M if v is not M and v > 1 else v for v in some(n, 0, few(1, 1, 2))], [r.randint(1, few(n + 1, 2)) for _ in range(n)], r.randint(0, 3))
        if kind == 3: n = few(1, 2, 3); labels = few(1, 2, 4); return steps(few(M, *range(labels + 1)), some(n, -size, size), *(a_step(n, labels, size) for _ in range(k)))
        if kind == 4: n = few(1, 2, 3, 5); size = min(size, MILLION); series = some(n, -size, size); return nearest(series, [(r.randint(0, 4), [few(v, r.randint(-size, size)) if r.random() < .9 else M for v in series]) for _ in range(k)], [r.randint(0, 5) for _ in range(few(0, 1, 2))], few(1, 1, n, r.randint(1, n)))
        if kind == 5: v = lambda: some(4, 0, 1); return water(v(), v() + v(), few(M, 150_000, 149_999, r.randint(-MILLION, MILLION)), r.randint(0, 3), r.randint(0, 1))
        if kind == 6: return trees(few(2014, 2015, 2016, 2017, 2022, 2023), glc(), glc(), few(M, 0, 1, 1), few(M, 6, 13, 8), **trees_words())
        y = few(1970, 2022, 2023, 2199, r.randint(1970, 2199)); zone = few(0, 330, -330, r.randint(-720, 840)); fine = lambda l: [(max(0, t), *v) for t, *v in l]
        if kind == 7: given = some(few(0, 1, 2), -size, size); return label(y, few(M, 0, 0, 1), given, few(BUILT, BARE, SHRUBS, [a_step(3 + len(given), 2, few(5, MILLION)) for _ in range(k)]), fine(scenes(y, few(0, 1, 2, 5))), fine(classes(y, few(0, 1, 3, 8))), zone, limit())
        if kind == 8: return water_of(y, fine([(t, v) for t, v in zip(times(y, 9), [few(M, -16_000_001, -16_000_000, r.randint(-30 * MILLION, 0)) for _ in range(few(0, 4, 9))])]), fine(scenes(y, few(0, 1, 2))), fine(classes(y, few(0, 5, 20, 30))), zone, r.randint(0, 3), r.randint(0, 1), limit())
        y = few(2014, 2015, 2017, 2022, 2023); return trees_of(y, glc(), glc(), classes(y, few(0, 1, 3, 8)), few(M, 6, 13, 8), zone, **trees_words())
    for i in range(n):
        q = list(made(i % 9 + 1))
        if r.random() < .15: j = r.randrange(len(q)); q[j] = few(M, -1, 0, 1, 2, 3, 256, 101, 841, 2200, 10 ** 9 + 1, BIG + 1, T + 1, (q[j] or 0) + 1, (q[j] or 0) - 1); group = 'one word changed'
        else: group = 'by chance'
        case(f'{seed}/{i}', q, *model.values(q))

def everything(n=60_000, seed=1): asked.clear(); words(); of_images(); ends(); sentences(); order(); each(); chance(n, seed); return asked
def check(run, n=60_000, seed=1):
    every = everything(n, seed)
    with tempfile.TemporaryDirectory(prefix='image_labels-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, _, q, _ in every)); subprocess.run([run, a, b], check=True, capture_output=True, timeout=300); got = b.read_text().split('\n')[:-1]
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[3] != g]; mine = sum(model.answer([None if v == 'M' else int(v) for v in q.split()]) != w for g, _, q, w in every if g not in ('by chance', 'one word changed')); count = {}
    for x in every: count[x[0]] = count.get(x[0], 0) + 1
    for (g, name, q, w), v in bad[:10]: print(f'WRONG {g}, {name}: {q[:200]}\n  {v[:200]}\n  and not {w[:200]}')
    print('examples: ' + ', '.join(f'{v} {k}' for k, v in count.items()) + f'; {len(bad)} wrong, {mine} wrong in model.py'); return len(bad) + mine
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
