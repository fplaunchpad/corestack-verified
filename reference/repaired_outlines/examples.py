"""The worked examples of section 6 of rule_3.md, and those of section 8 that belong to it. Prints which agree."""
import sys
from fractions import Fraction

from repaired_outlines import answer

M = None
good = bad = 0


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def ask(*outlines, fill='odd'):
    got = answer({'question': 'repaired', 'fill': fill, 'outlines': list(outlines)})
    return got.get('refused') or got['answer']


def edges(outline, fill='odd'):
    return [tuple(tuple(Fraction(*v) for v in corner) for corner in edge) for edge in ask(outline, fill=fill)['outlines'][0][1]]


def rect(w, s, e, n):
    return [[w, s], [e, s], [e, n], [w, n]]


def ways(*corners):
    """The edges from each corner to the next and from the last to the first."""
    return list(zip(corners, corners[1:] + corners[:1]))


def ordered(its):
    return sorted(its, key=lambda edge: [(y, x) for x, y in edge])


FILLS = 'odd', 'round', 'side'
SQUARE = [((0, 0), (2, 0)), ((2, 0), (2, 2)), ((0, 2), (0, 0)), ((2, 2), (0, 2))]
for name, ring in (('the square', rect(0, 0, 2, 2)), ('the other direction', rect(0, 0, 2, 2)[::-1]), ('more corners', [[0, 0], [1, 0], [2, 0], [2, 1], [2, 2], [0, 2], [0, 0]])):
    check_that(f'6.1, {name}', [edges([[ring]], fill) for fill in FILLS], [SQUARE] * 3)
EIGHT = [[[[0, 0], [1, 2], [1, 0], [0, 1]]]]
C = (Fraction(1, 3), Fraction(2, 3))
EAST = [((1, 0), (1, 2)), ((1, 2), C), (C, (1, 0))]
WEST = [((0, 0), C), (C, (0, 1)), ((0, 1), (0, 0))]
check_that('6.2', [edges(EIGHT, fill) for fill in FILLS], [ordered(EAST + WEST)] * 2 + [ordered(EAST)])
check_that('6.3', [edges([[rect(0, 0, 2, 2)], [rect(2, 0, 4, 2)]], fill) for fill in FILLS], [ordered(ways((0, 0), (4, 0), (4, 2), (0, 2)))] * 3)
check_that('6.4', [edges([[rect(0, 0, 1, 1)], [rect(1, 1, 2, 2)]], fill) for fill in FILLS], [ordered(ways((0, 0), (1, 0), (1, 1), (0, 1)) + ways((1, 1), (2, 1), (2, 2), (1, 2)))] * 3)
TRACK = [[[[0, 0], [4, 0], [4, 4], [1, 4], [1, 1], [3, 1], [3, 3], [0, 3]]]]
hole = ways((1, 1), (1, 3), (3, 3), (3, 1))
check_that('6.5', [edges(TRACK), edges(TRACK, 'side')], [ordered(ways((0, 0), (4, 0), (4, 4), (1, 4), (1, 3), (0, 3)) + hole), ordered(ways((0, 0), (4, 0), (4, 4), (1, 4), (1, 3), (0, 3)))])
got = ask(*[M] * 999, [[rect(0, 0, 2, 2)]], [[[[0, 0], [2, 2]]]], [], [[[[0, 0], [2, 2], [4, 4], [2, 2]]]])
check_that('6.6', [[reason for reason, _ in got['outlines']], got['remain']], [[1] * 999 + [0, 2, 2, 2], [1_000]])
check_that('6.7', edges([[[[i, 0] for i in range(31)] + [[30, i] for i in range(1, 31)] + [[0, 30]]]]), ordered(ways((0, 0), (30, 0), (30, 30), (0, 30))))
check_that('6.8', [edges([[[[0, 0], [2, 0], [2, 2], [2, 3], [2, 2], [0, 2]]]], fill) for fill in FILLS], [SQUARE] * 3)
check_that('6.9', [edges([[rect(0, 0, 4, 4), rect(1, 1, 3, 3)]], fill) for fill in FILLS], [ordered(ways((0, 0), (4, 0), (4, 4), (0, 4)) + hole)] * 3)
OUT = [[rect(78 * 10**15, 59 * 10**15, 79 * 10**15, 60_001 * 10**12)]]
check_that('7.12', ask(OUT, fill='even'), 'Argument')
check_that('7.13', ask(OUT), 'Range')
print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
