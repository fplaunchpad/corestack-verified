"""The examples of section 6 with the parts of an outline, and wrong answers that check_parts has to refuse."""
import sys
from collections import Counter
from fractions import Fraction

from check_parts import check_parts, check_points, ways
from parts import answer, numbers, text

FILLS = 'odd', 'round', 'side'
bad = 0


def say(name, ok, more=''):
    global bad
    bad += not ok
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': {more}'))


def rect(w, s, e, n):
    return [(w, s), (e, s), (e, n), (w, n)]


def ask(*outlines, fill='odd'):
    return answer({'question': 'repaired', 'fill': fill, 'outlines': [None if o is None else [[[list(c) for c in ring] for ring in part] for part in o] for o in outlines]})


def example(name, outline, expected, fills=FILLS):
    for fill in fills:
        (reason, parts), = ask(outline, fill=fill)
        edges = [edge for part in expected for ring in part for edge in ways(ring)]
        say(f'{name} {fill}', (reason, parts) == (0, expected) and not check_parts(edges, parts) and check_points(outline, fill, parts), text([(reason, parts)]))


SQUARE = rect(0, 0, 2, 2)
example('6.1 the square', [[SQUARE]], [[SQUARE]])
example('6.1 the other direction', [[SQUARE[::-1]]], [[SQUARE]])
example('6.1 more corners', [[[(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (0, 2), (0, 0)]]], [[SQUARE]])
c = Fraction(1, 3), Fraction(2, 3)
EIGHT = [[[(0, 0), (1, 2), (1, 0), (0, 1)]]]
WEST, EAST = [(0, 0), c, (0, 1)], [(1, 0), (1, 2), c]
example('6.2', EIGHT, [[WEST], [EAST]], ('odd', 'round'))
example('6.2', EIGHT, [[EAST]], ('side',))
example('6.3', [[SQUARE], [rect(2, 0, 4, 2)]], [[rect(0, 0, 4, 2)]])
CORNER = [[rect(0, 0, 1, 1)], [rect(1, 1, 2, 2)]]
example('6.4', CORNER, CORNER)
TRACK = [[[(0, 0), (4, 0), (4, 4), (1, 4), (1, 1), (3, 1), (3, 3), (0, 3)]]]
OUTER = [(0, 0), (4, 0), (4, 4), (1, 4), (1, 3), (0, 3)]
example('6.5', TRACK, [[OUTER, [(1, 1), (1, 3), (3, 3), (3, 1)]]], ('odd',))
example('6.5', TRACK, [[OUTER]], ('round', 'side'))
got = ask(*[None] * 999, [[SQUARE]], [[[(0, 0), (2, 2)]]], [], [[[(0, 0), (2, 2), (4, 4), (2, 2)]]])
say('6.6', got == [(1, [])] * 999 + [(0, [[SQUARE]]), (2, []), (2, []), (2, [])], text(got[999:]))
example('6.7', [[[(i, 0) for i in range(31)] + [(30, i) for i in range(1, 31)] + [(0, 30)]]], [[rect(0, 0, 30, 30)]])
example('6.8', [[[(0, 0), (2, 0), (2, 2), (2, 3), (2, 2), (0, 2)]]], [[SQUARE]])
FOUR = rect(0, 0, 4, 4)


def hole(*corners):
    return corners[:1] + corners[:0:-1]


example('6.9', [[FOUR, rect(1, 1, 3, 3)]], [[FOUR, [(1, 1), (1, 3), (3, 3), (3, 1)]]])
example('6.10', [[FOUR, [(0, 0), (2, 1), (1, 2)]]], [[FOUR, [(0, 0), (1, 2), (2, 1)]]])
FIVE = rect(0, 0, 5, 5)
LOWEST = (2, 1), (1, 2), (3, 2), (2, 3)
FOUR_HOLES = [[FIVE] + [rect(x, y, x + 1, y + 1) for x, y in LOWEST]]
TWELVE = [(2, 1), (2, 2), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4), (3, 3), (4, 3), (4, 2), (3, 2), (3, 1)]
AROUND = [[FIVE, TWELVE], [rect(2, 2, 3, 3)]]
example('6.11', FOUR_HOLES, AROUND)
SLANTED = [[FOUR, [(0, 0), (3, 1), (4, 4), (1, 3)]]]
example('6.12', SLANTED, [[[(0, 0), (4, 0), (4, 4), (3, 1)]], [[(0, 0), (1, 3), (4, 4), (0, 4)]]])
example('6.13', [[FIVE, rect(1, 1, 2, 2), rect(2, 2, 3, 3)]], [[FIVE, [(1, 1), (1, 2), (2, 2), (2, 1)], [(2, 2), (2, 3), (3, 3), (3, 2)]]])
NESTED = [[rect(0, 0, 9, 9), [(1, 1), (1, 8), (8, 8), (8, 1)]], [rect(2, 2, 7, 7)]]
example('6.14', [[rect(0, 0, 9, 9), rect(1, 1, 8, 8)], [rect(2, 2, 7, 7)]], NESTED)
far = [(78 * 10**15, 59 * 10**15), (79 * 10**15, 59 * 10**15), (79 * 10**15, 60_001 * 10**12)]
say('7.12', ask([[far]], fill='even') == 'Argument')
say('7.13', ask([[far]]) == 'Range')
say('the numbers', numbers(ask(EIGHT, None, [])) == [0, 2, 1, 3, 0, 1, 0, 1, 1, 3, 2, 3, 0, 1, 1, 1, 1, 3, 1, 1, 0, 1, 1, 1, 2, 1, 1, 3, 2, 3, 1, 0, 2, 0])


# ================================================ wrong answers

def refused(name, right, parts, expected):
    """The wrong answer has to fail at the conditions that are named, and at no other."""
    edges = [edge for part in right for ring in part for edge in ways(ring)]
    say(f'right before: {name}', not check_parts(edges, right), check_parts(edges, right))
    found = check_parts(edges, parts)
    say(f'refused at {", ".join(expected)}: {name}', set(found) == set(expected), found)


def backwards(ring):
    return ring[:1] + ring[:0:-1]


small, touching = [(1, 1), (1, 2), (2, 2), (2, 1)], [(2, 2), (2, 3), (3, 3), (3, 2)]
two = [[rect(0, 0, 5, 5), small], [rect(6, 0, 9, 9)]]
refused('a hole in the wrong part', two, [[two[0][0]], [two[1][0], small]], '8')
refused('a hole as a part, the other way round', two, [[two[0][0]], two[1], [backwards(small)]], '58')
refused('one part with the four holes of 6.11', AROUND, [[FIVE] + [backwards(rect(x, y, x + 1, y + 1)) for x, y in LOWEST]], '9')
refused('one part for 6.12', [[[(0, 0), (4, 0), (4, 4), (3, 1)]], [[(0, 0), (1, 3), (4, 4), (0, 4)]]], [[FOUR, [(0, 0), (1, 3), (4, 4), (3, 1)]]], '9')
refused('two parts in one ring', CORNER, [[[(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (1, 2), (1, 1), (0, 1)]]], '6')
refused('two holes in one ring', [[FIVE, small, touching]], [[FIVE, [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 2), (2, 2), (2, 1)]]], '6')
refused('a hole joined to the outer ring', [[FOUR, [(0, 0), (1, 2), (2, 1)]]], [[[(0, 0), (4, 0), (4, 4), (0, 4), (0, 0), (1, 2), (2, 1)]]], '6')
refused('a hole the wrong way round', [[FIVE, small]], [[FIVE, backwards(small)]], '57')
refused('an outer ring the wrong way round', [[FIVE, small]], [[backwards(FIVE), small]], '57')
refused('hole and outer ring exchanged', [[FIVE, small]], [[small, FIVE]], '78')
refused('a hole left out', [[FIVE, small]], [[FIVE]], '5')
refused('an edge left out', [[FIVE]], [[FIVE[:3]]], '5')
refused('a ring twice in two parts', two, [two[0], two[1], two[1]], '58')
refused('a hole twice', [[FIVE, small]], [[FIVE, small, small]], '589')
refused('an edge there and back', [[FIVE]], [[FIVE, [(1, 1), (2, 2)]]], '5')
refused('the island as a part of its own in the wrong order', NESTED, NESTED[::-1], ('order',))
refused('the island without the hole around it', NESTED, [[NESTED[0][0]], [NESTED[1][0], NESTED[0][1]]], '8')
refused('two parts that lie on one another', NESTED, [[NESTED[0][0]], NESTED[1]], '58')
refused('holes in another order', [[FIVE, small, touching]], [[FIVE, touching, small]], ('order',))
refused('a ring that begins elsewhere', [[FIVE, small]], [[FIVE, small[1:] + small[:1]]], ('order',))
refused('two holes from one corner in another order', [[FOUR, [(1, 1), (1, 2), (2, 3)], [(1, 1), (3, 2), (2, 1)]]], [[FOUR, [(1, 1), (3, 2), (2, 1)], [(1, 1), (1, 2), (2, 3)]]], ('order',))
refused('a ring without an edge', [[FIVE]], [[FIVE, []]], ('ring',))
print(f'{bad} differ')
sys.exit(bad > 0)
