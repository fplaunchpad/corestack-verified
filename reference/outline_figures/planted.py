"""Faults planted in copies of outline_figures.py, and how many of the made-up questions find each. planted.py [SEED [COUNT [KIND]]].
A fault is a piece of the text of the program and what stands in its place. The steps from ../shape_chains/shape_chains.py stand in the
copy too, so that a fault can be in them. The copies are never written to a file."""
import os
import re
import sys

import made_up

HERE = os.path.dirname(os.path.abspath(__file__))
STEPS = open(os.path.join(HERE, '..', 'shape_chains', 'shape_chains.py')).read()
OWN = re.sub(r'\nfrom shape_chains import .*\n', '\n', open(os.path.join(HERE, 'outline_figures.py')).read())
SOURCE = STEPS[:STEPS.index('# ------------------------------------------------ section 2')] + STEPS[STEPS.index('def length_of'):STEPS.index('def share_of')] + OWN

CENTRE = "a, x, y = moments([part for outline in watersheds for part in outline])"
SIDE = "side(3 * a * place[0] - x, 3 * a * place[1] - y, axis)"
SIGN = "            sign = (-1 if a < 0 else 1) * (1 if n == 0 else -1)"
PERIMETER = "perimeter = sum(length_of(p, r, kx, ky) for p, r in all_edges(outline))"
AREA = "area = stored if q['area'] == 'stored' else nearest(ground_area(outline))"
FIGURE = "figure = [None, 4] if area is None else [None, 5] if area == 0 else [hundredths(perimeter, area), 0]"
K = "[hundredths(perimeter, area), 0]"
WHOLE = "return (roots.pop() + 1) // 2"
WIDTH = "        need('Centre', max(its) - min(its) <= 2 * DEGREE)"
POSITION = " and abs(centre[0]) <= 180 * 10**9 and abs(centre[1]) <= 60 * 10**9"
WHOLE_REGION = "[part for outline in watersheds for part in outline]"

# kind, name, then pairs of old and new text
FAULTS = [
    ('sides', 'the centre is rounded to 10^-9 degree first', SIDE, "side(place[0] - NANO * nearest(Fraction(x, 3 * a * NANO)), place[1] - NANO * nearest(Fraction(y, 3 * a * NANO)), axis)"),
    ('sides', 'the centre is rounded to a unit first', SIDE, "side(place[0] - nearest(Fraction(x, 3 * a)), place[1] - nearest(Fraction(y, 3 * a)), axis)"),
    ('sides', 'the centre is rounded down to a unit first', SIDE, "side(place[0] - x // (3 * a), place[1] - y // (3 * a), axis)"),
    ('sides', 'the sides are found with floating numbers', SIDE, "side(place[0] - x / (3 * a), place[1] - y / (3 * a), axis)"),
    ('sides', '`centre` is taken as `single`', "if axis == 'centre' and", "if False and"),
    ('sides', '`single` is taken as `centre`', "if axis == 'centre' and", "if"),
    ('sides', '`centre` only for a place on the centre and the latitude', "(east == 0 or north == 0)", "north == 0"),
    ('sides', '`centre` only for a place on the centre and the longitude', "(east == 0 or north == 0)", "east == 0"),
    ('sides', 'on the longitude counts as east', "0 if east == 0 else 1 if east > 0", "1 if east >= 0"),
    ('sides', 'on the longitude counts as west', "0 if east == 0 else 1 if east > 0", "1 if east > 0"),
    ('sides', 'on the latitude counts as north', "0 if north == 0 else 1 if north > 0", "1 if north >= 0"),
    ('sides', 'on the latitude counts as south', "0 if north == 0 else 1 if north > 0", "1 if north > 0"),
    ('sides', 'east and west are exchanged', "side(3 * a * place[0] - x,", "side(x - 3 * a * place[0],"),
    ('sides', 'north and south are exchanged', "3 * a * place[1] - y, axis", "y - 3 * a * place[1], axis"),
    ('sides', 'the sides go round the other way', "(1, 1): 2, (1, 0): 3, (1, -1): 4, (0, -1): 5, (-1, -1): 6, (-1, 0): 7, (-1, 1): 8", "(-1, 1): 2, (-1, 0): 3, (-1, -1): 4, (0, -1): 5, (1, -1): 6, (1, 0): 7, (1, 1): 8"),
    ('sides', 'the centre is that of the first watershed', WHOLE_REGION, "watersheds[0]"),
    ('sides', 'the centre is that of the first part', WHOLE_REGION, WHOLE_REGION + "[:1]"),
    ('sides', 'the centre is that of the last watershed', WHOLE_REGION, "watersheds[-1]"),
    ('sides', 'a part given twice counts once', CENTRE, "a, x, y = moments([part for i, part in enumerate(sum(watersheds, [])) if part not in sum(watersheds, [])[:i]])"),
    ('sides', 'the holes of later parts are left out', WHOLE_REGION, "[part if i == 0 else part[:1] for i, part in enumerate(sum(watersheds, []))]"),
    ('sides', 'all watersheds are one part', WHOLE_REGION, "[[ring for outline in watersheds for part in outline for ring in part]]"),
    ('sides', 'the holes are added', SIGN, "            sign = -1 if a < 0 else 1"),
    ('sides', 'the direction of a ring matters', SIGN, "            sign = 1 if n == 0 else -1"),
    ('sides', 'no centre gives the side 0', "found.append([None, 5])", "found.append([0, 0])"),
    ('sides', 'a missing place is blank also without a centre', "found.append([None, 5])", "found.append([None, 5 if place else 4])"),
    ('sides', 'a missing place has no answer', "found.append([None, 4])", "found.append([None, 5])"),
    ('sides', 'a missing place is left out', "found.append([None, 4])", "pass"),
    ('sides', 'a centre is rounded down', "[nearest(Fraction(v, 3 * a * NANO)) for v in (x, y)]", "[v // (3 * a * NANO) for v in (x, y)]"),
    ('sides', 'a centre at a half is rounded to the even', "[nearest(Fraction(v, 3 * a * NANO)) for v in (x, y)]", "[round(Fraction(v, 3 * a * NANO)) for v in (x, y)]"),
    ('sides', 'a centre that is no position is refused', "    found = []\n    for place", "    need('Centre', a <= 0 or abs(y) <= 180 * DEGREE * a and abs(x) <= 540 * DEGREE * a)\n    found = []\n    for place"),
    ('sides', 'a region wider or higher than two degrees is refused', "    found = []\n    for place", "    its = [corner for outline in watersheds for part in outline for ring in part for corner in ring]\n    need('Centre', all(max(v) - min(v) <= 2 * DEGREE for v in zip(*its)))\n    found = []\n    for place"),
    ('sides', 'a region without a centre is refused', "    found = []\n    for place", "    need('Centre', a > 0)\n    found = []\n    for place"),
    ('sides', 'an empty region is taken', "1 <= len(watersheds)", "0 <= len(watersheds)"),
    ('sides', 'a watershed with an empty outline is refused', "    found = []\n    for place", "    need('Size', [] not in watersheds)\n    found = []\n    for place"),
    ('sides', '`axis` is not looked at', "    need('Argument', axis in ('centre', 'single'))\n", ""),
    ('sides', 'the corners are not looked at', "    need_corners(watersheds)\n", ""),
    ('sides', 'the places are not looked at', "            need_position(place)\n    a, x", "            pass\n    a, x"),
    ('sides', 'Range is asked before Argument', "    need('Argument', axis in", "    need_corners(watersheds)\n    [need_position(place) for place in places if place]\n    need('Argument', axis in"),
    ('sides', 'Size is asked before Argument', "    need('Argument', axis in", "    need('Size', watersheds)\n    need('Argument', axis in"),
    ('sides', 'Range is asked before Size', "    need('Size', 1 <=", "    [need_position(place) for place in places if place]\n    need('Size', 1 <="),
    ('compactness', 'k is rounded down', WHOLE, "return roots.pop() // 2"),
    ('compactness', 'k is rounded up', WHOLE, "return roots.pop() // 2 + 1"),
    ('compactness', 'pi is 3.14159265', "for pi in (LEAST_PI, MOST_PI)", "for pi in [314159265 * 10**82]"),
    ('compactness', 'k is found with floating numbers', "    if len(roots) != 1:", "    roots = {2 * int(100 * perimeter / (2 * (3.141592653589793 * area) ** .5 * 10_000) + .5) - 1}\n    if len(roots) != 1:"),
    ('compactness', 'k is at least 1', WHOLE, "return max(1, (roots.pop() + 1) // 2)"),
    ('compactness', 'k of 0 is no answer', FIGURE, FIGURE + "\n    figure = [None, 5] if figure[0] == 0 else figure"),
    ('compactness', 'k is at most 999', WHOLE, "return min(999, (roots.pop() + 1) // 2)"),
    ('compactness', 'k is that of the perimeter in mm, nearest', K, "[hundredths(1_000 * nearest(Fraction(perimeter, 1_000)), area), 0]"),
    ('compactness', 'the area is that of m²', K, "[hundredths(perimeter, max(1, area // 10_000) * 10_000), 0]"),
    ('compactness', 'k is that of the drawn area before it is rounded', K, "[hundredths(perimeter * 10**9, nearest(ground_area(outline) * 10**18)) if q['area'] == 'drawn' and ground_area(outline) else hundredths(perimeter, area), 0]"),
    ('compactness', 'the drawn area is rounded down', AREA, AREA.replace('nearest(', 'int(')),
    ('compactness', 'the drawn area is that of kx and ky', AREA, AREA.replace('ground_area(outline)', 'measure([outline]) * kx * ky / (100 * DEGREE**2)')),
    ('compactness', 'the drawn area is that of A, so land in two parts counts twice', AREA, AREA.replace('ground_area(outline)', 'ground_area(outline) * Fraction(moments(outline)[0], 2) / measure([outline])')),
    ('compactness', '`stored` is taken as `drawn`', AREA, "area = nearest(ground_area(outline))"),
    ('compactness', '`drawn` is taken as `stored`', AREA, "area = stored"),
    ('compactness', 'a missing stored area is drawn', AREA, AREA.replace("q['area'] == 'stored'", "q['area'] == 'stored' and stored is not None")),
    ('compactness', 'a stored area of 0 is drawn', AREA, AREA.replace("q['area'] == 'stored'", "q['area'] == 'stored' and stored != 0")),
    ('compactness', 'a drawn area above 10^14 is refused', FIGURE, "need('Range', area is None or area <= STORED)\n    " + FIGURE),
    ('compactness', 'a drawn area above 10^14 is 10^14', AREA, AREA + "\n    area = area and min(area, STORED)"),
    ('compactness', 'a missing area has no answer', FIGURE, FIGURE.replace('4', '5')),
    ('compactness', 'an area of 0 is blank', FIGURE, FIGURE.replace('5', '4')),
    ('compactness', 'an area of 0 gives k 0', FIGURE, FIGURE.replace('[None, 5]', '[0, 0]')),
    ('compactness', 'the holes have no part in the perimeter', PERIMETER, PERIMETER.replace("all_edges(outline)", "all_edges([part[:1] for part in outline])")),
    ('compactness', 'the holes of later parts have no part in the perimeter', PERIMETER, PERIMETER.replace("all_edges(outline)", "all_edges([part if i == 0 else part[:1] for i, part in enumerate(outline)])")),
    ('compactness', 'the perimeter is that of the first part', PERIMETER, PERIMETER.replace("all_edges(outline)", "all_edges(outline[:1])")),
    ('compactness', 'the last corner is not joined to the first', PERIMETER, "perimeter = sum(length_of(p, r, kx, ky) for part in outline for ring in part for p, r in zip(ring, ring[1:]))"),
    ('compactness', 'a ring of two corners counts once', PERIMETER, "perimeter = sum(length_of(p, r, kx, ky) for part in outline for ring in part for p, r in edges_of(ring)[:1 if len(ring) == 2 else None])"),
    ('compactness', 'short rings have no length', PERIMETER, "perimeter = sum(length_of(p, r, kx, ky) for part in outline for ring in part for p, r in edges_of(ring) if len(ring) > 2)"),
    ('compactness', 'an edge that is given twice counts once', PERIMETER, "perimeter = sum(length_of(p, r, kx, ky) for p, r in {tuple(sorted([tuple(p), tuple(r)])) for p, r in all_edges(outline)})"),
    ('compactness', 'the edges are not rounded to thousandths of a mm', PERIMETER, "fine = [isqrt((((p[0] - r[0]) * kx)**2 + ((p[1] - r[1]) * ky)**2) * 10**12) for p, r in all_edges(outline)]\n    perimeter = nearest(Fraction(sum(fine), 10**18))"),
    ('compactness', 'the edges are rounded to a mm', PERIMETER, "perimeter = sum(1_000 * nearest(Fraction(length_of(p, r, kx, ky), 1_000)) for p, r in all_edges(outline))"),
    ('compactness', 'the perimeter is given rounded down', "nearest(Fraction(perimeter, 1_000))", "perimeter // 1_000"),
    ('compactness', 'a perimeter at a half is rounded to the even', "nearest(Fraction(perimeter, 1_000))", "round(Fraction(perimeter, 1_000))"),
    ('compactness', 'kx and ky are exchanged', "centre, kx, ky = scaled(outline)", "centre, ky, kx = scaled(outline)"),
    ('compactness', 'the scales are taken at the exact centre', "    return centre, *scales_at(centre[1])", "    a, _, y = moments(outline)\n    return centre, *scales_at.__wrapped__(Decimal(y) / (3 * a * NANO))"),
    ('compactness', 'an outline of any size has scales', WIDTH, "        pass"),
    ('compactness', 'an outline of exactly 2 degrees has none', WIDTH, WIDTH.replace('<=', '<')),
    ('compactness', 'a centre that is no position has scales', POSITION, ""),
    ('compactness', 'the corners of holes and short rings do not count for the width', "for part in outline for ring in part for corner in ring]\n        need('Centre'", "for part in outline for ring in part[:1] for corner in ring if len(ring) > 2]\n        need('Centre'"),
    ('compactness', '`area` is not looked at', "    need('Argument', q['area'] in ('stored', 'drawn'))\n", ""),
    ('compactness', 'the corners are not looked at', "    need_corners([outline])\n", ""),
    ('compactness', 'the stored area is not looked at', "    need('Range', stored is None or 0 <= stored <= STORED)\n", ""),
    ('compactness', 'the stored area is looked at only with `stored`', "stored is None or 0 <= stored", "stored is None or q['area'] == 'drawn' or 0 <= stored"),
    ('compactness', 'a stored area of 10^14 is refused', "<= stored <= STORED", "<= stored < STORED"),
    ('compactness', 'a stored area of 0 is refused', "or 0 <= stored", "or 0 < stored"),
    ('compactness', 'a missing area is blank before Centre is asked', "    centre, kx, ky = scaled(outline)", "    if q['area'] == 'stored' and not stored and moments(outline)[0] <= 0:\n        return {'compactness': [None, 4]}\n    centre, kx, ky = scaled(outline)"),
    ('compactness', 'Range is asked before Argument', "    need('Argument', q['area'] in", "    need_corners([outline])\n    need('Argument', q['area'] in"),
    ('compactness', 'Centre is asked before Range', "    need_corners([outline])\n    need('Range', stored", "    scaled(outline)\n    need_corners([outline])\n    need('Range', stored"),
]


def program(changes):
    text = SOURCE
    for old, new in zip(changes[::2], changes[1::2]):
        if text.count(old) != 1:
            sys.exit(f'{text.count(old)} places for {old!r}')
        text = text.replace(old, new)
    space = {'__name__': 'planted', '__file__': os.path.join(HERE, 'outline_figures.py')}
    exec(compile(text, 'planted', 'exec'), space)
    return space['answer']


def main():
    seed, count = (sys.argv[1:] + ['1', '2000'][len(sys.argv) - 1:])[:2]
    kinds = sys.argv[3:] or [*made_up.MAKE]
    faults = [(name, kind, program(changes)) for kind, name, *changes in FAULTS if kind in kinds]
    few = 0
    questions = {kind: [(q, wanted) for q, _, wanted in made_up.made(seed, int(count), kind)] for kind in kinds}
    for name, kind, answer in faults:
        found = 0
        for q, wanted in questions[kind]:
            try:
                found += answer(q) != wanted
            except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError):
                found += 1
        few += found < 20
        print(f'{found:6}  {kind}: {name}' + ('  TOO FEW' if found < 20 else ''), flush=True)
    print(f'{len(faults)} faults, {few} found by fewer than 20 questions')
    if few:
        sys.exit(1)


if __name__ == '__main__':
    main()
