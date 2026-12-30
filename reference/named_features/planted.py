"""Faults planted in copies of named_features.py, and how many of the made-up questions find each. planted.py [SEED [COUNT]].
The variable POOL is the number of processes, 1 without it.
A fault is a piece of the text of the program and what stands in its place. The copies are never written to a file."""
import multiprocessing
import os
import sys

import made_up

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = open(os.path.join(HERE, 'named_features.py')).read()

CORNER = "x, y = nearest(Fraction(m * (n * n - j * j), n * n + j * j)), nearest(Fraction(2 * m * n * j, n * n + j * j))"
SHAPES = "shapes = widened(outline, margin, q['round']) if margin else []"
CONVEX = "all(turn(a, b, (x, y)) >= 0"
CHOSEN = "chosen = large[:top]"
CUT = "cut = order == 'area' and 0 < top < len(large) and areas[large[top]] == areas[large[top - 1]]"
LARGE = "if area >= least]"
AREAS = "areas = [shared(polygon, outline, shapes) for polygon in polygons]"
SORT = "large.sort(key=lambda i: -areas[i])"
THROUGH = "any(p != r and (share_of(p, r, outline) > 0 or any(runs_through(p, r, shape) for shape in shapes)) for part in parts for p, r in zip(part, part[1:]))"
FIRST_NUMBER = "nearest(areas[i]), nearest(areas[i] / unit)"
NEED_WIDE = "    for shape in shapes:\n        for corner in shape:\n            need_position(corner)\n"
NEED_ARGUMENTS = "    need_number(margin, 0, 10**13)\n"
ENDS = "ends = {(tuple(min(edge)), tuple(max(edge))) for edge in all_edges(outline)}"

# name, then pairs of old and new text
FAULTS = [
    ('D is not rounded to whole units but down', CORNER, "x, y = m * (n * n - j * j) // (n * n + j * j), 2 * m * n * j // (n * n + j * j)"),
    ('D is not rounded', CORNER, "x, y = Fraction(m * (n * n - j * j), n * n + j * j), Fraction(2 * m * n * j, n * n + j * j)"),
    ('D has the corners of a regular shape', CORNER, "x, y = nearest(Fraction(m * __import__('math').cos(__import__('math').pi * j / 2 / n))), nearest(Fraction(m * __import__('math').sin(__import__('math').pi * j / 2 / n)))"),
    ('D has one corner in each quarter', "for j in range(n):", "for j in range(1):"),
    ('D has 16 corners in a quarter always', "m, n, points = margin, corners, []", "m, n, points = margin, 16, []"),
    ('D is a square', "    return hull(points)\n\n\ndef widened", "    return [(-m, -m), (m, -m), (m, m), (-m, m)]\n\n\ndef widened"),
    ('D is only the upper half', "for _ in range(4):", "for _ in range(2):"),
    ('the margin is 0', SHAPES, "shapes = []"),
    ('the margin is twice as wide', SHAPES, SHAPES.replace('margin,', '2 * margin,')),
    ('only the corners have a margin', "[(x + v, y + w) for x, y in edge for v, w in d]", "[(x + v, y + w) for x, y in edge[:1] for v, w in d]"),
    ('the last edge of a ring has no margin', "for edge in all_edges(outline)}", "for part in outline for ring in part for edge in list(zip(ring, ring[1:]))}"),
    ('holes have no margin', "for edge in all_edges(outline)}", "for edge in all_edges([part[:1] for part in outline])}"),
    ('the later parts have no margin', "for edge in all_edges(outline)}", "for edge in all_edges(outline[:1])}"),
    ('rings of one or two corners have no margin', "for edge in all_edges(outline)}", "for edge in all_edges([[ring for ring in part if len(ring) > 2] for part in outline])}"),
    ('a ring of one corner has no margin', ENDS, ENDS[:-1] + " if edge[0] != edge[1]}"),
    ('the wide outline has no inside but the margin', "    return inside(x, y, outline) or any(", "    return any(") ,
    ('the wide outline is the hull of the whole', SHAPES, "shapes = [hull([corner for shape in widened(outline, margin, q['round']) for corner in shape])] if margin and any(all_edges(outline)) else []"),
    ('the holes of the wide outline are filled', "areas = [shared(polygon, outline,", "areas = [shared(polygon, [part[:1] for part in outline],"),
    ('polygons go without the margin', AREAS, AREAS.replace('shapes)', '[])')),
    ('lines go without the margin', " or any(runs_through(p, r, shape) for shape in shapes)", ""),
    ('places go without the margin', "int(in_wide(*place, outline, shapes))", "int(inside(*place, outline))"),
    ('the area is that of the polygon', AREAS, "areas = [ground_area(polygon) for polygon in polygons]"),
    ('the area is counted once for each piece of the margin', "return ground_area(polygon, outline + near)", "return ground_area(polygon, outline) + sum(ground_area(polygon, [part]) for part in near)"),
    ('the areas are rounded first', AREAS, "areas = [Fraction(nearest(shared(polygon, outline, shapes))) for polygon in polygons]"),
    ('the areas are rounded down first', AREAS, "areas = [Fraction(int(shared(polygon, outline, shapes))) for polygon in polygons]"),
    ('`least` is not included', LARGE, "if area > least]"),
    ('`least` is asked of the rounded area', LARGE, "if nearest(area) >= least]"),
    ('all with an area are large', LARGE, "if area > 0]"),
    ('`area` is taken as `list`', "if order == 'area':", "if False:"),
    ('`list` is taken as `area`', "if order == 'area':", "if True:"),
    ('of equal areas the later is first', SORT, "large.sort(key=lambda i: (-areas[i], -i))"),
    ('the smallest is first', SORT, "large.sort(key=lambda i: areas[i])"),
    ('the order is that of the rounded areas', SORT, "large.sort(key=lambda i: -nearest(areas[i]))"),
    ('one more is chosen', CHOSEN, "chosen = large[:top + 1]"),
    ('`top` 0 is all', CHOSEN, "chosen = large[:top or None]"),
    ('the largest are chosen and given in the order of the list', CHOSEN, "chosen = sorted(large[:top])"),
    ('the first of the list are chosen before the order', CHOSEN, "chosen = [i for i in large if i in sorted(large)[:top]]"),
    ('`cut` is 0', CUT, "cut = 0"),
    ('`cut` is asked with `list` too', CUT, CUT.replace("order == 'area' and ", "")),
    ('`cut` is 1 when large ones are left out', CUT, "cut = order == 'area' and 0 < top < len(large)"),
    ('`cut` compares the rounded areas', CUT, "cut = order == 'area' and 0 < top < len(large) and nearest(areas[large[top]]) == nearest(areas[large[top - 1]])"),
    ('`cut` is 1 when two chosen ones are equal', CUT, "cut = order == 'area' and len({areas[i] for i in chosen}) < len(chosen)"),
    ('the number of large ones is that of the chosen', "'large': len(large)", "'large': len(chosen)"),
    ('the places in the list begin at 0', "[[i + 1, nearest", "[[i, nearest"),
    ('the places are those among the large ones', "[[i + 1, nearest(areas[i]), nearest(areas[i] / unit)] for i in chosen]", "[[n, nearest(areas[i]), nearest(areas[i] / unit)] for n, i in enumerate(chosen, 1)]"),
    ('the area in units is made from the rounded one', FIRST_NUMBER, "nearest(areas[i]), nearest(Fraction(nearest(areas[i]), unit))"),
    ('the area in units is rounded down', FIRST_NUMBER, "nearest(areas[i]), int(areas[i] / unit)"),
    ('the areas are given rounded down', "'areas': [nearest(area) for", "'areas': [int(area) for"),
    ('the border of the margin is out', CONVEX, "all(turn(a, b, (x, y)) > 0"),
    ('of the margin the east and north border are out', "any(in_convex(x, y, shape) for shape in shapes)", "any(inside(x, y, [[shape]]) for shape in shapes)"),
    ('a line on the border of the margin is outside', "if s < 0 and t < 0 or s == t < 0:", "if s <= 0 and t <= 0:"),
    ('of the margin the border on the east is out for a line', "if s < 0 and t < 0 or s == t < 0:", "if s < 0 and t < 0 or s == t < 0 or s == t == 0 and b[1] > a[1]:"),
    ('a line along an east or north side of the outline is inside', "share_of(p, r, outline) > 0 or any(", "share_of(p, r, outline) > 0 or (p, r) in all_edges(outline) or (r, p) in all_edges(outline) or any("),
    ('a line inside must have an end inside', THROUGH, "any(in_wide(*p, outline, shapes) for part in parts for p in part)"),
    ('a line with one point in common is inside', "    return low < high\n", "    return low <= high\n"),
    ('a line must be wholly inside', "share_of(p, r, outline) > 0 or any(runs", "share_of(p, r, outline) == 1 or any(runs"),
    ('only the first part of a line counts', "for part in parts for p, r in zip(part, part[1:])) for parts in lines]", "for part in parts[:1] for p, r in zip(part, part[1:])) for parts in lines]"),
    ('the parts of a line are closed', "for p, r in zip(part, part[1:])) for parts", "for p, r in zip(part, part[1:] + part[:1])) for parts"),
    ('the parts of a line are joined', "for part in parts for p, r in zip(part, part[1:])) for parts", "for part in [sum(parts, [])] for p, r in zip(part, part[1:])) for parts"),
    ('a missing place is outside', "None if place is None else int(", "0 if place is None else int("),
    ('a missing place is left out', "for place in places]}", "for place in places if place]}"),
    ('`margin` is not looked at', NEED_ARGUMENTS, ""),
    ('`round` is not looked at', "    need_number(q['round'], 1, 64)\n", ""),
    ('`order` is not looked at', "    need('Argument', order in ('area', 'list'))\n", ""),
    ('`least` of 0 is taken', "need_number(least, 1, 10**17)", "need_number(least, 0, 10**17)"),
    ('`least` above 10^17 is taken', "need_number(least, 1, 10**17)", "need_number(least, 1, 10**18)"),
    ('`top` is not looked at', "    need_number(top, 0, MILLION)\n", ""),
    ('`unit` is not looked at', "    need_number(unit, 1, 10**9)\n", ""),
    ('the outline is not looked at', "need_corners([outline, *polygons, *", "need_corners([*polygons, *"),
    ('the polygons are not looked at', "need_corners([outline, *polygons, *", "need_corners([outline, *"),
    ('the lines are not looked at', "need_corners([outline, *polygons, *([parts] for parts in lines)])", "need_corners([outline, *polygons])"),
    ('the places are not looked at', "            need_position(place)\n", "            pass\n"),
    ('the wide outline is not looked at', NEED_WIDE, ""),
    ('Range is asked before Argument', NEED_ARGUMENTS, "    need_corners([outline, *polygons, *([parts] for parts in lines)])\n" + NEED_ARGUMENTS),
]


def program(changes):
    text = SOURCE
    for old, new in zip(changes[::2], changes[1::2]):
        if text.count(old) != 1:
            sys.exit(f'{text.count(old)} places for {old!r}')
        text = text.replace(old, new)
    space = {'__name__': 'planted', '__file__': os.path.join(HERE, 'named_features.py')}
    exec(compile(text, 'planted', 'exec'), space)
    return space['answer']


def found_by(answer, questions):
    found = 0
    for q, wanted in questions:
        try:
            found += answer(q) != wanted
        except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError):
            found += 1
    return found


def one(i):
    return found_by(shared['answers'][i], shared['questions'])


# what the processes share: they are copies of this one, made after it is filled
shared = {}


def main():
    seed, count = (sys.argv[1:] + ['1', '2000'][len(sys.argv) - 1:])[:2]
    faults = [(name, program(changes)) for name, *changes in FAULTS]
    questions = [(q, wanted) for q, _, wanted in made_up.made(seed, int(count))]
    shared.update(answers=[answer for _, answer in faults], questions=questions)
    few = 0
    with multiprocessing.get_context('fork').Pool(int(os.environ.get('POOL', '1'))) as pool:
        for (name, _), found in zip(faults, pool.imap(one, range(len(faults)))):
            few += found < 20
            print(f'{found:6}  {name}' + ('  TOO FEW' if found < 20 else ''), flush=True)
    print(f'{len(faults)} faults, {few} found by fewer than 20 questions')
    if few:
        sys.exit(1)


if __name__ == '__main__':
    main()
