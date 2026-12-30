"""Faults planted in copies of shape_chains.py, and how many of the made-up questions find each. planted.py [SEED [COUNT [KIND]]].
Questions with a ring of more than 24 corners take most of the time: in `watersheds`, `body` and `rivers` only the faults in the length of a ring are looked for in them.
A fault is a piece of the text of the program and what stands in its place. The copies are never written to a file."""
import os
import sys

import made_up

SOURCE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'shape_chains.py')).read()
EVERY = ('watersheds', 'settlements', 'works', 'body', 'rivers')

GROUND = '    return measure(outlines, cell_area) / 10**25'
CENTRE = "    return [nearest(Fraction(x, 3 * a * NANO)), nearest(Fraction(y, 3 * a * NANO))] if a > 0 else None"
SCALES = '    return centre, *scales_at(centre[1])'
SIGN = "            sign = (-1 if a < 0 else 1) * (1 if n == 0 else -1)"
PLACE = "            passes = (bx - ax) * (y - ay) - (x - ax) * (by - ay)\n            count += passes > 0 if by > ay else passes < 0"
INSIDE = "any(sum(in_ring(x, y, ring) for ring in part) % 2 == 1 for part in outline)"
TOGETHER = "together = [part for number in chosen for part in regions[number]]"
VILLAGE = "'centre': centre_of(together)"
CHOICE = "choice = {number: outline for number, outline in regions.items() if among == 'all' or number in chosen}"
FULL = "    regions = regions_of(lines)\n    states = "
STATES = "states = [place(position, regions, pick) for position in q['settlements']]"
WELLS = "wells = [place(position, choice, pick) for position in q['wells']]"
ITS = "its = [] if position is None else sorted(number for number, outline in regions.items() if inside(*position, outline))"
AREA = "    area = measure([outline]) * kx * ky / (100 * DEGREE**2)"
MARGIN = "margin = q['grow'] if area < q['small'] else 0"
MAPS = "order, catchment = (largest(grid, outline, kx, ky, margin, q['take']) for grid in maps)"
LENGTH = "share_of(p, q, outline) * length_of(p, q, kx, ky)"
SUM = "nearest(sum(length for _, length in groups[key]) / 1_000)"
POLYGONS = "[nearest(ground_area(outline, shape)) for _, shape in polygons]"
SIZES = "x0, y0, dx, dy = (grid[name] for name in ('x0', 'y0', 'dx', 'dy'))"
VALUES = "values = [value for value in taken if value is not None"
EIGHT = "round(v / 10**7) * 10**7"
WIDTH = "        need('Centre', max(its) - min(its) <= 2 * DEGREE)"
POSITION = " and abs(centre[0]) <= 180 * 10**9 and abs(centre[1]) <= 60 * 10**9"


def of(kinds, name, *changes):
    return [(kind, name, *changes) for kind in kinds]



def cut(name, form):
    """In all kinds, with each outline of the question in the form given."""
    its = form.format('outline')
    pairs = f"[[number, {its}] for number, outline in q['%s']]"
    return [
        ('watersheds', name, "q['least'], q['outlines'], ", f"q['least'], [None if outline is None else {its} for outline in q['outlines']], "),
        ('settlements', name, "q['among'], q['watersheds']", "q['among'], " + pairs % 'watersheds'),
        ('works', name, "lines = q['regions']", "lines = " + pairs % 'regions'),
        ('body', name, "outline, maps = q['outline'], ", f"outline, maps = {form.format("q['outline']")}, "),
        ('rivers', name, "polygons = q['outline'], ", f"polygons = {form.format("q['outline']")}, "),
    ]


# kind, name, then pairs of old and new text
FAULTS = [
    # a hand-over that rounds
    ('watersheds', 'the drawn area is rounded before the limit', "[None if outline is None else ground_area(outline) for", "[None if outline is None else nearest(ground_area(outline)) for"),
    ('watersheds', 'the drawn area is cut to whole m² before the limit', "[None if outline is None else ground_area(outline) for", "[None if outline is None else floor(ground_area(outline) / 10_000) * 10_000 for"),
    ('watersheds', 'the area is given rounded down', "None if area is None else nearest(area)", "None if area is None else floor(area)"),
    ('settlements', 'the positions have 8 decimals', "    x, y = position\n    if pick", f"    x, y = ({EIGHT} for v in position)\n    if pick"),
    ('works', 'the positions have 8 decimals', ITS, ITS.replace('*position', f'*({EIGHT} for v in position)')),
    ('settlements', 'only the positions of the wells have 8 decimals', WELLS, f"wells = [place(position and [{EIGHT} for v in position], choice, pick) for position in q['wells']]"),
    ('settlements', 'only the positions of the settlements have 8 decimals', STATES, f"states = [place(position and [{EIGHT} for v in position], regions, pick) for position in q['settlements']]"),
    ('settlements', 'the centres have 8 decimals', CENTRE, CENTRE.replace('nearest(Fraction(', '10 * nearest(Fraction(1, 10) * Fraction(')),
    ('settlements', 'the centre of the village is the mean of the centres', VILLAGE, "'centre': (lambda cs: [nearest(Fraction(sum(c[i] for c in cs), len(cs))) for i in (0, 1)] if cs else None)([c for c in map(centre_of, (regions[n] for n in chosen)) if c])"),
    ('settlements', 'the centre of the village is made from the rounded centres and the areas', VILLAGE, "'centre': (lambda cs: [nearest(Fraction(sum(c[i] * a for c, a in cs), sum(a for _, a in cs))) for i in (0, 1)] if cs else None)([(centre_of(regions[n]), moments(regions[n])[0]) for n in chosen if centre_of(regions[n])])"),
    *of(('settlements', 'body', 'rivers'), 'a centre is rounded down', CENTRE, CENTRE.replace('nearest', 'floor')),
    *of(('settlements', 'body', 'rivers'), 'a centre at a half is rounded to the even', CENTRE, CENTRE.replace('nearest', 'round')),
    ('body', 'the area is rounded before the limit', AREA, AREA.replace('= ', '= Fraction(nearest(') + '))'),
    ('body', 'the area is given rounded down', "'area': nearest(area)", "'area': floor(area)"),
    ('body', 'the area in square degrees is rounded to 10^-12', AREA, "    area = Fraction(nearest(measure([outline]) / 10**18)) * kx * ky / 10**14"),
    *of(('body', 'rivers'), 'the scales are taken at the exact centre', SCALES, "    a, _, y = moments(outline)\n    with localcontext() as context:\n        context.prec = 70\n        return centre, *scales_at.__wrapped__(Decimal(y) / (3 * a * NANO))"),
    *of(('body', 'rivers'), 'the scales are taken at a centre with 5 decimals', SCALES, "    return centre, *scales_at(nearest(Fraction(centre[1], 10_000)) * 10_000)"),
    *of(('body', 'rivers'), 'the scales are taken at the south side', SCALES, "    return centre, *scales_at(min(c[1] for part in outline for ring in part for c in ring) // NANO)"),
    *of(('body', 'rivers'), 'the scales are taken at the middle of the box', SCALES, "    return centre, *scales_at((max(its) + min(its)) // (2 * NANO))"),
    *of(('body', 'rivers'), 'the scales are taken at the mean of the corners', SCALES, "    return centre, *scales_at(sum(its) // (len(its) * NANO))"),
    *of(('body', 'rivers'), 'the scales are taken at the equator', SCALES, "    return centre, *scales_at(0)"),
    *of(('body', 'rivers'), 'the scales are taken at the longitude', SCALES, "    return centre, *scales_at(centre[0])"),
    *of(('body', 'rivers'), 'kx and ky are exchanged', SCALES, "    return centre, *scales_at(centre[1])[::-1]"),
    *of(('body', 'rivers'), 'the scales are rounded down', "def scales_at(latitude):", "def scales_at(latitude, whole=int):"),
    ('rivers', 'the length of each line is rounded', "append((number, length))", "append((number, 1_000 * nearest(length / 1_000)))"),
    ('rivers', 'the length of each edge in the outline is rounded to a mm', LENGTH, f"1_000 * nearest({LENGTH} / 1_000)"),
    ('rivers', 'the length of each edge in the outline is rounded to thousandths', LENGTH, f"nearest({LENGTH})"),
    ('rivers', 'the whole edge is rounded to a mm', LENGTH, "share_of(p, q, outline) * 1_000 * nearest(Fraction(length_of(p, q, kx, ky), 1_000))"),
    ('rivers', 'the whole edge is rounded down to thousandths', "    return (isqrt(square) + 1) // 2", "    return isqrt(square) // 2"),
    ('rivers', 'the whole edge is taken to a millionth of a mm', LENGTH, "share_of(p, q, outline) * Fraction(isqrt(((q[0] - p[0]) * kx)**2 + ((q[1] - p[1]) * ky)**2), 10**12)"),
    ('rivers', 'the length of a river is rounded down', SUM, SUM.replace('nearest(', 'floor(')),
    ('rivers', 'a length at a half is rounded to the even', SUM, SUM.replace('nearest(', 'round(')),
    ('rivers', 'the area of a polygon is rounded down', POLYGONS, POLYGONS.replace('nearest(', 'floor(')),
    # a hand-over that takes another place
    ('watersheds', 'the stored area of the watershed before', "enumerate(zip(drawn, stored), 1)", "enumerate(zip(drawn, stored[-1:] + stored[:-1]), 1)"),
    ('watersheds', 'the numbers of the watersheds begin at 0', "zip(drawn, stored), 1)", "zip(drawn, stored), 0)"),
    ('watersheds', 'the numbers count only the watersheds with an outline', "remain.append(number)", "remain.append(number - sum(d is None for d in drawn[:number]))"),
    ('settlements', 'a well has the watershed of the first settlement', WELLS, WELLS + "\n    wells = [states[0] if state[0] == 1 and states and states[0][0] == 1 else state for state in wells]"),
    ('settlements', 'a well has the next watershed', WELLS, WELLS + "\n    turn = list(regions)\n    wells = [[s, turn[(turn.index(n) + 1) % len(turn)]] if n else [s, n] for s, n in wells]"),
    ('settlements', '`all` is taken as `chosen`', CHOICE, CHOICE.replace("among == 'all' or ", '')),
    ('settlements', '`chosen` is taken as `all`', CHOICE, "choice = regions"),
    ('settlements', 'a well is looked for among all, and then it must be chosen', WELLS, "wells = [w if w[1] in choice or w[0] != 1 else [2, 0] for w in (place(position, regions, pick) for position in q['wells'])]"),
    ('settlements', 'the chosen are looked at by their number', CHOICE, CHOICE.replace("regions.items()", "sorted(regions.items(), key=lambda each: each[0] if among == 'chosen' else 0)")),
    ('settlements', 'the watersheds are looked at in the order in which they are chosen', CHOICE, CHOICE + "\n    if among == 'chosen':\n        choice = {number: regions[number] for _, number in states if number}"),
    ('settlements', 'a well is always placed by `first`', WELLS, WELLS.replace('pick', "'first'")),
    ('settlements', 'a well is always placed by `largest`', WELLS, WELLS.replace('pick', "'largest'")),
    ('settlements', 'a settlement is always placed by `first`', STATES, STATES.replace('pick', "'first'")),
    ('settlements', 'a settlement is always placed by `largest`', STATES, STATES.replace('pick', "'largest'")),
    ('settlements', 'the centres are in the order of the list', "for number in sorted(chosen)]", "for number in regions if number in chosen]"),
    ('settlements', 'each centre is that of the first line of the number', "[number, centre_of(regions[number])]", "[number, centre_of(dict(reversed(lines))[number])]"),
    ('settlements', 'the centres are those of the village', "[number, centre_of(regions[number])]", "[number, centre_of([part for n in chosen for part in regions[n]])]"),
    ('settlements', 'the centre of the village is that of all watersheds', TOGETHER, "together = [part for number in regions for part in regions[number]] if chosen else []"),
    ('settlements', 'the centre of the village is that of the first chosen', TOGETHER, "together = regions[min(chosen)] if chosen else []"),
    ('settlements', 'a watershed counts once for each of its settlements', TOGETHER, "together = [part for _, number in states if number for part in regions[number]]"),
    ('settlements', 'the parts of the village are one part', TOGETHER, TOGETHER + "\n    together = [[ring for part in together for ring in part]]"),
    ('settlements', 'the watersheds of the wells are chosen too', FULL + STATES[9:], FULL + STATES[9:] + "\n    chosen_by_wells = [place(position, regions, pick) for position in q['wells']]", "for state, number in states if state == 1}", "for state, number in states + chosen_by_wells if state == 1}"),
    ('settlements', 'one lost settlement makes all states lost', STATES, STATES + "\n    states = [[3, 0]] * len(states) if [3, 0] in states else states"),
    ('settlements', 'a settlement without a position is left out', STATES, STATES.replace("q['settlements']]", "q['settlements'] if position is not None]")),
    ('settlements', 'a well without a position is left out', WELLS, WELLS.replace("q['wells']]", "q['wells'] if position is not None]")),
    ('settlements', 'a lost position is outside', "        return [3, 0]", "        return [2, 0]"),
    ('works', 'the region of the work before', "    for position, stamp, kind in q['works']:\n        its", "    before = []\n    for position, stamp, kind in q['works']:\n        its", "        its = its if q['shared']", "        its, before = before, its\n        its = its if q['shared']"),
    ('works', 'a lost position is that of the work before', "    for position, stamp, kind in q['works']:\n        its", "    before = None\n    for position, stamp, kind in q['works']:\n        position = before = position or before\n        its"),
    ('works', 'the works without a position are left out', "    for position, stamp, kind in q['works']:\n        its", "    for position, stamp, kind in q['works']:\n        if position is None:\n            continue\n        its"),
    ('works', 'only the works outside without a position are counted as such', "        nowhere += position is None", "        nowhere += position is None and year_of(stamp) is not None"),
    ('works', '`shared` is always 1', "its if q['shared'] else its[:1]", "its"),
    ('works', '`shared` is always 0', "its if q['shared'] else its[:1]", "its[:1]"),
    ('works', 'with `shared` 0 the region is the first in the list', "its if q['shared'] else its[:1]", "its if q['shared'] else [n for n in regions if n in its][:1]"),
    ('works', 'a work counts once for each line of a region', "            for number in its:\n", "            for number in [n for n, outline in lines if n in its and inside(*position, outline)]:\n"),
    ('works', 'a work with two regions counts twice in the counted works', "            counted += 1", "            counted += len(its)"),
    ('works', 'the regions are in the order of the list', "for number in sorted(regions)}", "for number in regions}"),
    ('works', 'regions without a work have no line', "        table.append([number, years, total, int(total < q['least'])])", "        if total:\n            table.append([number, years, total, int(total < q['least'])])"),
    ('works', 'the total does not count kind 0', "total = sum(map(sum, years))", "total = sum(sum(year[1:]) for year in years)"),
    ('works', 'the total does not count the last year', "total = sum(map(sum, years))", "total = sum(map(sum, years[:-1]))"),
    ('works', 'a total at `least` is low', "int(total < q['least'])", "int(total <= q['least'])"),
    ('works', 'the last year is another year', "elif not first <= year <= last:", "elif not first <= year < last:"),
    ('works', 'the first year is another year', "elif not first <= year <= last:", "elif not first < year <= last:"),
    ('works', '`unknown` 1 leaves kind 0', "[7 if kind == 0 and unknown == 1 else kind]", "[kind]"),
    ('works', '`unknown` 0 makes kind 0 to 7', "[7 if kind == 0 and unknown == 1 else kind]", "[kind or 7]"),
    ('works', '`unknown` 2 counts kind 0', "elif kind == 0 and unknown == 2:", "elif False:"),
    ('works', 'outside is asked before left out', "        elif kind == 0 and unknown == 2:\n            left_out += 1\n        elif not its:\n            outside += 1", "        elif not its:\n            outside += 1\n        elif kind == 0 and unknown == 2:\n            left_out += 1"),
    ('works', 'left out is asked before other years', "elif not first <= year <= last:", "elif kind == 0 and unknown == 2:\n            left_out += 1\n        elif not first <= year <= last:"),
    ('works', 'outside is asked before the year', "        if year is None:\n            undated", "        if not its:\n            outside += 1\n        elif year is None:\n            undated"),
    ('works', 'a stamp after 2200 or before 1900 is another year', "if not 1_900 <= year <= 2_200 or", "if"),
    ('body', 'the catchment is read from the map of the orders', "maps = q['outline'], (q['order'], q['catchment'])", "maps = q['outline'], (q['order'], q['order'])"),
    ('body', 'the two maps are exchanged', "    order, catchment = (largest", "    catchment, order = (largest"),
    ('body', 'the catchment is read with the grid of the orders', MAPS, MAPS.replace("largest(grid,", "largest({**q['order'], 'rows': grid['rows']},")),
    ('body', 'the catchment is taken at the pixel of the largest order alone', MAPS, MAPS + "\n    catchment = catchment if order[0] is not None else [None, catchment[1], 0]"),
    ('body', 'the margin is 0', MARGIN, "margin = 0"),
    ('body', 'the margin is always `grow`', MARGIN, "margin = q['grow']"),
    ('body', 'the margin is given and not used', "largest(grid, outline, kx, ky, margin, q['take'])", "largest(grid, outline, kx, ky, 0, q['take'])"),
    ('body', 'an area at `small` has the margin', MARGIN, "margin = q['grow'] if area <= q['small'] else 0"),
    ('body', 'with `touched` the margin is 0', MARGIN, MARGIN + "\n    margin = margin if q['take'] == 'centre' else 0"),
    ('body', 'the area is that of the strips', AREA, "    area = ground_area(outline)"),
    ('body', 'the area is that of A, so parts that overlap count twice', AREA, "    area = Fraction(moments(outline)[0], 2) * kx * ky / (100 * DEGREE**2)"),
    ('body', 'the area is taken with ky twice', AREA, AREA.replace('kx * ky', 'ky * ky')),
    ('body', 'the way to a side is taken with kx alone', "if margin > 0 and near_edge(x, y, edges, kx, ky, margin)", "if margin > 0 and near_edge(x, y, edges, kx, kx, margin)"),
    ('rivers', 'the area of a polygon is taken with kx and ky', POLYGONS, "[nearest(measure([outline, shape]) * kx * ky / (100 * DEGREE**2)) for _, shape in polygons]"),
    ('rivers', 'the area of a polygon is the whole of it', POLYGONS, "[nearest(ground_area(shape)) for _, shape in polygons]"),
    ('rivers', 'a polygon is 0 when it is not wholly in the outline', POLYGONS, "[nearest(a) if a == ground_area(shape) else 0 for a, shape in ((ground_area(outline, shape), shape) for _, shape in polygons)]"),
    ('rivers', 'the length is the whole of the line', LENGTH, "length_of(p, q, kx, ky)"),
    ('rivers', 'a line counts whole when it is in the outline somewhere', LENGTH, "(share_of(p, q, outline) > 0) * length_of(p, q, kx, ky)"),
    ('rivers', 'the parts of a line are joined', "for part in parts for p, q in zip(part, part[1:])", "for part in [[c for part in parts for c in part]] for p, q in zip(part, part[1:])"),
    ('rivers', 'only the first part of a line counts', "for part in parts for p, q", "for part in parts[:1] for p, q"),
    ('rivers', 'the parts of a line are closed', "zip(part, part[1:])", "zip(part, part[1:] + part[:1])"),
    ('rivers', 'only the first line of a river counts', SUM, "nearest(Fraction(groups[key][0][1]) / 1_000)"),
    ('rivers', 'a line given twice counts once', SUM, "nearest(sum({repr(lines[n - 1][1]): length for n, length in groups[key]}.values()) / 1_000)"),
    ('rivers', 'the last line of a river is given', "[groups[key][0][0],", "[groups[key][-1][0],"),
    ('rivers', 'the lines are counted from 0', "in enumerate(lines, 1):\n        length", "in enumerate(lines):\n        length"),
    ('rivers', 'the names are taken as they are written', "text = '' if text is None else cleaned(text)", "text = text or ''"),
    ('rivers', 'lines without a name are left out', "for key in sorted(groups)]", "for key in sorted(groups) if key != (1, '')]"),
    ('rivers', 'lines without a name are first', "return (1, '')", "return (-1, '')"),
    ('rivers', 'a river without a length is left out', "for key in sorted(groups)]", "for key in sorted(groups) if sum(length for _, length in groups[key])]"),
    ('rivers', 'the rivers are in the order of their first lines', "for key in sorted(groups)]", "for key in groups]"),
    ('rivers', 'the names are in the order of their halves', "else (0, text)", "else (0, text.encode('utf-16-be'))"),
    # areas
    *of(('watersheds', 'rivers'), 'K is that of the strip of the south end', GROUND, "    corners = [c[1] for part in outlines[0] for ring in part for c in ring]\n    return measure(outlines) * (cell_area(min(corners) // STRIP) if corners else 0) / 10**25"),
    ('watersheds', 'the area is taken with kx and ky', GROUND, "    c = centre_of(outlines[0])\n    kx, ky = scales_at(c[1]) if c and abs(c[1]) <= 60 * 10**9 else (0, 0)\n    return measure(outlines) * kx * ky / (100 * DEGREE**2)"),
    *of(('watersheds', 'rivers'), 'the strip below the equator is cut towards 0', "weight(floor(middle / STRIP))", "weight(int(middle / STRIP))"),
    *of(('watersheds', 'rivers'), 'K is rounded down', "def cell_area(j):", "def cell_area(j, whole=int):"),
    *of(('watersheds', 'rivers'), 'K is that of a ball', "    return whole(10_000 * PI / 180_000 * METRES * METRES * (1 - E2) * (z_of(j + 1) - z_of(j)))", "    return whole(10_000 * PI / 180_000 * METRES * METRES * (sine(PI * (j + 1) / 18_000) - sine(PI * j / 18_000)))"),
    *of(('watersheds', 'body', 'rivers'), 'the holes are filled', "for j, part in enumerate(outline) for ring in part for (ax", "for j, part in enumerate(outline) for ring in part[:1] for (ax"),
    *of(('watersheds', 'body', 'rivers'), 'parts that overlap take away from each other', "holds[i] += 1 if odd[part] else -1", "holds[i] = 1 - holds[i]"),
    *of(('watersheds', 'rivers'), 'parts that overlap count twice', "                width += x - last", "                width += (x - last) * max(holds)"),
    ('watersheds', 'the area is that of A', "[None if outline is None else ground_area(outline) for", "[None if outline is None else ground_area(outline) * (Fraction(moments(outline)[0], 2) / measure([outline]) if measure([outline]) else 0) for"),
    *of(('watersheds', 'body'), 'crossings are not looked for', " | crossings([(line[:2], line[2:4]) for line in lines])", ""),
    ('watersheds', 'the least area remains', "4 if area <= least", "4 if area < least"),
    ('watersheds', 'an outline without a point has the reason 1', "[1 if d is None else 2, None]", "[1, None]"),
    ('watersheds', 'an outline without a point has the area 0', "[1 if d is None else 2, None]", "[1, None] if d is None else [2, 0]"),
    ('watersheds', '`column`: any stored area counts', "any(d is not None and d > 0 and s is not None", "any(s is not None"),
    ('watersheds', '`column`: a stored area of an empty outline counts', "any(d is not None and d > 0 and s is not None", "any(d is not None and s is not None"),
    ('watersheds', '`column` is taken as `each`', "area = s if any_stored else d", "area = d if s is None else s"),
    ('watersheds', '`each` is taken as `column`', "area = d if s is None else s", "area = s if any_stored else d"),
    ('watersheds', '`drawn` is taken as `each`', "        if source == 'drawn':\n            area = d", "        if source == 'drawn':\n            area = d if s is None else s"),
    ('watersheds', 'a watershed with a stored area and no outline remains', "        if not d:\n", "        if d is None and s is not None and source != 'drawn' and s > least:\n            lines.append([0, s])\n            remain.append(number)\n            continue\n        if not d:\n"),
    # centres
    *of(('settlements', 'body', 'rivers'), 'the holes are added to the centre', SIGN, SIGN.replace(' * (1 if n == 0 else -1)', '')),
    *of(('settlements', 'body', 'rivers'), 'the holes have no part in the centre', SIGN, SIGN + "\n            sign = sign if n == 0 else 0"),
    *of(('settlements', 'body', 'rivers'), 'the direction of a ring matters', SIGN, SIGN.replace('(-1 if a < 0 else 1) * ', '')),
    *of(('settlements', 'body', 'rivers'), 'a figure of eight with even halves moves the centre', "            if a == 0:\n                continue\n", ""),
    *of(('settlements', 'body', 'rivers'), 'the centre is the mean of the corners', CENTRE, "    its = [c for part in outline for ring in part for c in ring]\n    return [nearest(Fraction(sum(c[i] for c in its), len(its) * NANO)) for i in (0, 1)] if a > 0 else None"),
    *of(('settlements', 'body', 'rivers'), 'the centre is that of the largest part', "    a, x, y = moments(outline)\n    return [near", "    a, x, y = max((moments([part]) for part in outline), default=(0, 0, 0))\n    return [near"),
    *of(('settlements',), 'an outline that takes away as much as it has gives its first corner', CENTRE, CENTRE.replace('else None', 'else next(([v // NANO for v in c] for part in outline for ring in part for c in ring), None)')),
    ('settlements', 'a centre that is no position is not given', CENTRE, CENTRE.replace('if a > 0', 'if a > 0 and abs(x) <= 540 * DEGREE * a and abs(y) <= 180 * DEGREE * a')),
    # what is in
    *of(EVERY[1:3], 'the holes are looked at as parts', INSIDE, "any(in_ring(x, y, ring) for part in outline for ring in part)"),
    *of(('body', 'rivers'), 'the holes are filled for the places', INSIDE, "any(in_ring(x, y, ring) for part in outline for ring in part[:1])"),
    *of(EVERY[1:], 'parts that overlap take away', INSIDE, "sum(in_ring(x, y, ring) for part in outline for ring in part) % 2 == 1"),
    *of(EVERY[1:], 'the east side is in and the west side out', PLACE, PLACE.replace('> 0', '>= 0').replace('< 0', '<= 0')),
    *of(EVERY[1:], 'the north side is in and the south side out', "if (ay > y) != (by > y):", "if (ay >= y) != (by >= y):"),
    *of(('settlements', 'works', 'body'), 'the number of turns counts, not whether it is odd', "    count = 0\n    for (ax, ay), (bx, by) in edges_of(ring):", "    count = 0\n    if sum((passes := (bx - ax) * (y - ay) - (x - ax) * (by - ay)) and ((ay <= y < by and passes > 0) - (by <= y < ay and passes < 0)) for (ax, ay), (bx, by) in edges_of(ring)):\n        return True\n    for (ax, ay), (bx, by) in edges_of(ring):"),
    ('settlements', '`first` does not look at the sides', "if inside(x, y, outline) or on_edge(x, y, outline):", "if inside(x, y, outline):"),
    ('settlements', '`first` looks at the sides before all', "        if inside(x, y, outline) or on_edge(x, y, outline):\n            return [1, number]", "        if on_edge(x, y, outline):\n            return [1, number]\n    for number, outline in regions.items():\n        if inside(x, y, outline):\n            return [1, number]"),
    ('settlements', '`largest` looks at the sides', "for number, outline in regions.items() if inside(x, y, outline)]\n", "for number, outline in regions.items() if inside(x, y, outline) or on_edge(x, y, outline)]\n"),
    ('settlements', '`largest` gives the largest number', "[1, min(found)]", "[1, max(found)]"),
    ('settlements', '`largest` gives the first in the list', "[1, min(found)]", "[1, found[0]]"),
    ('settlements', '`first` gives the lowest number', "    for number, outline in regions.items():\n        if inside(x, y, outline) or", "    for number, outline in sorted(regions.items()):\n        if inside(x, y, outline) or"),
    *of(('settlements', 'works'), 'the last line of a number counts alone', "regions.setdefault(number, []).extend(outline)", "regions[number] = list(outline)"),
    *of(('settlements', 'works'), 'the first line of a number counts alone', "regions.setdefault(number, []).extend(outline)", "regions.setdefault(number, list(outline))"),
    ('settlements', 'a number has the place of its last line', "regions.setdefault(number, []).extend(outline)", "regions[number] = regions.pop(number, []) + outline"),
    ('works', 'a work on a side is in', ITS, ITS.replace('inside(*position, outline)', '(inside(*position, outline) or on_edge(*position, outline))')),
    ('works', 'a work on a side is in no region', ITS, ITS.replace('inside(*position, outline)', '(inside(*position, outline) and not on_edge(*position, outline))')),
    # stamps and texts
    ('works', 'a stamp behind a T has no date', "pieces = head.split('T')[0].split(sign)", "pieces = head.split(sign)"),
    ('works', 'a T ends every form', "    pieces = head.split('-')\n", "    pieces = head.split('T')[0].split('-')\n"),
    ('works', 'a slash is no sign of a date', "for sign in '-/':", "for sign in '-':"),
    ('works', 'two digits of a year are from 1900', "(2_000 if len(year) == 2", "(1_900 if len(year) == 2"),
    ('works', 'the day and the month are exchanged', "    day, month, year = pieces", "    month, day, year = pieces"),
    ('works', 'the names of the months must be small', "name = ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in month)", "name = month"),
    ('works', 'every fourth year is a leap year', "leap = year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)", "leap = year % 4 == 0"),
    ('works', 'there is no 29 February', "29 if leap else 28", "28"),
    ('works', 'the days of a month are not looked at', "return year if 1 <= day <= (31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)[month - 1] else None", "return year if 1 <= day <= 31 else None"),
    ('works', 'spaces before a stamp are not taken away', "stamp.strip(' ')", "stamp"),
    ('works', 'all white space is taken from a stamp', "stamp.strip(' ')", "stamp.strip()"),
    ('works', 'digits of other scripts count', "all('0' <= c <= '9' for c in text)", "text.isdigit()"),
    *of(('works', 'rivers'), 'a text is not made small', "chr(ord(c) + 32) if 'A' <= c <= 'Z' else ' ' if", "' ' if"),
    *of(('works', 'rivers'), 'signs between words stay', "' ' if c in '-_\\t\\n\\r' else c for c in text)", "c for c in text)"),
    ('works', 'spaces that follow each other stay', "' '.join(piece for piece in small.split(' ') if piece)", "small.strip(' ')"),
    ('rivers', 'letters with an accent are made small', "    small = ''.join(", "    text = text.lower()\n    small = ''.join("),
    ('rivers', '`NA` is a name', "('', 'na', 'n/a', 'no data')", "('', 'n/a', 'no data')"),
    ('rivers', '`n/a` is a name', "('', 'na', 'n/a', 'no data')", "('', 'na', 'no data')"),
    ('rivers', '`no data` is a name', "('', 'na', 'n/a', 'no data')", "('', 'na', 'n/a')"),
    ('works', 'an empty kind is 7', "KINDS.index(kind) + 1 if kind in KINDS else 0", "KINDS.index(kind) + 1 if kind in KINDS else 0 if kind else 7"),
    ('works', 'kinds 1 and 2 are exchanged', "KINDS = ('swc landscape level impact', 'agri impact hh, community'", "KINDS = ('agri impact hh, community', 'swc landscape level impact'"),
    # pixels
    ('body', 'the largest is the last', "[max(values) if values", "[values[-1] if values"),
    ('body', 'the smallest is taken', "[max(values) if values", "[min(values) if values"),
    ('body', 'the largest of nothing is 0', "[max(values) if values else None", "[max(values) if values else 0"),
    ('body', 'a missing value counts as 0', "values = [value for value in taken if value is not None]", "values = [value or 0 for value in taken]"),
    ('body', 'only pixels with a value count as taken', "len(taken), len(values)", "len(values), len(values)"),
    ('body', 'x0 and y0 are the centre of the first pixel', "west, north = x0 + c * dx, y0 - r * dy", "west, north = x0 + c * dx - Fraction(dx, 2), y0 - r * dy + Fraction(dy, 2)"),
    ('body', 'the rows go to the north', "west, north = x0 + c * dx, y0 - r * dy", "west, north = x0 + c * dx, y0 + r * dy"),
    ('body', 'dx is taken for dy', "('x0', 'y0', 'dx', 'dy'))\n    for", "('x0', 'y0', 'dx', 'dx'))\n    for"),
    ('body', '`touched` is taken as `centre`', "elif take == 'centre':", "elif True:"),
    ('body', '`centre` is taken as `touched`', "elif take == 'centre':", "elif False:"),
    ('body', '`touched` has the margin too', "            elif any(strictly_within", "            elif margin > 0 and near_edge(x, y, edges, kx, ky, margin):\n                taken.append(value)\n            elif any(strictly_within"),
    ('body', 'a side of a pixel is touched too', "            if not least < a < most:", "            if not least <= a <= most:", "low < high and low < 1 and high > 0", "low <= high and low <= 1 and high >= 0"),
    ('body', 'a pixel is touched only by a corner of the body', "return low < high and low < 1 and high > 0", "return west < ax < east and south < ay < north"),
    ('body', 'a margin of exactly the way is not enough, nor less than 1 mm more', "    limit = (margin * DEGREE)**2", "    limit = ((margin - 1) * DEGREE)**2"),
    ('body', 'the margin is 1 mm more', "    limit = (margin * DEGREE)**2", "    limit = ((margin + 1) * DEGREE)**2"),
    ('body', 'the margin is taken from the corners alone', "s = min(Fraction(1), max(Fraction(0), Fraction(ux * px + uy * py) / size)) if size else 0", "s = 0"),
    ('body', 'the margin is taken from the lines through the sides', "min(Fraction(1), max(Fraction(0), Fraction(ux * px + uy * py) / size))", "Fraction(ux * px + uy * py) / size"),
    ('body', 'without a margin a centre on a side is taken', "if margin > 0 and near_edge", "if near_edge"),
    # shares
    ('rivers', 'a line along any side is in', "if inside(ax + middle * ux, ay + middle * uy, outline):", "if inside(ax + middle * ux, ay + middle * uy, outline) or on_edge(ax + middle * ux, ay + middle * uy, outline):"),
    ('rivers', 'a line along any side is out', "if inside(ax + middle * ux, ay + middle * uy, outline):", "if inside(ax + middle * ux, ay + middle * uy, outline) and not on_edge(ax + middle * ux, ay + middle * uy, outline):"),
    ('rivers', 'the length is taken with kx alone', "((q[1] - p[1]) * ky)**2) * 4", "((q[1] - p[1]) * kx)**2) * 4"),
    ('rivers', 'the length is that of the two ways along the axes', "    square = (((q[0] - p[0]) * kx)**2 + ((q[1] - p[1]) * ky)**2) * 4 * 10**6 // DEGREE**2", "    square = (abs(q[0] - p[0]) * kx + abs(q[1] - p[1]) * ky)**2 * 4 * 10**6 // DEGREE**2"),
    # what is refused
    *of(EVERY, 'the refusals of the east and west are not made', "-180 * DEGREE <= x <= 180 * DEGREE and ", ""),
    *of(EVERY, 'the refusals of the north and south are not made', " and -60 * DEGREE <= y <= 60 * DEGREE", ""),
    *of(EVERY, 'a corner 1 unit out of range is taken', "-180 * DEGREE <= x <= 180 * DEGREE and -60 * DEGREE <= y <= 60 * DEGREE", "-180 * DEGREE - 1 <= x <= 180 * DEGREE + 1 and -60 * DEGREE - 1 <= y <= 60 * DEGREE + 1"),
    ('watersheds', 'a stored area is not looked at', "    need('Range', all(v is None or 0 <= v <= AREA for v in stored))\n", ""),
    ('watersheds', 'a list of stored areas of another length is taken', "    need('Size', len(stored) == len(outlines))\n", "    stored = (stored + [None] * len(outlines))[:len(outlines)]\n"),
    ('watersheds', 'a drawn area above 10^17 is refused', "    any_stored = ", "    need('Range', all(d is None or d <= AREA for d in drawn))\n    any_stored = "),
    ('watersheds', '`least` is not looked at', "    need_number(least, 0, AREA)\n", ""),
    ('settlements', '`among` is not looked at', "    need('Argument', among in ('chosen', 'all'))\n", ""),
    ('settlements', '`pick` is not looked at', "    need('Argument', pick in ('largest', 'first'))\n", ""),
    *of(('settlements', 'works'), 'the numbers of regions are not looked at', "    need('Range', all(1 <= number <= 10**9 for number, _ in lines))\n", ""),
    ('settlements', 'the wells are not looked at', "q['settlements'] + q['wells']:", "q['settlements']:"),
    ('settlements', 'the settlements are not looked at', "q['settlements'] + q['wells']:", "q['wells']:"),
    ('settlements', 'a chosen watershed without a centre is refused', TOGETHER, TOGETHER + "\n    need('Centre', all(centre_of(regions[number]) for number in chosen))"),
    ('works', '101 years are taken', "last < first + 100", "last <= first + 100"),
    ('works', '100 years are refused', "last < first + 100", "last < first + 99"),
    ('works', '`first` above `last` is taken', "    need('Argument', first <= last)\n", ""),
    ('works', '`first` is not looked at', "    need_number(first, 1_900, 2_200)\n", ""),
    ('works', '`last` is not looked at', "    need_number(last, 1_900, 2_200)\n", ""),
    ('works', '`unknown` is not looked at', "    need('Argument', unknown in (0, 1, 2))\n", ""),
    ('works', '`shared` is not looked at', "    need('Argument', q['shared'] in (0, 1))\n", ""),
    ('works', '`least` is not looked at', "    need_number(q['least'], 0, 1_000_000)\n", ""),
    ('works', 'a long stamp is taken', "        need_text(stamp)\n", ""),
    ('works', 'a long kind is taken', "        need_text(kind)\n", ""),
    *of(('works', 'rivers'), 'a text is counted after cleaning', "text is None or len(text) <= 1_000)", "text is None or len(cleaned(text)) <= 1_000)"),
    *of(('works', 'rivers'), 'a text of 1,001 characters is taken', "len(text) <= 1_000", "len(text) <= 1_001"),
    ('works', 'the positions of undated works are not looked at', "    for position, _, _ in q['works']:\n        if position is not None:", "    for position, stamp, _ in q['works']:\n        if position is not None and year_of(stamp) is not None:"),
    ('body', '`grow` is not looked at', "    need_number(q['grow'], 0, 1_000_000)\n", ""),
    ('body', '`small` is not looked at', "    need_number(q['small'], 0, AREA)\n", ""),
    ('body', '`take` is not looked at', "    need('Argument', q['take'] in ('centre', 'touched'))\n", ""),
    ('body', 'rows of different lengths are taken', "    need('Size', all(len(row) == len(grid['rows'][0]) for grid in maps for row in grid['rows']))\n", ""),
    ('body', 'the corner of a grid is not looked at', "        need_position((grid['x0'], grid['y0']))\n", ""),
    ('body', 'the sizes of a pixel are not looked at', "        need('Range', 1 <= grid['dx'] <= DEGREE and 1 <= grid['dy'] <= DEGREE)\n", ""),
    ('body', 'the values are not looked at', "        need('Range', all(value is None or -DEGREE <= value <= DEGREE for row in grid['rows'] for value in row))\n", ""),
    ('rivers', 'the names of polygons are not looked at', "in lines + polygons:", "in lines:"),
    ('rivers', 'the corners of the lines are not looked at', " + [[parts] for _, parts in lines])\n", ")\n"),
    ('rivers', 'the corners of the polygons are not looked at', "need_corners([outline] + [shape for _, shape in polygons] + ", "need_corners([outline] + "),
    *of(('body', 'rivers'), 'an outline of any size has scales', WIDTH, "        pass"),
    *of(('body', 'rivers'), 'an outline of exactly 2 degrees has none', WIDTH, WIDTH.replace('<=', '<')),
    *of(('body', 'rivers'), 'only the width is looked at', "    for i in (0, 1):\n        its", "    for i in (0,):\n        its"),
    *of(('body', 'rivers'), 'only the height is looked at', "    for i in (0, 1):\n        its", "    for i in (1,):\n        its"),
    *of(('body', 'rivers'), 'the corners of holes and short rings do not count for the width', "for part in outline for ring in part for corner in ring]\n        need", "for part in outline for ring in part[:1] if len(ring) > 2 for corner in ring]\n        need"),
    *of(('body', 'rivers'), 'a centre that is no position has scales', POSITION, ""),
    # what comes only in large outlines, maps and lists
    *cut('only the first two parts of an outline count', '{}[:2]'),
    *cut('only the first four parts of an outline count', '{}[:4]'),
    *cut('only the first part has holes', '[part[:len(part) if i == 0 else 1] for i, part in enumerate({})]'),
    *cut('a ring ends after 12 corners', '[[ring[:12] for ring in part] for part in {}]'),
    *cut('a ring ends after 100 corners', '[[ring[:100] for ring in part] for part in {}]'),
    ('body', 'a margin above 600 m is used as 600 m', MAPS, MAPS.replace('margin', 'min(margin, 600_000)')),
    ('body', 'a pixel is at most 0.1 degree wide', SIZES, SIZES + "\n    dx = min(dx, DEGREE // 10)"),
    ('body', 'a pixel is at most 0.1 degree high', SIZES, SIZES + "\n    dy = min(dy, DEGREE // 10)"),
    ('body', '-999 is no value', VALUES, VALUES + " and value != -999"),
    ('body', 'a value above 10^12 is 10^12', VALUES, VALUES.replace('[value for', '[min(value, 10**12) for')),
    ('body', 'the lowest tenth of a pixel is not touched', "west, north - dy, west + dx", "west, north - Fraction(9 * dy, 10), west + dx"),
    ('rivers', 'only the first eleven lines count', "for number, (name, parts) in enumerate(lines, 1)", "for number, (name, parts) in enumerate(lines[:11], 1)"),
    ('rivers', 'only the first eleven lines of a river count', "for _, length in groups[key])", "for _, length in groups[key][:11])"),
    ('rivers', 'only the first ten rivers are given', "for key in sorted(groups)]", "for key in sorted(groups)[:10]]"),
    ('rivers', 'only the first eleven polygons are given', "for _, shape in polygons], 'centre'", "for _, shape in polygons[:11]], 'centre'"),
    ('rivers', 'the names are left out when fewer than a tenth of the lines have one', "    found = [[groups", "    if (1, '') in groups and 10 * (len(lines) - len(groups[1, ''])) < len(lines):\n        groups = {(1, ''): groups[1, '']}\n    found = [[groups"),
]
ORDER = [(kind, f'{second} is asked before {first}', first, second) for kind, names in made_up.FAULTS.items() for there in [[name for name, its in zip(made_up.REFUSALS, names) if its]] for first, second in zip(there, there[1:])]


def program(changes):
    text = SOURCE
    for old, new in zip(changes[::2], changes[1::2]):
        if text.count(old) != 1:
            sys.exit(f'{text.count(old)} places for {old!r}')
        text = text.replace(old, new)
    space = {'__name__': 'planted'}
    exec(compile(text, 'planted', 'exec'), space)
    return space['answer']


def in_other_order(first, second):
    """A copy in which a question with a fault of each of the two names is refused with the second."""
    return program(["class Refused(Exception):\n    pass", "class Refused(Exception):\n    pass\n\n\nwaiting = []",
                    "    if not holds:\n        raise Refused(name)", f"    if not holds and name == {first!r}:\n        waiting.append(name)\n    elif not holds:\n        raise Refused({first!r} if waiting and name != {second!r} else name)",
                    "    try:\n        return {'answer': SECTIONS[q['question']](q)}\n", "    waiting.clear()\n    try:\n        found = {'answer': SECTIONS[q['question']](q)}\n        return {'refused': waiting[0]} if waiting else found\n"])


def long_rings(q):
    outlines = q.get('outlines', []) + [outline for name in ('watersheds', 'regions') for _, outline in q.get(name, [])] + [q.get('outline')]
    return any(len(ring) > 24 for outline in outlines for part in outline or [] for ring in part)


def main():
    seed, count = (sys.argv[1:] + ['1', '2000'][len(sys.argv) - 1:])[:2]
    kinds = sys.argv[3:] or [*made_up.MAKE]
    questions = {kind: [(q, wanted, long_rings(q)) for q, _, wanted in made_up.made(seed, int(count), kind)] for kind in kinds}
    few = 0
    faults = [fault for fault in FAULTS + ORDER if fault[0] in kinds]
    for fault in faults:
        kind, name, *changes = fault
        answer = in_other_order(*changes) if fault in ORDER else program(changes)
        found = 0
        for q, wanted, long in questions[kind]:
            if long and kind in ('watersheds', 'body', 'rivers') and not name.startswith('a ring ends'):
                continue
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
