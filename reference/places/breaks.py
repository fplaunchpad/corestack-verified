"""Mistakes planted in copies of rule_1.py and rule_2.py, one at a time, and which test sees each.

    breaks.py [COUNT]

The copies are only in memory. `examples`: how many checks of examples.py differ, or "stops".
`made up`: how many of the made-up inputs (COUNT of each kind, seed 1, usually 200) get another
answer than from the program without the mistake.
"""
import contextlib
import io
import re
import sys
import types
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEXT = {name: (HERE / f'{name}.py').read_text() for name in ('rule_1', 'rule_2', 'examples', 'made_up')}

BREAKS = [
    ('1.1 a half goes to the even number', 'rule_1', 'return floor(v + Fraction(1, 2))', 'return round(v)'),
    ('1.1 every blank of Unicode is a space', 'rule_1', "small.split(' ')", 'small.split()'),
    ('1.1 letters of other scripts get small', 'rule_1', "small = ''.join(", "text = text.lower()\n    small = ''.join("),
    ('1.1 the carriage return stays', 'rule_1', r"c in '-_\t\n\r'", r"c in '-_\t\n'"),
    ('1.2 the point itself is east of the point', 'rule_1', 'longitude_at(e, y) > x for', 'longitude_at(e, y) >= x for'),
    ('1.2 an edge counts by its end at the point', 'rule_1', '(edge[0][1] > y) != (edge[1][1] > y)', '(edge[0][1] >= y) != (edge[1][1] >= y)'),
    ('1.2 only the outer ring', 'rule_1', 'is_in_ring(point, ring) for ring in part)', 'is_in_ring(point, ring) for ring in part[:1])'),
    ('1.2 in the outline when in an odd number of parts', 'rule_1', 'return any(is_in_part(point, part) for part in outline)', 'return sum(is_in_part(point, part) for part in outline) % 2 == 1'),
    ('1.2 the last corner is not joined to the first', 'rule_1', 'for i in range(len(ring))]', 'for i in range(len(ring) - 1)]'),
    ('1.2 parts that overlap are added up', 'rule_1', 'width += x_next - x', 'width += (x_next - x) * max(map(len, inside))'),
    ('1.2 crossings of edges are forgotten', 'rule_1', 'if gap_low * gap_high < 0:', 'if False:'),
    ('1.2 touch without a corner of the first in the second', 'rule_1', 'any(is_in(p, b) for p in corners_of(a)) or ', ''),
    ('1.2 touch by corners on edges only', 'rule_1', 'return side(*e, f[0]) * side(*e, f[1]) < 0 and side(*f, e[0]) * side(*f, e[1]) < 0', 'return False'),
    ('1.2 each line for itself, the last one stays', 'rule_1', 'regions.get(number, []) + list(outline)', 'list(outline)'),
    ('1.3 more than the least', 'rule_1', 'MILLION * s >= least * a\n', 'MILLION * s > least * a\n'),
    ('1.3 the least is compared with the rounded share', 'rule_1', 'MILLION * s >= least * a\n', 'nearest(MILLION * s / a) >= least\n'),
    ('1.3 a share of 0 is enough', 'rule_1', 'is_chosen = s > 0 and MILLION', 'is_chosen = a > 0 and MILLION'),
    ('1.3 the first line found only', 'rule_1', 'for line in found for part', 'for line in found[:1] for part'),
    ('1.3 the blank texts are counted, not the lines', 'rule_1', 'sum(any(is_blank(t) for t in line[:3]) for line in tehsils)', 'sum(is_blank(t) for line in tehsils for t in line[:3])'),
    ('1.4 the higher number of equal ones', 'rule_1', '(-shared[number], number)', '(-shared[number], -number)'),
    ('1.4 others are those that are touched', 'rule_1', 'sum(other != number for other in holders)', 'sum(other != number for other in touched)'),
    ('1.4 the share of the watershed', 'rule_1', 'nearest(Fraction(MILLION * shared[number]) / whole)', 'nearest(Fraction(MILLION * shared[number]) / (1 if is_position(feature) else shared_area(regions[number]) or 1))'),
    ('1.4 the first by its number', 'rule_1', 'order = touched', 'order = sorted(touched)'),
    ('1.4 first only when it is in', 'rule_1', 'order = touched', 'order = holders'),
    ('1.5 a side counts as in', 'rule_1', 'int(any(is_in(work, outline)', 'int(any(point_touches(work, outline)'),
    ('1.6 the last of several lines', 'rule_1', 'for number, position, name in facilities:', 'for number, position, name in reversed(facilities):'),
    ('1.6 repeats without a place count as without place', 'rule_1', '        if number in met:', '        if number in met and position is not M:'),
    ('1.6 land without a number is a village like others', 'rule_1', 'if not holders and is_in(position, unnumbered):', 'if is_in(position, unnumbered):'),
    ('1.6 a name of spaces is a name', 'rule_1', 'pairs += [(number, village, int(not is_blank(name)))', 'pairs += [(number, village, int(bool(name)))'),
    ('1.7 the last of equal pieces', 'rule_1', 'if east - west > widest:', 'if east - west >= widest > 0 or east - west > widest:'),
    ('1.7 the level is the middle latitude', 'rule_1', 'level = Fraction(max(y for y in latitudes if y <= middle) + min(north), 2)', 'level = middle'),
    ('1.7 the corners of the outer ring only', 'rule_1', 'latitudes = [y for ring in part for', 'latitudes = [y for ring in part[:1] for'),
    ('1.7 pieces that meet are one', 'rule_1', 'return [(west, east, level) for west, east in zip(places[::2], places[1::2])]',
     'places = [p for p in places if places.count(p) % 2]\n    return [(west, east, level) for west, east in zip(places[::2], places[1::2])]'),
    ('1.8 the last of equal facilities', 'rule_1', 'smallest, line = min(distances)', 'smallest, line = min(distances, key=lambda d: (d[0], -d[1]))'),
    ('1.8 the nearest before rounding', 'rule_1', 'smallest, line = min(distances)', 'smallest, line = min(distances, key=lambda d: (d[0], twice_h(place, dict(candidates)[d[1]], 40)[0], d[1]))'),
    ('1.8 the difference in degrees', 'rule_1', 'smallest, line = min(distances)', 'smallest, line = min(distances, key=lambda d: (sum((a - b)**2 for a, b in zip(place, dict(candidates)[d[1]])), d[1]))'),
    ('1.8 a radius of 6,371,000 m', 'rule_1', 'Q = Fraction(63_710_088, 10)', 'Q = Fraction(63_710_000, 10)'),
    ('1.8 rounded down', 'rule_1', 'Fraction(2 * d + 1) / (2 * Q)', 'Fraction(2 * d + 2) / (2 * Q)'),
    ('1.8 no place matters less than no facility', 'rule_1', '    if place is M:\n', '    if place is M and candidates:\n'),
    ('1.8 a tie only at another place', 'rule_1', 'int(len(same) > 1)', 'int(len(set(same)) > 1)'),
    ('1.8 the line is counted in the class', 'rule_1', 'of_class[c].append((line, position))', 'of_class[c].append((len(of_class[c]) + 1, position))'),
    ('1.9 the class with the lowest number', 'rule_1', 'next(c for c in group if', 'next(c for c in sorted(group) if'),
    ('1.9 skip with near and strict', 'rule_1', "gaps == 'strict' and k < n", "gaps == 'strict' and take == 'far' and k < n"),
    ('1.10 range before size', 'rule_1', '    check_lines(limits, watersheds, features)\n', '    check_range((number for number, _ in watersheds), 1, 10**9)\n    check_lines(limits, watersheds, features)\n'),
    ('1.10 the argument is looked at last', 'rule_1', "    refuse_unless(1 <= K <= 1_000, 'Argument')\n    check_lines(limits, places, facilities)\n", "    check_lines(limits, places, facilities)\n    refuse_unless(1 <= K <= 1_000, 'Argument')\n"),
    ('1.10 corners alone are counted', 'rule_1', 'sum(len(outline) + sum(len(part) + sum(map(len, part))', 'sum(sum(sum(map(len, part))'),
    ('1.10 repeated facilities are not looked at', 'rule_1', 'check_positions(position for _, position, _ in facilities)', 'check_positions({n: p for n, p, _ in reversed(facilities)}.values())'),
    ('1.10 texts are measured in bytes', 'rule_1', 'len(t) <= MOST_CHARACTERS for t in texts', "len(t.encode('utf-8', 'surrogatepass')) <= MOST_CHARACTERS for t in texts"),
    ('2.1 a half goes to the even number', 'rule_2', 'return floor(Fraction(a, b) + Fraction(1, 2))', 'return round(Fraction(a, b))'),
    ('2.1 a half goes away from 0', 'rule_2', 'return floor(Fraction(a, b) + Fraction(1, 2))', 'return (1 if a >= 0 else -1) * floor(Fraction(abs(a), b) + Fraction(1, 2))'),
    ('2.2 a missing value does not differ', 'rule_2', '    values = {line[field] for line in lines[key]}\n', '    values = {line[field] for line in lines[key]}\n    values = values - {M} or values\n'),
    ('2.2 the first line counts', 'rule_2', '    if len(values) > 1:\n', '    if False:\n'),
    ('2.2 no number before no layer', 'rule_2', '    if lines is ABSENT:\n        note(', '    if key < 1:\n        return NO_NUMBER\n    if lines is ABSENT:\n        note('),
    ('2.2 skip without a known one has no answer', 'rule_2', 'return (M, first_missing(figures)[1]), len(known)', 'return (M, first_missing(figures)[1] if known else NO_ANSWER), len(known)'),
    ('2.3 the coverage counts villages in both', 'rule_2', 'coverage(matched_rows, len(rows))', 'coverage(matched_villages, len(numbers))'),
    ('2.3 lines that are not used, not keys', 'rule_2', 'len(set(lines) - numbers)', 'sum(len(v) for k, v in lines.items() if k not in numbers)'),
    ('2.3 no rows has no answer, also without a layer', 'rule_2', '        if lines is ABSENT:\n            return M, NO_LAYER\n', '        if lines is ABSENT and of:\n            return M, NO_LAYER\n'),
    ('2.4 quiet takes 0 for every missing count', 'rule_2', '(0, KNOWN) if reason == BLANK else (value', '(0, KNOWN) if reason != KNOWN else (value'),
    ('2.4 known is counted after quiet', 'rule_2', "'known': known}", "'known': sum(reason == KNOWN for _, reason in counts)}"),
    ('2.4 the lowest reason and not the first', 'rule_2', 'missing = first_missing(named)', 'missing = min((f for f in named if f[1]), default=None)'),
    ('2.5 an entry at the upper limit is above', 'rule_2', "v > hi:", "v >= hi:"),
    ('2.5 -10^12 is missing', 'rule_2', '        if v is MARK_M:\n', '        if v in (MARK_M, M):\n'),
    ('2.5 no data is a name', 'rule_2', "clean(text) in ('', 'no data')", "clean(text) in ('',)"),
    ('2.5 the last of the others', 'rule_2', '            other += 1\n            first = first or place', '            other += 1\n            first = place'),
    ('2.5 no lo above hi without a column', 'rule_2', 'NO_LIMIT in (lo, hi) or lo <= hi', 'column is ABSENT or NO_LIMIT in (lo, hi) or lo <= hi'),
    ('2.6 rows without a number are one place', 'rule_2', "repeat == 'each' or village < 1 or", "repeat == 'each' or"),
    ('2.6 once over all groups', 'rule_2', "        of_group.setdefault(group, []).append(village)", "        of_group.setdefault(group, [])\n        if repeat == 'each' or village < 1 or all(village not in v for g, v in of_group.items() if g != group):\n            of_group[group].append(village)"),
    ('2.6 the group M comes first', 'rule_2', 'key=lambda group: (group == M, group)', 'key=lambda group: group'),
    ('2.6 people before the index', 'rule_2', 'first_missing((x, p))', 'first_missing((p, x))'),
    ('2.6 the divisor has all places', 'rule_2', 'return R(sum(known), len(known))\n    else', 'return R(sum(known), len(index))\n    else'),
    ('2.6 k of the index and not of both', 'rule_2', "'mean_k': known_index", "'mean_k': sum(cell(lines, v, INDEX)[1] == KNOWN for v in places)"),
    ('2.7 the limit is enough', 'rule_2', 'elif area[0] <= least:', 'elif area[0] < least:'),
    ('2.7 a missing label before a small area', 'rule_2', 'elif area[0] <= least:', 'elif area[0] <= least and cell(terrain_lines, w, 0)[1] == KNOWN:'),
    ('2.7 column looks at the whole layer', 'rule_2', 'some = any(reason == KNOWN for _, reason in own)', 'some = any(v[OWN] != M for _, v in areas or [])'),
    ('2.7 each with the reason of own', 'rule_2', 'o if o[1] == KNOWN else s for', 'o if o[1] == KNOWN or s[1] != KNOWN else s for'),
    ('2.7 slopes for hills and valleys', 'rule_2', '(0, 3)))\n', '(0, 2, 3)))\n'),
    ('2.8 the mean is rounded in cm', 'rule_2', 'R(10 * sum(known), len(known))', '10 * R(sum(known), len(known))'),
    ('2.9 a key of the layer is not looked at', 'rule_2', "        refuse_unless(is_whole(key, 1, 10**9), 'Range')\n", ''),
    ('2.9 size before argument', 'rule_2', "    refuse_unless(gaps in ('skip', 'strict'), 'Argument')\n    refuse_unless(len(pixels or []) <= limit(limits, 'heights'), 'Size')\n", "    refuse_unless(len(pixels or []) <= limit(limits, 'heights'), 'Size')\n    refuse_unless(gaps in ('skip', 'strict'), 'Argument')\n"),
    ('2.9 range before size', 'rule_2', "    check_lines(limits, rows, records)\n    refuse_unless(all(is_whole_or_missing(v,", "    check_layer(records, (0, 10**8), (0, MILLION), (0, 10**8), (1, 3))\n    check_lines(limits, rows, records)\n    refuse_unless(all(is_whole_or_missing(v,"),
]


def load(changes):
    """The programs as modules, with changes of their text, and fresh copies of the tests."""
    for name in ('rule_1', 'rule_2', 'made_up'):
        module = sys.modules[name] = types.ModuleType(name)
        module.__file__ = str(HERE / f'{name}.py')
        text = TEXT[name]
        for where, old, new in changes:
            if where == name:
                assert text.count(old) == 1, f'{text.count(old)} times: {old}'
                text = text.replace(old, new)
        exec(compile(text, name, 'exec'), module.__dict__)
    return sys.modules['made_up']


def differing_examples():
    """How many checks differ, or None when the mistake stops the checks."""
    said = io.StringIO()
    with contextlib.redirect_stdout(said):
        try:
            exec(compile(TEXT['examples'], 'examples', 'exec'), {'__name__': 'examples'})
        except SystemExit:
            pass
        except Exception:
            return None
    return len(re.findall('^DIFFERS', said.getvalue(), re.M))


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    good = [(kind, case, repr(got)) for kind, case, got in load([]).cases(1, count)]
    assert differing_examples() == 0
    print(' examples  made up  mistake')
    seen_by = [0, 0]
    for name, where, old, new in BREAKS:
        made_up = load([(where, old, new)])
        others = 0
        for kind, case, expected in good:
            try:
                got = made_up.answer_of(kind, case)
            except Exception as e:
                got = type(e).__name__
            others += repr(got) != expected
        examples = differing_examples()
        seen_by[0] += examples != 0
        seen_by[1] += others != 0
        print(f"{'stops' if examples is None else examples:>9}{others:9}  {name}" + '   NOT SEEN BY BOTH' * (examples == 0 or others == 0))
    print(f'{len(BREAKS)} mistakes. examples.py sees {seen_by[0]}, made_up.py {seen_by[1]}')


if __name__ == '__main__':
    main()
