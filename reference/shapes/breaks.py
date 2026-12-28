"""Mistakes planted in copies of rule_1.py and rule_2.py, one at a time, and which test sees each.

    breaks.py [COUNT]

The copies are only in memory. `examples`: how many checks of examples.py differ. `worked`: how
many of these are worked examples of the words. `made up`: how many of the made-up inputs (COUNT of
each kind, seed 1, usually 800) get another answer than from the program without
the mistake. Only the kinds of the section with the mistake are tried: all for 1.1, and for 1.5, whose
test whether two outlines meet serves 1.7 too, both.
"""
import contextlib
import io
import re
import sys
import types
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEXT = {name: (HERE / f'{name}.py').read_text() for name in ('rule_1', 'rule_2', 'examples', 'made_up')}
TEXT['examples'] = TEXT['examples'].replace('MANY = 60', 'MANY = 5')      # else it takes too long

BREAKS = [
    ('1.1 a half goes to the even number', 'rule_1', 'return floor(v + Fraction(1, 2))', 'return round(v)'),
    ('1.1 the south side is out and the north side in', 'rule_1', 'if (y1 > y) == (y2 > y):', 'if (y1 >= y) == (y2 >= y):'),
    ('1.1 the west side is out and the east side in', 'rule_1', '(x2 - x1), y2 - y1) > x', '(x2 - x1), y2 - y1) >= x'),
    ('1.1 the outline counts parts by odd and even', 'rule_1', 'return any(sum(t % 2 for t in part) % 2 == 1 for part in shape_turns)', 'return sum(t % 2 for part in shape_turns for t in part) % 2 == 1'),
    ('1.1 the last corner is not joined with the first', 'rule_1', 'for i in range(len(ring))]', 'for i in range(len(ring) - (len(ring) > 2))]'),
    ('1.1 crossings of edges are forgotten', 'rule_1', '            if y is not None:', '            if False:'),
    ('1.2 things without the outlines', 'rule_1', 'return 1 + sum(1 + sum(', 'return sum(1 + sum('),
    ('1.2 the points of the list are not counted', 'rule_1', 'things(outline) + len(points) > most_things', 'things(outline) > most_things'),
    ('1.2 a ring without an area has direction 1', 'rule_1', 'return 1 if total > 0 else -1', 'return 1 if total >= 0 else -1'),
    ('1.2 `round` asks for turns above 0', 'rule_1', 'part[0] != 0 and', 'part[0] > 0 and'),
    ('1.2 `round` looks at the first hole only', 'rule_1', 'for t in part[1:]) for', 'for t in part[1:2]) for'),
    ('1.2 `side` adds the holes', 'rule_1', 'else -d * t', 'else d * t'),
    ('1.2 `side` with S above 1', 'rule_1', "'side': total >= 1", "'side': total > 1"),
    ('1.2 `same` looks at the asked way and `odd` only', 'rule_1', 'if len(set(ways.values())) > 1:', "if ways[fill] != ways['odd']:"),
    ('1.2 `lost` and `added` exchanged', 'rule_1', "'lost': cm2(lost), 'added': cm2(added)", "'lost': cm2(added), 'added': cm2(lost)"),
    ('1.2 `Point` before `Corner`', 'rule_1', "        ('Corner', lambda: has_far_corner([outline])),\n        ('Point', lambda: any(is_far_out(p) for p in points)))", "        ('Point', lambda: any(is_far_out(p) for p in points)),\n        ('Corner', lambda: has_far_corner([outline])))"),
    ('1.3 stored areas of shapes without an outline count for the column', 'rule_1', 'any(drawn is not None and drawn != 0 and stored is not None', 'any(stored is not None'),
    ('1.3 exactly `least` remains', 'rule_1', 'elif area <= least:', 'elif area < least:'),
    ('1.3 a stored 0 is taken as missing', 'rule_1', 'area = drawn if stored is None else stored', 'area = stored or drawn'),
    ('1.3 `stored` is not checked with `drawn`', 'rule_1', 'for shape in shapes for v in shape)))\n    has', "for shape in shapes for v in shape[:1 + (source != 'drawn')])))\n    has"),
    ('1.4 the margin at exactly `small`', 'rule_1', 'margin = grow if area < small else 0', 'margin = grow if area <= small else 0'),
    ('1.4 a centre at exactly the margin is out', 'rule_1', 'return dx * dx + dy * dy <= (mm', 'return dx * dx + dy * dy < (mm'),
    ('1.4 the distance to the line and not to the edge', 'rule_1', 'along = max(0, min(1, along))', 'along = along'),
    ('1.4 `kx` for both directions', 'rule_1', '(q[1] - p[1]) * ky', '(q[1] - p[1]) * kx'),
    ('1.4 touched at a corner or a side counts', 'rule_1', 'return max(begin) < min(end) and max(begin) < 1 and min(end) > 0', 'return max(begin) <= min(end) and max(begin) <= 1 and min(end) >= 0'),
    ('1.4 one corner touches nothing', 'rule_1', '    if not begin:                         # one point, and it is within\n        return True', '    if not begin:\n        return False'),
    ('1.4 the centre alone does not touch', 'rule_1', 'return runs or inside', 'return runs'),
    ('1.4 rows from the south', 'rule_1', 'y0 - (r + 1) * dy, x0 + (c + 1) * dx, y0 - r * dy)', 'y0 - (len(rows) - r) * dy, x0 + (c + 1) * dx, y0 - (len(rows) - 1 - r) * dy)'),
    ('1.4 the figure is 0 when nothing is found', 'rule_1', 'max(known) if known else None', 'max(known) if known else 0'),
    ('1.4 the grid of the first map for both', 'rule_1', 'for x0, y0, dx, dy, rows in maps:', 'for (x0, y0, dx, dy, _), rows in [(maps[0], m[4]) for m in maps]:'),
    ('1.5 a body within a village does not touch it', 'rule_1', 'return (any(belongs(corner, other) for corner in corners_of(one))\n            or any', 'return (any'),
    ('1.5 a common side or corner is no touch', 'rule_1', '        return touch(one, other)', '        return share_area(one, other)'),
    ('1.5 the place from 1', 'rule_1', 'for i, body in enumerate(bodies):', 'for i, body in enumerate(bodies, 1):'),
    ('1.5 villages without a name are not counted', 'rule_1', "'villages': len(met)", "'villages': sum(name is not None for name in met)"),
    ('1.5 an empty name is missing', 'rule_1', 'for name in met if name is not None}', 'for name in met if name}'),
    ('1.5 names sorted without regard to large letters', 'rule_1', 'key=lambda name: [ord(c) for c in name])', 'key=lambda name: (name.lower(), name))'),
    ('1.5 large letters in base 16', 'rule_1', '{number:04x}', '{number:04X}'),
    ('1.5 the names that are written begin at 31', 'rule_1', 'if number < 32 else', 'if number < 31 else'),
    ('1.6 a point without a size has size 0 with `only` too', 'rule_1', "    if p[4] is None and noarea == 'only':\n            chosen", '    if False:\n            chosen'),
    ('1.6 the last of equal bodies', 'rule_1', '(difference(p, bodies[i - 1]), i)', '(difference(p, bodies[i - 1]), -i)'),
    ('1.6 the last of equal points', 'rule_1', 'return 0, difference(p, body), n', 'return 0, difference(p, body), -n'),
    ('1.6 points without a size compete with `only`', 'rule_1', 'return 1, 0, n', 'return 0, difference(p, body), n'),
    ('1.6 `uid` of the bodies is overwritten', 'rule_1', '        theirs.pop(LEFT_OUT, None)\n', ''),
    ('1.6 `uid` of the census is a column', 'rule_1', 'if name != LEFT_OUT and name not in', 'if name not in'),
    ('1.6 a missing value of the point is written over the body', 'rule_1', 'own.get(name) if theirs.get(name) is None else', 'own.get(name) if name not in theirs else'),
    ('1.6 `Fields` before `Area`', 'rule_1', "('Area', lambda: any(outside(size, 0, 10**13) for size in sizes)),", "('Fields', lambda: any(len(b[2]) != len(body_columns) for b in bodies)),\n        ('Area', lambda: any(outside(size, 0, 10**13) for size in sizes)),"),
    ('1.7 a group ends after the first step', 'rule_1', '                group, tied = more, more_ponds\n', '                group, tied = more, more_ponds\n                break\n'),
    ('1.7 `each` leaves single ponds out', 'rule_1', 'if p not in in_a_line]', "if p not in in_a_line and join == 'groups']"),
    ('1.7 ponds before bodies in the outline', 'rule_1', "[part for b in some for part in bodies[b - 1]]\n                       + [part for p in tied for part in ponds[p - 1]]", "[part for p in tied for part in ponds[p - 1]] + [part for b in some for part in bodies[b - 1]]"),
    ('2.2 the grid begins at 0', 'rule_2', 'return min(xs), min(ys), (max', 'return min(xs) // side * side, min(ys) // side * side, (max'),
    ('2.2 no column for a side that lies on the east end', 'rule_2', '(max(xs) - min(xs)) // side + 1, (max(ys) - min(ys)) // side + 1', '-(-(max(xs) - min(xs)) // side), (max(ys) - min(ys)) // side + 1'),
    ('2.2 exactly `least` is left out', 'rule_2', 'if 1_000 * shared >= least * side**2:', 'if 1_000 * shared > least * side**2:'),
    ('2.2 the sides of filled holes make the grid', 'rule_2', 'xs = [x for part in shape for ring', 'xs = [x for part in (outline if holes == "fill" and by == "whole" else shape) for ring'),
    ('2.2 a filled hole is not checked', 'rule_2', "('Corner', lambda: has_far_corner([outline])),", "('Corner', lambda: has_far_corner([used])),"),
    ('2.2 `left` counts cells that are not kept as covered', 'rule_2', "                    covered += shared", "                covered += shared"),
    ('2.3 exactly `over` is enough', 'rule_2', 'b > 0 and 1_000 * a > over * b))', 'b > 0 and 1_000 * a >= over * b))'),
    ('2.3 pixels without a class are in the base', 'rule_2', 'sum(v in crops for v in known), len(known)', 'sum(v in crops for v in known), len(cell)'),
    ('2.3 a class twice counts twice', 'rule_2', 'a, b = sum(v in crops for v in known)', 'a, b = sum(crops.count(v) for v in known)'),
    ('2.4 lines without a key are joined with each other', 'rule_2', 'if key is not None and other == key]', 'if other == key]'),
    ('2.4 the place of a table counts no absent ones', 'rule_2', '        for n, (_, lines) in there:\n            keys', '        for n, (_, lines) in enumerate((table for _, table in there), 1):\n            keys'),
    ('2.4 a missing value is the last', 'rule_2', "if part.get(name) is not None]", 'if name in part]'),
    ('2.4 in doubt only when the first and last differ', 'rule_2', 'if len(set(known)) > 1:', 'if known and known[0] != known[-1]:'),
    ('2.4 a missing key twice is refused', 'rule_2', 'keys = [key for key, _ in lines if key is not None]', 'keys = [key for key, _ in lines]'),
    ('2.5 only a and e', 'rule_2', 'Fraction(abs(a * e - b * d), 10**14)', 'Fraction(abs(a * e), 10**14)'),
    ('2.6 "missing" comes before 1', 'rule_2', '14 if v is None else v', '0 if v is None else v'),
    ('2.6 the later year at the same way from the middle', 'rule_2', '(abs(2 * vote[0] - (Y + 1)), vote[0]))[1]', '(abs(2 * vote[0] - (Y + 1)), -vote[0]))[1]'),
    ('2.6 the middle year even when it voted for no leader', 'rule_2', 'winner = min(voted, key', 'winner = min(votes, key'),
    ('2.6 `late` takes the last year', 'rule_2', 'winner = max(voted, key', 'winner = max(votes, key'),
    ('2.6 a vote for missing is a known year', 'rule_2', 'answers.append((winner, most, known,', 'answers.append((winner, most, len(votes),'),
    ('2.7 0 is no value', 'rule_2', 'numbers[0 if value is not None else 1] += 1', 'numbers[0 if value else 1] += 1'),
    ('2.7 other land and no class are one number', 'rule_2', 'numbers[2 if c is not None else 3] += 1', 'numbers[2] += 1'),
    ('2.8 the last day is always in', 'rule_2', "(day == last and end == 'with')", 'day == last'),
    ('2.8 a value without a weight is good', 'rule_2', '(weight is not None and weight not in drop)', 'weight not in drop'),
    ('2.8 n counts the good dates', 'rule_2', "'n': len(window)}", "'n': len(good)}"),
    ('2.8 weights in `drop` are not checked', 'rule_2', '\n         or any(outside(w, 0, 100) for w in drop)))', '))'),
    ('2.9 the mean over all pixels', 'rule_2', 'Y * sum(part for part, _ in with_power)', 'Y * sum(p[0] for p in pixels)'),
    ('2.9 exactly `least` is 0', 'rule_2', 'days_a_year = 0 if s < 1_000', 'days_a_year = 0 if s <= 1_000'),
    ('2.9 `least` is compared with the days of a year', 'rule_2', 'days_a_year = 0 if s < 1_000 * least', 'days_a_year = 0 if s < 1_000 * least * Y'),
    ('2.10 a limit belongs to the interval before', 'rule_2', '(a is None or x >= a) and (b is None or x < b)', '(a is None or x > a) and (b is None or x <= b)'),
    ('2.10 cuts without a change of the label stay', 'rule_2', 'if label(limit) != labels[-1]:', 'if True:'),
    ('2.10 all blanks are taken off', 'rule_2', "piece.strip(' ')", 'piece.strip()'),
    ('2.10 digits of all scripts', 'rule_2', r"r'(-?[0-9]+(?:\.[0-9]{1,6})?)'", r"r'(-?\d+(?:\.\d{1,6})?)'"),
    ('2.10 one number alone comes before its size', 'rule_2', "        if any(abs(n) > 10**9 * MILLION for n in numbers):\n            return 'Number'\n        if form is ALONE:\n            return 'Single'", "        if form is ALONE:\n            return 'Single'\n        if any(abs(n) > 10**9 * MILLION for n in numbers):\n            return 'Number'"),
    ('2.10 the same number twice is no fault', 'rule_2', 'numbers[0] >= numbers[1]', 'numbers[0] > numbers[1]'),
    ('2.11 175 is 174', 'rule_2', '17_500 - C)', '17_400 - C)'),
    ('2.12 the root is rounded down', 'rule_2', '    d = (n + 1) // 2\n    assert (d == 0 or (2 * d - 1)**2 <= four_squares) and four_squares < (2 * d + 1)**2', '    d = n // 2'),
    ('2.12 a half goes down', 'rule_2', "    note('2.12 a root", "    d -= d > 0 and four_squares == (2 * d - 1)**2\n    note('2.12 a root"),
    ('2.12 the denominator is not looked at', 'rule_2', ' or T.denominator > most_denominator', ''),
]


def load(changes):
    """The programs as modules, with changes of their text, and a fresh copy of the made-up inputs."""
    for name in ('rule_1', 'rule_2', 'made_up'):
        module = sys.modules[name] = types.ModuleType(name)
        module.__file__ = str(HERE / f'{name}.py')
        text = TEXT[name]
        for where, old, new in changes:
            if where == name:
                assert text.count(old) == 1, f'{text.count(old)} times: {old}'
                text = text.replace(old, new)
        exec(compile(text, name, 'exec'), module.__dict__)
    return sys.modules['made_up'], sys.modules['rule_1'].Refused


def differing_examples():
    said = io.StringIO()
    with contextlib.redirect_stdout(said):
        try:
            exec(compile(TEXT['examples'], 'examples', 'exec'), {'__name__': 'examples'})
        except SystemExit:
            pass
        except Exception as e:
            print('DIFFERS stopped', type(e).__name__)
    return [len(re.findall(which, said.getvalue(), re.M)) for which in ('^DIFFERS', '^DIFFERS  example')]


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 800
    good = [(kind, case, repr(got)) for kind, case, got in load([])[0].cases(1, count)]
    assert differing_examples() == [0, 0]
    print(' examples   worked  made up  mistake')
    seen = [0, 0, 0]
    for name, where, old, new in BREAKS:
        made_up, refused = load([(where, old, new)])
        answers = {kind: answer for kind, _, answer, _, _ in made_up.KINDS}
        others = 0
        for kind, case, expected in good:
            section, of_kind = name.split()[0], kind.split()[0]
            if section not in ('1.1', of_kind) and (section, of_kind) != ('1.5', '1.7'):
                continue
            try:
                got = answers[kind](**case)
            except refused as e:
                got = {'refused': e.reason, **({} if e.place is None else {'place': e.place})}
            except Exception as e:
                got = type(e).__name__
            others += repr(got) != expected
        row = [*differing_examples(), others]
        seen = [n + (v > 0) for n, v in zip(seen, row)]
        print(''.join(f'{v:9}' for v in row) + f'  {name}' + ('' if row[0] and row[2] else '   NOT SEEN BY BOTH'), flush=True)
    print(f'{len(BREAKS)} mistakes. Seen by the examples: {seen[0]}, by the worked examples alone: {seen[1]}, by the made-up inputs: {seen[2]}')


if __name__ == '__main__':
    main()
