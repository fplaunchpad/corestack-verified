"""Faults planted in image_places.py, one at a time, and whether the made-up questions find them.

    planted.py [SEED]

A fault is a piece of the text of the program and what stands there in its place, or two refusals that change places. It is
found when at least 20 of the 2,000 questions of one kind, or one of `large`, get another answer. The others are printed.
It ends with an error when one of them is not in NOT_FOUND.
"""
import signal
import sys

import made_up

PET = [
    ('(2 * column + 1) * size',
     '2 * column * size'),
    ('(2 * row + 1) * size',
     '2 * row * size'),
    ('(2 * column + 1) * size',
     '(2 * column - 1) * size'),
    ('2 * north - (2 * row',
     '2 * north + (2 * row'),
    ('240 * (180 + low) - Fraction(1, 2), 240 * (180 + high) - Fraction(1, 2)',
     '240 * (180 + low), 240 * (180 + high)'),
    ('240 * (90 - latitude) - Fraction(1, 2)',
     '240 * (90 - latitude)'),
    ('cos_between(abs(latitude), p)',
     '[Fraction(1)] * 2'),
    ('low = high = longitude / 2',
     'low = high = longitude'),
    ('sorted(longitude * bound for',
     'list(longitude * bound for'),
    ('outside(under, 1, 10**18), ',
     'outside(under, 0, 10**18), '),
    ('outside(under, 1, 10**18), ',
     'outside(under, 1, 10**19), '),
    ('outside(under, 1, 10**18) or outside(size, 1',
     'outside(under, 1, 10**19) or outside(size, 1'),
    ('outside(size, 1, 10**18)',
     'outside(size, 0, 10**18)'),
    ('outside(size, 1, 10**18)',
     'outside(size, 1, 10**19)'),
    ('outside(size, 1, 10**18)',
     'outside(size, -5, 10**18)'),
    ('outside(column, 0, 10**7)',
     'outside(column, -1, 10**7)'),
    ('outside(column, 0, 10**7)',
     'outside(column, 0, 10**7 + 1)'),
    ('outside(column, 0, 10**7)',
     'outside(column, 0, 10**7 - 1)'),
    ('outside(row, 0, 10**7)',
     'outside(row, -1, 10**7)'),
    ('outside(row, 0, 10**7)',
     'outside(row, 0, 10**7 + 1)'),
    ('outside(row, 0, 10**7)',
     'outside(row, 1, 10**7)'),
    ('outside(found[0], -180, 180)',
     'outside(found[0], -181, 180)'),
    ('outside(found[0], -180, 180)',
     'outside(found[0], -180, 181)'),
    ('outside(found[0], -180, 180)',
     'abs(found[0]) >= 180'),
    ('outside(found[1], -60, 60)',
     'outside(found[1], -61, 60)'),
    ('outside(found[1], -60, 60)',
     'outside(found[1], -60, 61)'),
    ('outside(found[1], -60, 60)',
     'abs(found[1]) >= 60'),
    ('outside(width, 1, 400)',
     'outside(width, 0, 400)'),
    ('outside(width, 1, 400)',
     'outside(width, 1, 401)'),
    ('outside(height, 1, 400)',
     'outside(height, 0, 400)'),
    ('outside(height, 1, 400)',
     'outside(height, 1, 401)'),
    ('columns - width)',
     'columns - width + 1)'),
    ('rows - height)',
     'rows - height + 1)'),
    ('outside(column, 0, columns',
     'outside(column, -1, columns'),
    ('outside(row, 0, rows',
     'outside(row, -1, rows'),
    ('(row - top) * width + column - first',
     '(column - first) * height + row - top'),
    ('(row - top) * width + column - first',
     '(top + height - 1 - row) * width + column - first'),
    ('(1 - right) * down, right * down, (1 - right) * (1 - down), right * (1 - down)',
     '(1 - right) * (1 - down), right * (1 - down), (1 - right) * down, right * down'),
    ('(1 - right) * down, right * down, (1 - right) * (1 - down), right * (1 - down)',
     'right * down, (1 - right) * down, right * (1 - down), (1 - right) * (1 - down)'),
    ('(k, r + 1), (k + 1, r + 1), (k, r), (k + 1, r)',
     '(k, r), (k + 1, r), (k, r + 1), (k + 1, r + 1)'),
    ('at is None and weight for',
     'at is None for'),
    ('at is None and weight for',
     'False for'),
    ("elif short == 'none':",
     "elif short == 'leave':"),
    ('        if weight == 0:\n            continue\n',
     ''),
    ('return top / under if under',
     'return top if under'),
    ('outside(numbers[at], lo, hi)',
     'outside(numbers[at], lo + 1, hi)'),
    ('outside(numbers[at], lo, hi)',
     'outside(numbers[at], lo, hi - 1)'),
    ('start <= d < end',
     'start <= d <= end'),
    ('start <= d < end',
     'start < d < end'),
    ('C < least',
     'C <= least'),
    ("by == 'days' and C < least",
     'C < least'),
    ("C if by == 'days' else 8 * n",
     '8 * n'),
    ("C if by == 'days' else 8 * n",
     'C'),
    ('else 8 * n',
     'else 8 * len(belong)'),
    ('Fraction(c, s * over)',
     'Fraction(1, over)'),
    ('len(images) > 1_000',
     'len(images) > 1_001'),
    ('d + s > after',
     'd + s >= after'),
    ('d + s > after',
     'd + s > after + 1'),
    ('outside(s, 1, 8)',
     'outside(s, 0, 8)'),
    ('outside(s, 1, 8)',
     'outside(s, 1, 9)'),
    ('outside(d, 0, LAST_DAY)',
     'outside(d, -1, LAST_DAY)'),
    ('outside(d, 0, LAST_DAY)',
     'outside(d, 0, LAST_DAY + 1)'),
    ('-MILLION, MILLION',
     '-MILLION, MILLION + 1'),
    ('-MILLION, MILLION',
     '-MILLION - 1, MILLION'),
    (' or lo > hi',
     ''),
    ('outside(lo, -BILLION,',
     'outside(lo, -BILLION - 1,'),
    ('outside(hi, -BILLION, BILLION)',
     'outside(hi, -BILLION, BILLION + 1)'),
    ('outside(least, 1, 366)',
     'outside(least, 0, 366)'),
    ('outside(least, 1, 366)',
     'outside(least, 1, 367)'),
    ('outside(a, 1, BILLION)',
     'outside(a, 0, BILLION)'),
    ('outside(a, 1, BILLION)',
     'outside(a, 1, BILLION + 1)'),
    ('outside(b, 1, BILLION)',
     'outside(b, 0, BILLION)'),
    ('outside(b, 1, BILLION)',
     'outside(b, 1, BILLION + 1)'),
    ('sums = sorted(A + B * (bound - k) for bound in (low, high))',
     'sums = [sum(sorted((straight[i][0] + straight[i][1] * (bound - k)) * factor for bound in (low, high))[j] for i, factor in factors.items() if i in straight) for j in (0, 1)]'),
    ('sums = sorted(A + B * (bound - k) for bound in (low, high))',
     'sums = [A + B * (low - k)] * 2'),
    ('if one is not None and one != other:',
     'if one is not None:'),
    ('CLOSEST = 4_000',
     'CLOSEST = 100'),
    ('reason, n, C] if one == other else [None, 5, n, C]',
     'reason, n, C] if one == other else [None, 5, None, None]'),]
DAY = [
    ("[(column + i, row + j) for j in (0, 1) for i in (0, 1)] for row in (0, 2) for column in (0, 2)", "[(i, row) for i in range(4)] for row in range(4)"),
    ("[(column + i, row + j) for j in (0, 1) for i in (0, 1)] for row in (0, 2) for column in (0, 2)", "[(column, j) for j in range(4)] for column in range(4)"),
    ("(None, 64, 128, 191, 255)", "(None, 64, 128, 192, 255)"), ("(None, 64, 128, 191, 255)", "(None, 64, 128, 191, 256)"), ("(None, 64, 128, 191, 255)", "(None, 63, 128, 191, 255)"), ("(None, 64, 128, 191, 255)", "(None, 64, 127, 191, 255)"), ("(None, 64, 128, 191, 255)", "(None, 1, 1, 1, 1)"),
    ("(None, 1, 2, 3, 4)", "(None, 1, 1, 1, 1)"), ("(None, 1, 2, 3, 4)", "(None, 64, 128, 191, 255)"), ("{'degree': 1, 'quarter': 4}", "{'degree': 4, 'quarter': 1}"), ("each * (longitude + 180) - Fraction(1, 2)", "each * (longitude + 180)"), ("each * (90 - latitude) - Fraction(1, 2)", "each * (90 - latitude)"),
    ("(4 * column + i, 4 * row + j)", "(4 * column + i + 1, 4 * row + j)"), ("(4 * column + i, 4 * row + j)", "(4 * column + i, 4 * row + j - 1)"), ("        if weight == 0:\n            found.append(None)\n            continue\n", ""), ("    refuse_if(any(None in group for group in found[-1]), 'Cells')", "    pass"),
    ("refuse_if(any(None in group for group in found[-1]), 'Cells')", "refuse_if(all(None in group for group in found[-1]), 'Cells')"), ("Fraction(weight * sum(there), len(there))", "Fraction(weight * sum(there), 4)"), ("top / under if under else None\n\n\ndef quantities_of", "top / 1020 if under else None\n\n\ndef quantities_of"),
    ("time - HALF_DAY <= t < time + HALF_DAY", "time - HALF_DAY < t < time + HALF_DAY"), ("time - HALF_DAY <= t < time + HALF_DAY", "time - HALF_DAY <= t <= time + HALF_DAY"), ("time - HALF_DAY <= t < time + HALF_DAY", "t // DAY == time // DAY"), ("for quantities in of_the_day])", "for quantities in of_the_day[:1]])"),
    ("for quantities in of_the_day])", "for quantities in of_the_day[-1:]])"), ("weights, short) for q in range(17)]", "weights, short if q < 16 else 'leave') for q in range(17)]"), ("weights, short) for q in range(17)]", "weights, 'leave') for q in range(17)]"), ("quantities[q], groups", "quantities[max(q - 1, 0)], groups"),
    ("1 if zone is None else 2 if zone not in forests else 3 if None in pixel else 4 if quantities is None", "3 if None in pixel else 1 if zone is None else 2 if zone not in forests else 4 if quantities is None"), ("3 if None in pixel else 4 if quantities is None", "4 if quantities is None else 3 if None in pixel"),
    ("else 5 if None in quantities else 0", "else 5 if None in quantities[:16] else 0"), ("for number, outline in zones if do_touch(area, outline)", "for number, outline in sorted(zones) if do_touch(area, outline)"), ("for number, outline in zones if do_touch(area, outline)", "for number, outline in zones if number in forests and do_touch(area, outline)"),
    ("for number, outline in zones if do_touch(area, outline)", "for number, outline in zones[::-1] if do_touch(area, outline)"), ("mean_of_trees(forests[zone], pixel", "mean_of_trees(forests[zone][:1], pixel"), ("len(weather) > 100 or", "len(weather) > 101 or"), ("len(weather) > 100 or", "len(weather) >= 100 or"), ("len(zones) > 100", "len(zones) > 101"),
    ("len(zones) > 100", "len(zones) >= 100"), ("len(forests) > 20", "len(forests) > 21"), ("len(forests) > 20", "len(forests) >= 20"), ("for ring in part) > MILLION", "for ring in part) >= MILLION"), ("for ring in part) > MILLION", "for ring in part) > MILLION + 1"), ("outside(v, 0, 65_535) for v in pixel", "outside(v, -1, 65_535) for v in pixel"),
    ("outside(v, 0, 65_535) for v in pixel", "outside(v, 0, 65_536) for v in pixel"), ("-10**14, 10**14", "-10**14 - 1, 10**14"), ("-10**14, 10**14", "-10**14, 10**14 + 1"), ("t >= after", "t > after"), (" or any(t >= after for t, after in zip(moments, moments[1:]))", ""), ("times + moments", "moments"), ("times + moments", "times"),
    ("-WEATHER, WEATHER) for _", "-WEATHER - 1, WEATHER) for _"), ("-WEATHER, WEATHER) for _", "-WEATHER, WEATHER + 1) for _"), ("GRIDS['quarter']), 'Block'", "GRIDS['modis']), 'Block'"), ("-180 * UNIT, 180 * UNIT", "-180 * UNIT - 1, 180 * UNIT"), ("-180 * UNIT, 180 * UNIT", "-180 * UNIT, 180 * UNIT + 1"),
    ("-60 * UNIT, 60 * UNIT", "-60 * UNIT - 1, 60 * UNIT"), ("-60 * UNIT, 60 * UNIT", "-60 * UNIT, 60 * UNIT + 1"), ("is_wrong_outline(area) or ", ""), ("outside(number, 1, 100)", "outside(number, 0, 100)"), ("outside(number, 1, 100)", "outside(number, 1, 101)"), (" or len(set(numbers)) < len(numbers)", ""),
    ("outside(len(trees), 1, 1_000)", "outside(len(trees), 0, 1_000)"), ("outside(len(trees), 1, 1_000)", "outside(len(trees), 1, 1_001)")]
ZONE = [
    ("ring[(i + 1) % len(ring)]) for part", "ring[min(i + 1, len(ring) - 1)]) for part"), ("a == 0 and is_within(p, q, s) or b == 0 and is_within(p, q, t) or ", ""), ("c == 0 and is_within(s, t, p) or d == 0 and is_within(s, t, q)", "False"), ("a == 0 and is_within(p, q, s)", "a == 0"),
    ("    return a == 0 and is_within(p, q, s) or b == 0 and is_within(p, q, t) or c == 0 and is_within(s, t, p) or d == 0 and is_within(s, t, q)", "    return False"), ("        return True\n    return a == 0", "        return False\n    return a == 0"), ("(a > 0 > b or a < 0 < b) and (c > 0 > d or c < 0 < d)", "a > 0 > b or a < 0 < b"),
    ("                    inside = not inside", "                    inside = True"), ("        inside = False\n        for ring in part:", "        inside = False\n        for ring in part[:1]:"), ("        if inside:\n            return True\n    return False", "    return inside if outline else False"), ("(y1 > y) != (y2 > y)", "(y1 >= y) != (y2 > y)"),
    ("            break\n        sides, others", "            return False\n        sides, others"), ("any(is_in(ring[0], other) for part in one for ring in part if ring) or ", ""), (" or any(is_in(ring[0], one) for part in other for ring in part if ring)", ""), ("for part in one for ring in part if ring", "for part in one[:1] for ring in part if ring"),
    ("for part in other for ring in part if ring", "for part in other[:1] for ring in part if ring"), ("box[0] <= east and", "box[0] < east and"), ("box[2] >= west", "box[2] > west"), ("box[1] <= north", "box[1] < north"), ("box[3] >= south", "box[3] > south"), ("each[0][2] >= box[0]", "each[0][2] > box[0]"),
    ("other_box[1] <= box[3]", "other_box[1] < box[3]"), ("other_box[3] >= box[1]", "other_box[3] > box[1]"), ("        mine.append((box, edge))\n", "        mine[:] = [(box, edge)]\n")]
MONTH = [
    ("len(scenes) > 400", "len(scenes) > 401"), ("len(scenes) > 400", "len(scenes) >= 400"), ("len(weather) > 5_000", "len(weather) > 5_001"), ("len(weather) > 5_000", "len(weather) >= 5_000"), ("weather, 0, 10**13)", "weather, -1, 10**13)"), ("weather, 0, 10**13)", "weather, 0, 10**13 + 1)"),
    ("zip(scenes, places)", "zip(scenes, places[:1] * len(places))"), ("for position in positions]", "for position in positions[:1] * len(positions)]"), ("start * DAY <= time < end * DAY", "start * DAY < time < end * DAY"), ("start * DAY <= time < end * DAY", "start * DAY <= time <= end * DAY"),
    ("sum(there) / len(there) * a / b", "sum(there) / len(inside) * a / b"), ("2 if inside else 1, len(inside), len(there)", "1 if inside else 2, len(inside), len(there)"), ("len(inside), len(there)])", "len(there), len(there)])"), ("None if None in pixel else quantities_of", "quantities_of")]

# What few or none can find, and why.
NOT_FOUND = {
    "list(longitude * bound for": "the two bounds in the other order: the smaller sum is looked for later",
    "[A + B * (low - k)] * 2": "only the lower bound: seen when a figure is a tie but for the last digits",
    "CLOSEST = 100": "all other figures are decided by the first bounds",
}


def moved(text):
    """Of each of the three questions, each two refusals that stand one after the other, exchanged where they can be."""
    for name in ('pet_of_a_month', 'evapotranspiration_of_a_day', 'evapotranspiration_of_a_month'):
        start = text.index(f'def {name}(')
        end = text.index("'Scale')\n", start) + len("'Scale')\n")
        lines = text[start:end].splitlines(keepends=True)
        those = [i for i, line in enumerate(lines) if line.startswith('    refuse_') or 'degrees_of' in line or 'cells_of_weather' in line or 'trees_of' in line]
        for i, k in zip(those, those[1:]):
            other = lines[:]
            other[i:k + 1] = [lines[k], *lines[i + 1:k], lines[i]]
            yield f'{name}: {lines[k].strip()[:60]} before {lines[i].strip()[:60]}', text[:start] + ''.join(other) + text[end:]


def late(*_):
    raise TimeoutError


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    text = open(made_up.__file__.replace('made_up.py', 'image_places.py')).read()
    signal.signal(signal.SIGALRM, late)
    kinds = {'pet_of_a_month': ['refused pet', 'two faults of pet', 'flat pet', 'open pet', 'pet'], 'evapotranspiration_of_a_day': ['refused day', 'two faults of day', 'zone', 'day', 'large'], 'evapotranspiration_of_a_month': ['refused month', 'two faults of month', 'month', 'large']}
    faults = []
    for those, name in ((PET, 'pet_of_a_month'), (DAY, 'evapotranspiration_of_a_day'), (ZONE, 'evapotranspiration_of_a_day'), (MONTH, 'evapotranspiration_of_a_month')):
        for old, new in those:
            assert old in text, old
            faults.append((f'{old[:70]!r} as {new[:70]!r}', new, kinds[name], text.replace(old, new, 1)))       # the first of them
    faults += [(name, name, kinds[name.split(':')[0]], changed) for name, changed in moved(text)]
    made, bad = {}, 0
    for name, new, those, changed in faults:
        space = {'__name__': 'planted'}
        exec(compile(changed, name, 'exec'), space)
        best = 0, None
        for kind in those:
            if kind not in made:
                made[kind] = [(question, answer) for question, _, answer in made_up.made(seed, 2000, kind)]
            enough, found = 1 if kind == 'large' else 20, 0
            for question, answer in made[kind]:
                signal.setitimer(signal.ITIMER_REAL, 60 if kind == 'large' else 2)
                try:
                    got = space['answer'](question)
                except Exception as why:
                    got = repr(why)
                signal.setitimer(signal.ITIMER_REAL, 0)
                found += got != answer
                if found == enough:
                    break
            best = max(best, (found, kind), key=lambda each: each[0])
            if found == enough:
                break
        else:
            why = next((why for part, why in NOT_FOUND.items() if part in new), None)
            bad += why is None
            print(f'found by {best[0]} of {best[1]}: {name}. ' + (f'Expected: {why}' if why else 'NOT EXPECTED'), flush=True)
    print(f'{len(faults)} faults, {bad} not found and not expected')
    return bad > 0


if __name__ == '__main__':
    sys.exit(main())
