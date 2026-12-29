"""Mistakes planted in copies of rule_1.py, one at a time, and which test sees each.

    breaks_1.py [COUNT]

The copies are only in memory. `examples`: how many checks of examples_1.py differ. `worked`: how
many of these are worked examples of the words. `made up`: how many of the made-up inputs (COUNT of
each kind, seed 1, usually 1,200) get another answer than from the program without the mistake. Only
the kind of the section with the mistake is tried, and all kinds for sections 1, 2 and 13. With some
mistakes the program does not end: a case is stopped after a quarter of a second, the examples after
five, and both count as different.
"""
import contextlib
import copy
import io
import re
import signal
import sys
import types
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEXT = {name: (HERE / f'{name}.py').read_text() for name in ('rule_1', 'examples_1', 'made_up_1')}
TEXT['examples_1'] = TEXT['examples_1'].replace('MANY = 150', 'MANY = 20')

BREAKS = [
    ('1 a half goes to the even number', 'return floor(Fraction(a) / b + Fraction(1, 2))', 'return round(Fraction(a) / b)'),
    ('1 a half goes away from 0', 'return floor(Fraction(a) / b + Fraction(1, 2))', 'return floor(abs(Fraction(a) / b) + Fraction(1, 2)) * (1 if a >= 0 else -1)'),
    ('1 rounded down', 'return floor(Fraction(a) / b + Fraction(1, 2))', 'return floor(Fraction(a) / b)'),
    ('2 the last missing cell gives the reason', 'for _, reason in cells if reason != KNOWN)', 'for _, reason in list(cells)[::-1] if reason != KNOWN)'),
    ('2 the smallest reason is given', 'return next((reason for _, reason in cells if reason != KNOWN), KNOWN)', 'return min((reason for _, reason in cells if reason != KNOWN), default=KNOWN)'),
    ('2 "no answer" comes after the other reasons', 'return next((reason for _, reason in cells if reason != KNOWN), KNOWN)', 'return next((x for x in sorted((c[1] for c in cells), key=lambda x: x == 5) if x), KNOWN)'),
    ('2 a cell of M with reason 0 is accepted', '(value == M) != (reason != KNOWN)\n            or (value != M and outside(', '(value != M and reason != KNOWN)\n            or (value != M and outside('),
    ('2 a known value with a reason is accepted', '(value == M) != (reason != KNOWN)\n            or (value != M and outside(', '(value == M and reason == KNOWN)\n            or (value != M and outside('),
    ('2 reason 6 is accepted', '    value, reason = cell\n    return (outside(reason, (0, 5)) or (value == M) != (reason != KNOWN)\n            or (value != M and outside(', '    value, reason = cell\n    return (outside(reason, (0, 6)) or (value == M) != (reason != KNOWN)\n            or (value != M and outside('),
    ('2 -1,000,000,000,000 is a missing value', 'or (value == M) != (reason != KNOWN)\n            or (value != M and outside', 'or (value in (M, -10**12)) != (reason != KNOWN)\n            or (value != M and outside'),
    ('3 the share is of all members', 'nearest(MILLION * holding(known), len(known))', 'nearest(MILLION * holding(known), len(members))'),
    ('3 `edge` exchanged', "h * d >= c * k if edge == 'at_least' else h * d > c * k", "h * d > c * k if edge == 'at_least' else h * d >= c * k"),
    ('3 the rounded share is compared with the quorum', "h * d >= c * k if edge == 'at_least'", "nearest(MILLION * h, k) * d >= c * MILLION if edge == 'at_least'"),
    ('3 with `strict` h is missing too', "'h': [holding(known), KNOWN],", "'h': figure_of_list(members, gaps, holding) if members else [0, KNOWN],"),
    ('3 nothing known gives "no answer"', "if missing and (gaps == 'strict' or not known):", "if missing and gaps == 'strict':"),
    ('3 an absent list has the counts 0', "return {name: [M, NO_LAYER] for name in ('n', 'k', 'h', 'share', 'enough')}", "return {name: [0, KNOWN] if name in 'nkh' else [M, NO_LAYER] for name in ('n', 'k', 'h', 'share', 'enough')}"),
    ('3 ≥ is >', "'≥': lambda x, l: x >= l,", "'≥': lambda x, l: x > l,"),
    ('3 ≤ is <', "'≤': lambda x, l: x <= l,", "'≤': lambda x, l: x < l,"),
    ('3 the quorum can be above 1', 'or outside(c, (0, d))', 'or outside(c, (0, 1_000))'),
    ('3 `limit` is not looked at when the list is absent', 'op not in COMPARE or outside(limit, AMOUNT) or outside(d', 'op not in COMPARE or (members != ABSENT and outside(limit, AMOUNT)) or outside(d'),
    ('4 pi is 355/113', '            if largest_k(low) == largest_k(high):', '            low = high = Fraction(355, 113)\n            if largest_k(low) == largest_k(high):'),
    ('4 the first bounds of pi are taken', '            if largest_k(low) == largest_k(high):', '            if True:'),
    ('4 the compactness is rounded down', 'root = isqrt(floor(100 * P**2 / (pi * A)))\n            return (root + 1) // 2', 'root = isqrt(floor(100 * P**2 / (pi * A)))\n            return root // 2'),
    ('4 P in cm', 'floor(100 * P**2', 'floor(P**2'),
    ('4 P = 0 has no answer', '        if A == 0:', '        if A == 0 or P == 0:'),
    ('4 A = 0 gives 0', '        if A == 0:\n            return None', '        if A == 0:\n            return 0'),
    ('4 A before P', 'figure([perimeter, area], hundredths)', 'figure([area, perimeter], hundredths)'),
    ('5 east and west exchanged', 'east = sign(longitude[0] - centre_longitude[0])', 'east = sign(centre_longitude[0] - longitude[0])'),
    ('5 `centre` only when both are equal', "(east == 0 or north == 0)", "(east == 0 and north == 0)"),
    ('5 `single` as `centre`', "if axis == 'centre' and", 'if'),
    ('5 the shorter way over the date line', 'east = sign(longitude[0] - centre_longitude[0])', 'east = sign((longitude[0] - centre_longitude[0] + LONGITUDE[1]) % (2 * LONGITUDE[1]) - LONGITUDE[1])'),
    ('5 the latitude up to 180', 'LATITUDE = (-90 * 10**9, 90 * 10**9)', 'LATITUDE = LONGITUDE'),
    ('6 exactly `least` is not large', 'and area >= least]', 'and area > least]'),
    ('6 of equal areas the later one', '(-feature[0], feature[1])', '(-feature[0], -feature[1])'),
    ('6 `cut` whenever some are left out', 'and chosen[-1][0] == left_out[0][0]', ''),
    ('6 `cut` when the last two chosen are equal', 'chosen[-1][0] == left_out[0][0]', 'len(chosen) > 1 and chosen[-1][0] == chosen[-2][0]'),
    ('6 places from 0', 'in enumerate(areas, 1) if', 'in enumerate(areas) if'),
    ('6 the number of large ones is that of the chosen', "'large': [len(large), KNOWN]", "'large': [len(chosen), KNOWN]"),
    ('6 missing ones are no features', "'features': [len(areas), KNOWN]", "'features': [sum(c[1] == KNOWN for c in areas), KNOWN]"),
    ('7 `distance` and `divergence` exchanged', "t**2 if on == 'distance' else t", "t if on == 'distance' else t**2"),
    ('7 the logarithm with base 2', '    return Fraction(low, scale), Fraction(high, scale)', '    return Fraction(low, scale) * 1_000_000 / 693_147, Fraction(high, scale) * 1_000_000 / 693_147'),
    ('7 the first bounds are taken', '        if high <= border:\n', '        if True:\n'),
    ('7 the shares are not divided by their sum', '        u, v = a * T, b * S     # p and q times S * T', '        u, v = a * S, b * S     # p and q times S * T'),
    ('7 `limit` 0 compares the shares and not the mixes', 'any(a * T != b * S for', 'any(a != b for'),
    ('7 with `limit` 0 all differ', 'return any(a * T != b * S for a, b in zip(first, second))', 'return True'),
    ('7 without the factor 1/2', 'scale = 2 * S * T << bits', 'scale = S * T << bits'),
    ('7 only the watershed is compared with the middle', '        for w in (u, v):', '        for w in (u, u):'),
    ('7 of equal shares the larger number', '(-shares[number - 1], number)', '(-shares[number - 1], -number)'),
    ('7 `equal` does not count the largest itself', 'answer(shares.count(max(shares)))', 'answer(shares.count(max(shares)) - 1)'),
    ('7 a sum of 0 has a largest', 'value if sum(shares) > 0 else None', 'value'),
    ('7 the largest of the tehsil name the watershed', "'tehsil': two_largest(tehsil)", "'tehsil': two_largest(tehsil) if not first_missing(watershed) else two_largest(watershed)"),
    ('8 the rest can be below 0', 'else max(T - s, 0)', 'else T - s'),
    ('8 `over` when the sum is the whole', 'int(s > T)', 'int(s >= T)'),
    ('8 the share of the sum is the sum of the rounded shares', 'figure([*parts, whole], lambda: share(s))', 'figure([*parts, whole], lambda: None if T == 0 else sum(share(x) for x, _ in parts))'),
    ('8 the share of the rest is what is left to 100 percent', 'lambda: share(rest)', 'lambda: None if T == 0 else max(MILLION - share(s), 0)'),
    ('8 the whole comes before the parts', "'rest': figure([*parts, whole]", "'rest': figure([whole, *parts]"),
    ('8 the whole comes before the part in a share', 'figure([part, whole], lambda: share(part[0]))', 'figure([whole, part], lambda: share(part[0]))'),
    ('8 the alert names the whole', "'alert': figure(parts,", "'alert': figure([*parts, whole],"),
    ('8 a share names all parts', '[figure([part, whole], lambda', '[figure([part, *parts, whole], lambda'),
    ('8 no part is accepted', 'outside(len(parts), (1, 100))', 'outside(len(parts), (0, 100))'),
    ('9 `edge` exchanged', "together >= weeks if edge == 'at_least' else together > weeks", "together > weeks if edge == 'at_least' else together >= weeks"),
    ('9 a year without weeks is an other year', '            apart += 1\n            continue', "            apart += 1\n            groups['other'].append((a, b))\n            continue"),
    ('9 weeks that are missing do not matter with `strict`', "for cell in line[:2]]) if gaps == 'strict' else KNOWN", "for cell in line[:2]]) if False else KNOWN"),
    ('9 weeks that are missing matter with `skip`', "for cell in line[:2]]) if gaps == 'strict' else KNOWN", 'for cell in line[:2]])'),
    ('9 the mean of `a` needs `b`', 'A, B, BOTH = (0,), (1,), (0, 1)\n', "A, B, BOTH = (0, 1), (1,), (0, 1)\n    mean = lambda used: Fraction(sum(y[0] for y in used), len(used))\n"),
    ('9 the part takes sums over all known values', "            return Fraction(MILLION * sum(b for _, b in used), total) if total > 0 else None\n        each", "            return Fraction(MILLION * sum(b for _, b in used), total) if total != 0 else None\n        each"),
    ('9 `years`: a year without `a` counts with 0', 'MILLION * sum(each) / len(each) if each', 'MILLION * sum(each) / len(used) if each'),
    ('9 `years`: `a` other than 0', 'for a, b in used if a > 0]', 'for a, b in used if a != 0]'),
    ('9 the sign of the rounded mean', 'rounded(exact(group, A, mean), sign)', 'rounded(rounded(exact(group, A, mean)), sign)'),
    ('9 `strong` from the rounded difference', 'int(contrast > limit)', 'int(nearest(contrast) > limit)'),
    ('9 `strong` at exactly `limit`', 'int(contrast > limit)', 'int(contrast >= limit)'),
    ('9 percent of the drought years', 'nearest(MILLION * contrast, in_others) if in_others > 0', 'nearest(MILLION * contrast, in_drought) if in_drought > 0'),
    ('9 percent of a mean below 0', 'in_others) if in_others > 0 else None', 'in_others) * 1 if in_others else None'),
    ('9 the other years come first', "means = exact('drought', A, mean), exact('other', A, mean)\n    in_drought, in_others = means[0][0], means[1][0]", "means = exact('other', A, mean), exact('drought', A, mean)\n    in_drought, in_others = means[1][0], means[0][0]"),
    ('9 `amount` compares sums', 'Fraction(sum(a - b for a, b in used), len(used))', 'Fraction(sum(a - b for a, b in used))'),
    ('9 `harder` from the rounded drops', 'sign(both[0][0] - both[1][0])', 'sign(nearest(both[0][0]) - nearest(both[1][0]))'),
    ('9 `amount` needs a sum above 0', '        return Fraction(sum(a - b for a, b in used), len(used))', '        return Fraction(sum(a - b for a, b in used), len(used)) if sum(a for a, _ in used) > 0 else None'),
    ('9 an answer of -1,000,000,000,000 is taken as missing', 'return [value if reason else change(value), reason]', 'return [value if reason else change(value), reason or 5 * (value == -10**12)]'),
    ('9 `years`: only the years with `a` above 0 are used ones', "'part': rounded(exact(group, BOTH, part)) + [len(used_by(group, BOTH))]", "'part': rounded(exact(group, BOTH, part)) + [sum(ratio == 'sums' or a > 0 for a, _ in used_by(group, BOTH))]"),
    ('9 no used years beside a mean that is M', "'mean_a': rounded(exact(group, A, mean)) + [len(used_by(group, A))]", "'mean_a': rounded(exact(group, A, mean)) + [len(used_by(group, A)) * (exact(group, A, mean)[1] == KNOWN)]"),
    ('9 `skip`: a group without a year has the reason of the weeks', "        if missing and (gaps == 'strict' or not used):\n            return [M, missing]\n        return figure([], lambda: value(used)", "        if missing and (gaps == 'strict' or not used):\n            return [M, missing]\n        return figure([] if groups[group] else [cell for line in lines for cell in line[:2]], lambda: value(used)"),
    ('9 201 years', 'len(lines) > 200', 'len(lines) > 201'),
    ('10 a balance of 0 is in the last row with `plus`', "zero == 'plus':\n            row = 0", "zero == 'plus':\n            row = 2"),
    ('10 `flat` exchanged', "flat == 'falling':", "flat == 'own':"),
    ('10 rows and columns exchanged', '3 * row + column + 1', '3 * column + row + 1'),
    ('10 the trend comes first', 'figure([balance, trend], state)', 'figure([trend, balance], state)'),
    ('10 not assessed is above 100 percent', 'stage[0] + 1 if stage[0] < 4 else None', 'min(stage[0] + 1, 4)'),
    ('10 hard rock names the stage', '[0, KNOWN] if hard_rock\n', 'figure([aquifer, stage], lambda: 0) if hard_rock\n'),
    ('10 the stage is not looked at with hard rock', 'or is_wrong(stage, (0, 4))', 'or (aquifer != [0, KNOWN] and is_wrong(stage, (0, 4)))'),
    ('11 0 fills a column with `nonzero`', "(filled == 'known' or value != 0)", 'True'),
    ('11 filled looks at the asked watershed only', 'there = [columns[f][y] for columns in cells]', 'there = [cells[w - 1][f][y]]'),
    ('11 `common` when one column is filled', 'all(is_filled(f, y) for f in range(F))', 'any(is_filled(f, y) for f in range(F))'),
    ('11 `common` takes the first of the years of the columns', '        year_of = [last(lambda y: all(is_filled(f, y) for f in range(F)))] * F', '        year_of = [min(last(lambda y: is_filled(f, y)) for f in range(F))] * F'),
    ('11 "no layer" when the last cell has it', 'no_layer = all(reason == NO_LAYER for columns in cells for _, reason in columns[f])', 'no_layer = cells[-1][f][-1][1] == NO_LAYER'),
    ('11 "no layer" looks at the asked watershed only', 'all(reason == NO_LAYER for columns in cells for', 'all(reason == NO_LAYER for columns in cells[w - 1:w] for'),
    ('11 no year gives "no answer" always', 'NO_LAYER if no_layer else NO_ANSWER', 'NO_ANSWER'),
    ('11 a sum leaves missing figures out', 'figure([figures[f - 1] for f in columns], lambda: sum(figures[f - 1][0] for f in columns))', 'figure([[0, 0]] if any(figures[f - 1][1] == 0 for f in columns) else [figures[f - 1] for f in columns], lambda: sum(figures[f - 1][0] for f in columns if figures[f - 1][1] == 0))'),
    ('11 a sum names its columns by their number', 'figure([figures[f - 1] for f in columns]', 'figure([figures[f - 1] for f in sorted(columns)]'),
    ('11 a column twice in a sum is accepted', '         or any(len(set(columns)) < len(columns) for columns in sums)),', '         ),'),
    ('11 a sum without a column is accepted', ' or any(columns == [] for columns in sums)', ''),
    ('12 an unknown condition comes before one that fails', "        if 'fails' in states:\n            return [0, KNOWN]\n        reasons = [state for state in states if state != 'holds']\n", "        reasons = [state for state in states if state not in ('holds', 'fails')]\n        if 'fails' in states and not reasons:\n            return [0, KNOWN]\n"),
    ('12 a pattern holds when one condition holds', "        if 'fails' in states:", "        if 'holds' in states:\n            return [1, KNOWN]\n        if 'fails' in states:"),
    ('12 `any`: a missing cell hides one that is true', "        if any(COMPARE[op](Fraction", "        if not first_missing(there) and any(COMPARE[op](Fraction"),
    ('12 `any`: missing cells do not matter', "return first_missing(there) or 'fails'", "return (len(there) == 1 and first_missing(there)) or 'fails'"),
    ('12 `any` is all', "        if any(COMPARE[op](Fraction", "        if there and all(COMPARE[op](Fraction"),
    ('12 an empty list is unknown', "return first_missing(there) or 'fails'", "return first_missing(there) or (KNOWN + 4 if not there else 'fails')"),
    ('12 an absent list fails', '            return there\n        if any', "            return 'fails'\n        if any"),
    ('12 `fails`: what is unknown holds', "[state if state == 'holds' else 'fails' for", "[state if state == 'fails' else 'holds' for"),
    ('12 `fails` is not looked at', "            if unknown == 'fails':", '            if False:'),
    ('12 fractions are compared as they are written', 'COMPARE[op](Fraction(*value), Fraction(*limit))', "(COMPARE[op](value, limit) if op in '=≠' else COMPARE[op](Fraction(*value), Fraction(*limit)))"),
    ('12 fractions in floating point', 'COMPARE[op](Fraction(*value), Fraction(*limit))', 'COMPARE[op](value[0] / value[1], limit[0] / limit[1])'),
    ('12 patterns that are not counted are in the intensity', "if pattern['counted'] == 1]", ']'),
    ('12 the conditions that hold count only when the pattern holds', "holding.append(of_conditions.count('holds'))", "holding.append(of_conditions.count('holds') * (states[-1] == [1, KNOWN]))"),
    ('12 the last unknown condition gives the reason', '[M, reasons[0]] if reasons', '[M, reasons[-1]] if reasons'),
    ('12 a pattern without a condition is accepted', "(1, 20)) for pattern", "(0, 20)) for pattern"),
    ('12 the reason 0 of an absent list is accepted', 'outside(reason, (1, 5)) for', 'outside(reason, (0, 5)) for'),
    ('12 -1,000,000,000,000 as a fraction is a missing value', 'or (value != M and is_wrong_fraction(value))', 'or (value != M and (is_wrong_fraction(value) or Fraction(*value) == -10**12))'),
    ('12 at least 50 ha of lost trees', "(9, '>', 50 * hectare, 1)", "(9, '≥', 50 * hectare, 1)"),
    ('13 *Size* before *Argument*', '    for name, holds in reasons:', "    for name, holds in sorted(reasons, key=lambda r: r[0] != 'Size'):"),
    ('13 *Range* before *Size*', '    for name, holds in reasons:', "    for name, holds in sorted(reasons, key=lambda r: ('Argument', 'Range', 'Size').index(r[0])):"),
]


def load(changes):
    """The program as a module, with changes of its text, and a fresh copy of the made-up inputs."""
    for name in ('rule_1', 'made_up_1'):
        module = sys.modules[name] = types.ModuleType(name)
        module.__file__ = str(HERE / f'{name}.py')
        text = TEXT[name]
        for old, new in changes if name == 'rule_1' else ():
            assert text.count(old) == 1, f'{text.count(old)} times: {old}'
            text = text.replace(old, new)
        exec(compile(text, name, 'exec'), module.__dict__)
    return sys.modules['made_up_1'], sys.modules['rule_1'].Refused


class TooLong(Exception):
    pass


def stop(_signal, _frame):
    raise TooLong


@contextlib.contextmanager
def at_most(seconds):
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def differing_examples():
    said = io.StringIO()
    with contextlib.redirect_stdout(said):
        try:
            with at_most(5):
                exec(compile(TEXT['examples_1'], 'examples_1', 'exec'), {'__name__': 'examples_1'})
        except SystemExit:
            pass
        except Exception as e:
            print('DIFFERS stopped', type(e).__name__)
    return [len(re.findall(which, said.getvalue(), re.M)) for which in ('^DIFFERS', '^DIFFERS  example')]


def main():
    signal.signal(signal.SIGALRM, stop)
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
    good = [(kind, case, repr(got)) for kind, case, got in load([])[0].cases(1, count)]
    assert differing_examples() == [0, 0]
    print(' examples   worked  made up  mistake')
    seen = [0, 0, 0]
    for name, old, new in BREAKS:
        made_up, refused = load([(old, new)])
        answers = {kind: answer for kind, _, answer, _, _ in made_up.KINDS}
        others = 0
        for kind, case, expected in good:
            if name.split()[0] not in ('1', '2', '13', kind.split()[0]):
                continue
            case = copy.deepcopy(case)
            try:
                with at_most(0.25):
                    got = answers[kind](**case)
            except refused as e:
                got = {'refused': e.reason}
            except Exception as e:
                got = type(e).__name__
            others += repr(got) != expected
        row = [*differing_examples(), others]
        seen = [n + (v > 0) for n, v in zip(seen, row)]
        print(''.join(f'{v:9}' for v in row) + f'  {name}' + ('' if row[0] and row[2] else '   NOT SEEN BY BOTH'), flush=True)
    print(f'{len(BREAKS)} mistakes. Seen by the examples: {seen[0]}, by the worked examples alone: {seen[1]}, by the made-up inputs: {seen[2]}')


if __name__ == '__main__':
    main()
