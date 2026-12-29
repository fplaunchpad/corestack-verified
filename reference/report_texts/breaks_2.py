"""Mistakes planted in copies of rule_2.py, one at a time, and which test sees each.

    breaks_2.py [COUNT]

The copies are only in memory. `examples`: how many checks of examples_2.py differ. `worked`: how
many of these are worked examples of the words. `made up`: how many of the made-up inputs (COUNT of
each kind, seed 1, usually 1200) get another answer than from the program without the mistake. Only
the kinds of the section with the mistake are tried, and all of them for sections 1, 2 and 16.
"""
import contextlib
import io
import re
import sys
import types
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEXT = {name: (HERE / f'{name}.py').read_text() for name in ('rule_2', 'examples_2', 'made_up_2')}

BREAKS = [
    ('1 a half goes to the even number', 'return q.numerator // q.denominator', 'return round(Fraction(a) / b)'),
    ('1 a half below 0 goes away from 0', 'return q.numerator // q.denominator', 'return q.numerator // q.denominator if a >= 0 else -((-a * 2 + b) // (2 * b))'),
    ('1 cleaning makes all letters small', "small = ''.join(chr(ord(c) + 32) if 'A' <= c <= 'Z' else c for c in text)", 'small = text.lower()'),
    ('1 cleaning takes any blank', "spaced.split(' ')", 'spaced.split()'),
    ('1 cleaning leaves the underscore', '(45, 95, 9, 10, 13)', '(45, 9, 10, 13)'),
    ('1 cleaning leaves the carriage return', '(45, 95, 9, 10, 13)', '(45, 95, 9, 10)'),
    ('1 cleaning takes a long dash', '(45, 95, 9, 10, 13)', '(45, 95, 9, 10, 13, 0x2013)'),
    ('1 cleaning leaves two spaces in a row', "' '.join(word for word in spaced.split(' ') if word)", "spaced.strip(' ')"),
    ('2 the first line counts when lines differ', 'if any(v != values[0] for v in values):', 'if False:'),
    ('2 a blank beside a known value is not looked at', 'values = [line[field] for line in lines.get(key, [])]',
     'values = [line[field] for line in lines.get(key, [])]\n    values = [v for v in values if v != M] or values'),
    ('2 two lines with one key always differ', 'if any(v != values[0] for v in values):', 'if len(values) > 1:'),
    ('2 lists are the same in any order', 'if any(v != values[0] for v in values):', 'if any(v != values[0] and (v == M or values[0] == M or type(v) is int or sorted(v) != sorted(values[0])) for v in values):'),
    ('2 no line is blank', 'return M, NO_LINE', 'return M, BLANK'),
    ('2 the reason of the last missing input', '(reason for _, reason in figures if reason)', '(reason for _, reason in reversed(figures) if reason)'),
    ('2 the smallest reason', 'return next((reason for _, reason in figures if reason), 0)', 'return min((reason for _, reason in figures if reason), default=0)'),
    ('2 an empty list with gaps is blank', 'return known, NO_ANSWER, k, n', 'return known, BLANK, k, n'),
    ('2 strict is skip', "if gaps == 'strict' and k < n:", 'if False:'),
    ('2 skip gives the reason of the last one', 'return known, figures[0][1], k, n', 'return known, figures[-1][1], k, n'),
    ('3 2100 is a leap year', ' and (year % 100 != 0 or year % 400 == 0)', ''),
    ('3 2000 is no leap year', '(year % 100 != 0 or year % 400 == 0)', 'year % 100 != 0'),
    ('3 the two signs of form a can differ', r'([0-9]{1,2})\2([0-9]{1,2})', r'([0-9]{1,2})[-/]([0-9]{1,2})'),
    ('3 what is behind the date is not looked at, form a', r'(?:[ T]|\Z)', ''),
    ('3 a T can follow form b', r"[0-9]{2})(?: |\Z)", r"[0-9]{2})(?:[ T]|\Z)"),
    ('3 a line end can follow', r"[0-9]{2})(?: |\Z)", r"[0-9]{2})(?: |$)"),
    ('3 digits of any script', r"re.compile(r'([0-9]{4})([-/])([0-9]{1,2})\2([0-9]{1,2})", r"re.compile(r'(\d{4})([-/])(\d{1,2})\2(\d{1,2})"),
    ('3 any blank at the ends goes', "stamp = stamp.strip(' ')", 'stamp = stamp.strip()'),
    ('3 months only as Jul', "name = found[2].lower()", "name = found[2].lower() if found[2].istitle() else ''"),
    ('3 day and month exchanged', 'day, year = int(found[1]), int(found[3])', 'day, year = int(found[1]), int(found[3])\n        if found[2].isdigit() and int(found[2]) > 12:\n            return year, 0'),
    ('3 two digits from 69 on are 1969', 'year += 2000', 'year += 2000 if year < 69 else 1900'),
    ('3 the year 2200 is out', 'if not 1900 <= year <= 2200 or not 1 <= month', 'if not 1900 <= year < 2200 or not 1 <= month'),
    ('3 a stamp of no form is blank', "note('3 no form fits')\n        return M, NO_NAME", "note('3 no form fits')\n        return M, BLANK"),
    ('3 day 0 is taken', 'not 1 <= day <= days_in(year, month):', 'not 0 <= day <= days_in(year, month):'),
    ('3 the kind is not cleaned', 'KINDS_OF_WORK.get(clean(kind), 0)', 'KINDS_OF_WORK.get(kind.lower(), 0)'),
    ('3 an unknown kind is 7', 'KINDS_OF_WORK.get(clean(kind), 0)', 'KINDS_OF_WORK.get(clean(kind), 7)'),
    ('4 rabi ends on 28 February', 'date(y + 1, 3, 1).toordinal() - 1)', 'date(y + 1, 2, 28).toordinal())'),
    ('4 a period without its last day', 'shared = min(end, first + length - 1) - max(start, first) + 1', 'shared = min(end, first + length - 2) - max(start, first) + 1'),
    ('4 each part is rounded', 'Fraction(value * shared, length), reason', 'R(value * shared, length), reason'),
    ('4 the sum is rounded down', "value = R(sum(known), 1, '4 a half in a sum')", 'value = sum(known) // 1'),
    ('4 `last` looks at all periods that touch the season', "if take == 'sum' and put == 'days':\n                    places.append((M if reason else Fraction(value * shared, length), reason))",
     "if put == 'days':\n                    places.append((M if reason else (Fraction(value * shared, length) if take == 'sum' else value), reason))"),
    ('4 `last` gives the first', 'value = known[-1]', 'value = known[0]'),
    ('4 `start` at the first day of a season is out', 'elif start <= first:', 'elif start < first:'),
    ('4 the days count periods without a value', '                if v != M:\n                    days += shared', '                days += shared'),
    ('4 the days depend on `put`', '                if v != M:\n                    days += shared', "                if v != M and (put == 'days' or start <= first):\n                    days += shared"),
    ('4 a season without a place is 0', '            if reason:\n                value = M\n            elif take', '            if n == 0:\n                value = reason = 0\n            elif reason:\n                value = M\n            elif take'),
    ('4 a period can begin on the last day', 'if first <= last:', 'if first < last:'),
    ('4 101 years are taken', 'to - from_ + 1 > 100', 'to - from_ > 100'),
    ('5 a share of exactly the limit passes', '(10_000 * a > la * p)', '(10_000 * a >= la * p)'),
    ('5 the second group has the limit of the first', '(10_000 * b > lb * p)', '(10_000 * b > la * p)'),
    ('5 a village in two rows counts twice', 'list(dict.fromkeys(numbers))', 'numbers'),
    ('5 villages by growing number', 'list(dict.fromkeys(numbers))', 'sorted(set(numbers))'),
    ('5 0 people is level 0', '(p == 0 or a + b > p)', '(a + b > p)'),
    ('5 more in the groups than in the village is taken', '(p == 0 or a + b > p)', 'p == 0'),
    ('5 all in the two groups is no answer', '(p == 0 or a + b > p)', '(p == 0 or a + b >= p)'),
    ('5 no answer comes before a missing input', 'if reason == 0 and (p == 0', 'if p == 0 or reason == 0 and (p == 0'),
    ('5 `one` wants exactly one', "marked = level == 2 or (need == 'one' and level == 1)", "marked = level == (2 if need == 'both' else 1)"),
    ('5 the others are all less the first group', 'p - a - b) if marked', 'p - a) if marked'),
    ('5 a row of 0 is a village', 'if v >= 1]', 'if v >= 0]'),
    ('6 the smallest mark', 'max(known)', 'min(known)'),
    ('6 a village twice in a list gives two places', 'for village in set(entries):', 'for village in entries:'),
    ('6 no mark is not marked', 'mark = cell(marks, watershed, 1)', 'mark = cell(marks, watershed, 1)\n        mark = (0, 0) if mark[1] == NO_LINE else mark'),
    ('6 watersheds above W', 'for watershed in range(1, W + 1):', 'for watershed in range(1, W + 2):'),
    ('6 `strict` lets a 1 stand', 'known, reason, k, n = with_gaps(places[village], gaps)', 'known, reason, k, n = with_gaps(places[village], gaps)\n        reason = 0 if 1 in known else reason'),
    ('6 a village asked for twice is taken', '                 or any(v == v // 1 and times > 1 for v, times in Counter(villages).items())),', '                 ),'),
    ('6 numbers below 1 in a list are refused', 'any(v != v // 1 for _, entries', 'any(v != v // 1 or v < 1 for _, entries'),
    ('6 a list that is empty is not known', '        if reason:\n            without += 1', '        if reason or not entries:\n            without += 1'),
    ('7 a share of exactly the limit passes', '34 * (r > l)', '34 * (r >= l)'),
    ('7 the weights of rabi and zaid are exchanged', '34 * (r > l) + 33 * (z > l)', '33 * (r > l) + 34 * (z > l)'),
    ('7 no trend fails', '33 * (t != -1)', '33 * (t == 1)'),
    ('7 the flag without the trend', 'int(r > l and z > l and t != -1)', 'int(r > l and z > l)'),
    ('7 a missing trend is no trend', 'first_missing([plain(r), plain(z), plain(t)])', 'first_missing([plain(r), plain(z)])'),
    ('8 exactly `low` is low', 'if v < low:', 'if v <= low:'),
    ('8 `top` has no effect', "or (top == 'in' and v == high)", 'or v == high'),
    ('8 with `low` = `high` and `in` it is low first', 'if v < low:', "if v < low or v == low == high:"),
    ('8 a wrong name leads to the number', "use == 'either' and figure[1] == BLANK", "use == 'either' and figure[1]"),
    ('8 `name` leads to the number too', "use == 'either' and figure[1] == BLANK", 'figure[1] == BLANK'),
    ('8 a number leads before a name', "        if use == 'number':", "        if use == 'number' or (use == 'either' and v != M):"),
    ('8 no data is a wrong name', "if text in ('', 'no data'):", "if text == '':"),
    ('8 na is blank', "if text in ('', 'no data'):", "if text in ('', 'no data', 'na'):"),
    ('8 a missing class has the score 33', '3: 33, M: M}', '3: 33, M: 33}'),
    ('9 both at the limit is far', 'if e > le and h > lh:', 'if e >= le and h >= lh:'),
    ('9 the limit is still near', 'elif e < le and h < lh:', 'elif e <= le and h <= lh:'),
    ('9 one that is far is enough', 'if e > le and h > lh:', 'if e > le or h > lh:'),
    ('9 one missing distance is far', 'reason = first_missing([plain(e), plain(h)])', 'reason = first_missing([plain(e), plain(h)]) if e == h == M else 0'),
    ('10 without a name comes first', "return (1, '') if", "return (-1, '') if"),
    ('10 no data is a name', "('', 'na', 'n/a', 'no data') else", "('', 'na', 'n/a') else"),
    ('10 n/a is a name', "('', 'na', 'n/a', 'no data') else", "('', 'na', 'no data') else"),
    ('10 the types are not looked at', 'names = [(name(settlement), name(kind))', "names = [(name(settlement), (1, ''))"),
    ('10 sorted by type first', 'order = sorted(set(names))', 'order = sorted(set(names), key=lambda pair: pair[::-1])'),
    ('10 sorted by halves of UTF-16', 'order = sorted(set(names))', "order = sorted(set(names), key=lambda pair: [(n, t.encode('utf-16-be')) for n, t in pair])"),
    ('10 longer names first', 'order = sorted(set(names))', "order = sorted(set(names), key=lambda pair: [(n, t + chr(0x10ffff)) for n, t in pair])"),
    ('10 the last record of a group', 'names.index(pair) + 1', 'len(names) - names[::-1].index(pair)'),
    ('10 numbers in the order of the input', 'order = sorted(set(names))', 'order = list(dict.fromkeys(names))'),
    ('11 equal shares from the last', '(-shares[i], i)', '(-shares[i], -i)'),
    ('11 missing shares first', '(-shares[i], i)', '(shares[i] != M, -shares[i], i)'),
    ('11 a missing share is 0', 'elif M in shares:', 'elif set(shares) == {M}:'),
    ('11 an empty list is blank', 'rest = [(M, NO_ANSWER)] * 3', 'rest = [(M, BLANK)] * 3'),
    ('11 a rest of exactly `least` is shown', 'int(left > least)', 'int(left >= least)'),
    ('11 over from the rounded percent', 'int(left < -least)', 'int(100 * R(left, 100) < -least)'),
    ('11 any rest below 0 is over', 'int(left < -least)', 'int(left < 0)'),
    ('11 the rest from the rounded percents', 'left = MILLION - sum(shares)', 'left = MILLION - sum(100 * R(v, 100) for v in shares)'),
    ('12 only the first line of a pattern', "        if kind == 1:\n            note('12 a stress in", "        if kind == 1 and number not in where:\n            note('12 a stress in"),
    ('12 a watershed twice counts twice', "times = Counter(w for those in where.values() for w in those)", 'times = Counter(w for number, kind, those in patterns if kind == 1 for w in those)'),
    ('12 the kind is not looked at', "        if kind == 1:\n            note('12 a stress in", "        if True:\n            note('12 a stress in"),
    ('12 the list of an opportunity counts for a stress', 'where.setdefault(number, set()).update(those)', 'where.setdefault(number, set()).update(w for n, _, them in patterns if n == number for w in them)'),
    ('12 a stress in no watershed does not count', '(len(where), 0)}', '(sum(map(bool, where.values())), 0)}'),
    ('12 no layer is 0', '    if patterns == ABSENT:\n', '    if patterns == ABSENT:\n        patterns = []\n    if patterns == ABSENT:\n'),
    ('12 a watershed above W is left out', 'any(outside(w, 1, W) for w in those)', 'any(outside(w, 1, max(W, w)) for w in those)'),
    ('13 one missing number makes it missing', '        if g >= 2:', '        if g >= 2 and m == 0:'),
    ('13 a missing number is 0', '        elif m > 0:', '        elif m == 4:'),
    ('13 nobody is single', '        elif g == 1:', '        elif g <= 1:'),
    ('13 a missing number is not there', 'M if v == M else int(v > 0)', 'int(v > 0)'),
    ('14 the factor of the code', 'R(390_625_000 * v, 158_080_329)', 'R(247_105 * v, 100_000)'),
    ('14 floating point', 'R(390_625_000 * v, 158_080_329)', 'int(v * 2.4710538146716536 + 0.5)'),
    ('14 the survey acre', 'R(390_625_000 * v, 158_080_329)', 'R(Fraction(v * 10_000 * 3937**2, 1200**2 * 43_560), 1)'),
    ('14 half a hundredth of a km² goes down', "R(v, 10_000, '14 a half in km²')", '(v + 4_999) // 10_000'),
    ('15 `approved` leaves out what is approved', "'approved': (2, 3),", "'approved': (3,),"),
    ('15 `later` without what was rejected', "'later': (2, 3, 4, 5)", "'later': (2, 3, 4)"),
    ('15 records that are out count', 'if s == side and out == 0)', 'if s == side)'),
    ('15 the sides are not looked at', 'if s == side and out == 0)', 'if out == 0)'),
    ('15 without a status is pending', 'times[1], submitted', 'times[1] + times[M], submitted'),
    ('16 Range before Size', "    if size():\n        raise Refused('Size')\n    if range_():\n        raise Refused('Range')", "    if range_():\n        raise Refused('Range')\n    if size():\n        raise Refused('Size')"),
    ('16 Size before Argument', "    if argument():\n        raise Refused('Argument')\n    if size():\n        raise Refused('Size')", "    if size():\n        raise Refused('Size')\n    if argument():\n        raise Refused('Argument')"),
    ('16 a value that is not whole is taken', 'return v != v // 1 or not', 'return not'),
    ('16 the largest value is out', 'not low <= v <= high', 'not low <= v < high'),
    ('16 the least value is out', 'not low <= v <= high', 'not low < v <= high'),
    ('16 a missing value is taken everywhere', 'return v != v // 1 or not', 'return v != M and v != v // 1 or v != M and not'),
    ('16 no missing value is taken', 'return v != M and outside(v, low, high)', 'return outside(v, low, high)'),
    ('16 texts of 1,001 characters are taken', 'MOST_TEXT = 1_000', 'MOST_TEXT = 1_001'),
    ('16 lines that are not used are not looked at', '(any(outside(line[0], 1, BILLION) or any(outside_or_known(v, 0, 10**8) for v in line[1:]) for line in lines_of(census))',
     '(any(outside(line[0], 1, BILLION) or any(outside_or_known(v, 0, 10**8) for v in line[1:]) for line in lines_of(census) if line[0] < 1 or line[0] in rows)'),
]


def load(old='', new=''):
    """The program as a module, with a change of its text, and a fresh copy of the made-up inputs."""
    text = TEXT['rule_2']
    if old:
        assert text.count(old) == 1, f'{text.count(old)} times: {old}'
    for name in ('rule_2', 'made_up_2'):
        module = sys.modules[name] = types.ModuleType(name)
        module.__file__ = str(HERE / f'{name}.py')
        exec(compile(text.replace(old, new) if old and name == 'rule_2' else TEXT[name], name, 'exec'), module.__dict__)
    return sys.modules['made_up_2'], sys.modules['rule_2'].Refused


def differing_examples():
    said = io.StringIO()
    with contextlib.redirect_stdout(said):
        try:
            exec(compile(TEXT['examples_2'], 'examples_2', 'exec'), {'__name__': 'examples_2'})
        except SystemExit:
            pass
        except Exception as e:
            print('DIFFERS stopped', type(e).__name__)
    return [len(re.findall(which, said.getvalue(), re.M)) for which in ('^DIFFERS', '^DIFFERS  example')]


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
    good = {}
    for kind, case, got in load()[0].cases(1, count):
        good.setdefault(kind, []).append((case, repr(got)))
    assert differing_examples() == [0, 0]
    print(' examples   worked  made up  mistake')
    seen = [0, 0, 0]
    for name, old, new in BREAKS:
        made_up, refused = load(old, new)
        others, section = 0, name.split()[0]
        for kind, _, answer, _ in made_up.KINDS:
            if section not in ('1', '2', '16', kind.split()[0]):
                continue
            for case, expected in good[kind]:
                try:
                    got = answer(**case)
                except refused as e:
                    got = {'refused': str(e)}
                except Exception as e:
                    got = type(e).__name__
                others += repr(got) != expected
        row = [*differing_examples(), others]
        seen = [n + (v > 0) for n, v in zip(seen, row)]
        print(''.join(f'{v:9}' for v in row) + f'  {name}' + ('' if row[0] and row[2] else '   NOT SEEN BY BOTH'), flush=True)
    print(f'{len(BREAKS)} mistakes. Seen by the examples: {seen[0]}, by the worked examples alone: {seen[1]}, by the made-up inputs: {seen[2]}')


if __name__ == '__main__':
    main()
