"""Mistakes planted in copies of rule_1.py and rule_2.py, one at a time, and which test sees each.

    breaks.py [COUNT]

The copies are only in memory. `examples`: how many checks of examples.py differ. `made up`:
how many of the made-up inputs (COUNT of each kind, seed 1, usually 60) get another answer than from
the program without the mistake.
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
    ('1.2 a gap of exactly 2 t stays open', 'rule_1', 'if low > reached:', 'if low >= reached > py - t:'),
    ('1.2 the crossings of the slanted lines are forgotten', 'rule_1', '            if a != c:', '            if False:'),
    ('1.2 squares with a side of t', 'rule_1', 'some_free_square(point, watersheds, t):\n            answer', 'some_free_square(point, watersheds, Fraction(t, 2)):\n            answer'),
    ('1.2 the edge of a hole is no land', 'rule_1', 'for shed in watersheds for part in shed for ring in part\n           for edge', 'for shed in watersheds for part in shed for ring in part[:1]\n           for edge'),
    ('1.2 a ray counts an edge with both ends', 'rule_1', 'if (y1 > y) == (y2 > y):', 'if not min(y1, y2) <= y <= max(y1, y2) or y1 == y2:'),
    ('1.2 only the outer ring', 'rule_1', 'is_in_ring(point, ring) for ring in part)', 'is_in_ring(point, ring) for ring in part[:1])'),
    ('1.3 a missing time comes first', 'rule_1', 'return (1, 0) if v == M', 'return (-1, 0) if v == M'),
    ('1.3 the last of equal records', 'rule_1', 'larger_first(area), i\n', 'larger_first(area), -i\n'),
    ('1.3 records outside are counted as left out', 'rule_1', 'sum(records[i][0] == 0 for i in left)', 'sum(r[0] == 0 for r in records)'),
    ('1.4 the later of equal years', 'rule_1', 'return years[0], most', 'return years[-1], most'),
    ('1.4 the shift the wrong way', 'rule_1', 'JULY[year] * DAY - shift', 'JULY[year] * DAY + shift'),
    ('1.4 the year in which it begins', 'rule_1', 'years = [y for y in overlaps if overlaps[y] == most]', 'years = [y for y in overlaps if overlaps[y] > 0]'),
    ('1.5 the length in place of the overlap', 'rule_1', 'order = -overlap, larger_first(s1)', 'order = start - end, larger_first(s1)'),
    ('1.5 the later start', 'rule_1', 'larger_first(s1), start, place\n            else', 'larger_first(s1), -start, place\n            else'),
    ('1.5 the last day is the one before', 'rule_1', 'DAY for time in chosen[1:3]', 'DAY for time in (chosen[1], chosen[2] - 1)'),
    ('1.5 unusable predictions are not looked at', 'rule_1', 'for p in predictions for s in p[6:9])', 'for p in predictions if p[0] and p[3] and p[2] > p[1] for s in p[6:9])'),
    ('1.6 a window that ends on the last day is left out', 'rule_1', 'while s + 364 <= last', 'while s + 364 < last'),
    ('1.6 the crop year in place of the calendar year', 'rule_1', 'date_of(s).year)', 'date_of(s - 181).year)'),
    ('1.6 the next window begins a day later', 'rule_1', '        s += 364\n', '        s += 365\n'),
    ('2.1 a half goes to the even number', 'rule_2', 'return floor(exact + HALF)', 'return round(exact)'),
    ('2.2 -9999 mm is a value', 'rule_2', 'v > MARK if', 'v >= MARK if'),
    ('2.2 missing bands are filled from later maps', 'rule_2', 'good = [k for k in range(K) if any(there(maps[k][other][p]) for other in range(B))]', 'good = [k for k in range(K) if there(maps[k][b][p])]'),
    ('2.3 the months from January', 'rule_2', 'MONTHS = [7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6]', 'MONTHS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]'),
    ('2.3 the leap year of the first half', 'rule_2', 'monthrange(year if place <= 6 else year + 1', 'monthrange(year if place <= 6 else year'),
    ('2.3 always 365 days', 'rule_2', 'Fraction(S * sum(days), T)', 'Fraction(S * 365, T)'),
    ('2.4 a ratio of 1/2 is not dry', 'rule_2', 'ratio <= Fraction(1, 2)', 'ratio < Fraction(1, 2)'),
    ('2.4 the season with November', 'rule_2', 'for m in mai[:4]', 'for m in mai[:5]'),
    ('2.4 a ratio of 1 counts as above', 'rule_2', 'above += ratio > 1', 'above += ratio >= 1'),
    ('2.4 the year is not cut', 'rule_2', 'min(q, 1), 1)', 'q, 1)'),
    ('2.5 the intensity of the dry months only', 'rule_2', 'Fraction(sum(v for v, _ in months), len(months)) for', 'Fraction(sum(v for v, c in months if c), max(1, sum(c > 0 for _, c in months))) for'),
    ('2.5 each year is rounded first', 'rule_2', 'means = [Fraction(sum(v for v, _ in months), len(months))', 'means = [R(sum(v for v, _ in months), len(months))'),
    ('2.5 all months in one mean', 'rule_2', "R(sum(means), D))", 'R(sum(v for m in chosen for v, _ in m), sum(map(len, chosen))))'),
    ('2.5 N counts all years', 'rule_2', "return figures(len(counted), [months for months in counted if is_dry", "return figures(len(years), [months for months in counted if is_dry"),
    ('2.6 the milder of equal classes', 'rule_2', 'return max(among)', 'return min(among)'),
    ('2.5 a year needs one month more than `need`', 'rule_2', 'len(months) >= need', 'len(months) > need'),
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
    return len(re.findall('^DIFFERS', said.getvalue(), re.M))


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    good = [(kind, case, repr(got)) for kind, case, got in load([])[0].cases(1, count)]
    assert differing_examples() == 0
    print(' examples  made up  mistake')
    unseen = 0
    for name, where, old, new in BREAKS:
        made_up, refused = load([(where, old, new)])
        answers = {kind: answer for kind, _, answer, _, _ in made_up.KINDS}
        others = 0
        for kind, case, expected in good:
            try:
                got = answers[kind](**case)
            except refused as e:
                got = {'refused': str(e)}
            except Exception as e:
                got = type(e).__name__
            others += repr(got) != expected
        examples = differing_examples()
        unseen += not examples or not others
        print(f'{examples:9}{others:9}  {name}')
    print(f'{len(BREAKS)} mistakes, {unseen} of them not seen by both tests')


if __name__ == '__main__':
    main()
