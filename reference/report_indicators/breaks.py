"""Plants mistakes in copies of rule_1.py and rule_2.py, one at a time, and shows which test
sees each. The copies are in memory only.

    breaks.py [SEED] [COUNT]

For each mistake: how many checks of examples.py differ, how many of them are worked examples of
the words, and how many of the made-up cases get another answer. MISTAKES are wrong by the words.
READINGS are other ways to read a sentence that README.md lists: there the counts show how much
hangs on the doubt.
"""
import contextlib
import io
import sys
import types
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
SOURCES = {name: (HERE / f'{name}.py').read_text() for name in ('rule_1', 'rule_2')}

# section, what is wrong, the file, the text, the text in its place
MISTAKES = [
    ('1.1', 'a half below 0 goes down', 'rule_1', 'return floor(exact + Fraction(1, 2))',
     'return floor(exact + Fraction(1, 2)) if exact >= 0 else -floor(-exact + Fraction(1, 2))'),
    ('1.1', 'a half goes to the even number', 'rule_1', 'return floor(exact + Fraction(1, 2))', 'return round(exact)'),
    ('1.2', 'the first of several lines is taken', 'rule_1', 'if any(v != values[0] for v in values):', 'if False:'),
    ('1.2', 'a blank does not differ from a known value', 'rule_1',
     'values = [line[field] for line in lines[key]]',
     'values = [line[field] for line in lines[key] if line[field] != M] or [M]'),
    ('1.2', 'strict gives the reason of the first place', 'rule_1', 'return M, first_missing(places), k, n', 'return M, places[0][1], k, n'),
    ('1.2', 'n is the number of known places', 'rule_1', 'k, n = len(known), len(places)', 'k, n = len(known), len(known)'),
    ('1.2', 'write without Clash', 'rule_1', "refuse_unless(mark is None or mark not in column, 'Clash')", 'pass'),
    ('1.3', 'the flag at exactly the limit', 'rule_1', 'return 1 if fb + fs > L and', 'return 1 if fb + fs >= L and'),
    ('1.3', '`less` without td', 'rule_1', "else [ds, td, ts]", "else [ds, ts]"),
    ('1.5', 'lower case for all letters', 'rule_1', "    letters = []\n    for sign in text:", "    letters = []\n    for sign in text.lower():"),
    ('1.6', 'divided by n', 'rule_1', 'len(known) * A[0])\n\n', 'n * A[0])\n\n'),
    ('1.6', 'a missing year before an area of 0', 'rule_1', 'mean = M, A[1] or NO_ANSWER, k, n',
     'mean = M, A[1] or (first_missing(years) if gaps == "strict" else 0) or NO_ANSWER, k, n'),
    ('1.7', 'the watershed itself is counted', 'rule_1', 'count = len(set(entries) - {w}), KNOWN', 'count = len(set(entries)), KNOWN'),
    ('1.7', 'no line is no fire', 'rule_1', 'if quiet == 1 and burnt[1] == BLANK:', 'if quiet == 1 and burnt[1] in (BLANK, NO_LINE):'),
    ('1.8', '`below` counts the limit', 'rule_1', 'else value < t))', 'else value <= t))'),
    ('1.8', 'the area from the rounded percent', 'rule_1', 'R(x * v[11], 100)', 'R(R(100 * x, 1) * v[11], 10_000)'),
    ('1.9', 'the share from the rounded mean', 'rule_1', 'R(10_000 * k * area, X))',
     'R(10_000 * area, mean[0]) if mean[0] else 0)'),
    ('1.11', 'the earliest known year', 'rule_1', 'taken = max(able)', 'taken = min(able)'),
    ('1.11', '`latest` takes later years', 'rule_1', 'y <= e)]', 'True)]'),
    ('1.12', 'a missing label is not counted', 'rule_1', 'if v not in (0, 1, 2, 3)))', 'if v not in (0, 1, 2, 3, M)))'),
    ('1.13', 'a size before an argument', 'rule_1', "    refuse_unless(whole(W, None, None) and whole(w, 1, W), 'Argument')",
     "    check_W(W)\n    refuse_unless(whole(w, 1, W), 'Argument')"),
    ('1.13', 'only lines of the tehsil are checked', 'rule_1',
     "        refuse_unless(whole(key, 1, None), 'Range')\n",
     "        refuse_unless(whole(key, 1, None), 'Range')\n        if key > 5:\n            continue\n"),
    ('2.3', 'a village twice counts twice', 'rule_2', '        elif v in asked:', '        elif False:'),
    ('2.3', '`first` takes the smallest number', 'rule_2', 'of_village(asked[0])', 'of_village(min(asked))'),
    ('2.3', 'a blank distance is skipped', 'rule_2', "figure([cell(distances, v, i) for i in (1, 2, 3)],\n"
     "                                 lambda a, b, c: extreme(a, b, c))",
     "figure([c for c in [cell(distances, v, i) for i in (1, 2, 3)] if c[1] != 4] or [(M, 4)],\n"
     "                                 lambda *known: extreme(known))"),
    ('2.4', 'blank lines only give 0', 'rule_2', 'if layer is None or (layer and not full_lines):', 'if layer is None:'),
    ('2.4', 'an empty layer is absent', 'rule_2', 'if layer is None or (layer and not full_lines):', 'if not full_lines:'),
    ('2.5', 'relative height from the rounded mean', 'rule_2', 'return R(own[0] * D - B, D), KNOWN', 'return own[0] - R(B, D), KNOWN'),
    ('2.5', 'relief below 0', 'rule_2', 'return None if hi < lo else hi - lo', 'return hi - lo'),
    ('2.6', 'M is sorted first', 'rule_2', 'key=lambda line: (line[2] == M, line[2], line[1])', 'key=lambda line: (line[2], line[1])'),
    ('2.6', 'ours that are M are counted once', 'rule_2', 'sum(1 for v in ours if v < 1)', 'len({v for v in ours if v < 1})'),
    ('2.6', 'a GP of an added village brings in more', 'rule_2',
     "    without = mine", "    our_gps |= {gp for v, gp in pairs if v in {a for a, _ in added}}\n"
     "    added = {(v, gp) for v, gp in pairs if v not in mine and gp in our_gps}\n    without = mine")]

READINGS = [
    ('1.6', 'cropped share: an area of 0 before a missing C', 'rule_1', "'cropped share': figure([A, cell(cropped, w, 1)],",
     "'cropped share': (M, NO_ANSWER) if A == (0, 0) else figure([A, cell(cropped, w, 1)],"),
    ('1.8', 'area: falling values before a missing C', 'rule_1', "'area': figure(values + [C],",
     "'area': (M, NO_ANSWER) if first_missing(values) == 0 and share(*[v for v, _ in values]) is None else figure(values + [C],"),
    ('1.7', 'numbers below 1 are no watersheds', 'rule_1', 'count = len(set(entries) - {w}), KNOWN',
     'count = len({v for v in entries if v >= 1} - {w}), KNOWN'),
    ('1.7', 'numbers above W are no watersheds of the count', 'rule_1', 'count = len(set(entries) - {w}), KNOWN',
     'count = len({v for v in entries if v <= W} - {w}), KNOWN'),
    ('2.3', 'n with `first` is the length of the list as it is', 'rule_2', '1 if reason == KNOWN else 0, len(asked)',
     '1 if reason == KNOWN else 0, len(entries)'),
    ('2.4', 'only lines of the tehsil make a layer present', 'rule_2', 'if layer is None or (layer and not full_lines):',
     'if layer is None or (layer and not [line for line in full_lines if line[0] <= W]):')]


def load(changed=None, old=None, new=None):
    """rule_1 and rule_2 as fresh modules, one of them with a change."""
    for name, source in SOURCES.items():
        if name == changed:
            if source.count(old) != 1:
                raise SystemExit(f'the text is there {source.count(old)} times: {old}')
            source = source.replace(old, new)
        module = types.ModuleType(name)
        module.__file__ = str(HERE / f'{name}.py')
        sys.modules[name] = module
        exec(compile(source, f'{name}.py', 'exec'), module.__dict__)
    return sys.modules['rule_1'], sys.modules['rule_2']


def run_examples():
    """How many checks differ, how many of these are worked examples, and the first of them.
    A program that stops with an error is seen as well."""
    text = io.StringIO()
    try:
        with contextlib.redirect_stdout(text):
            exec(compile((HERE / 'examples.py').read_text(), 'examples.py', 'exec'), {'__name__': '__main__'})
    except SystemExit:
        pass
    except Exception as e:                # noqa: BLE001
        print(f'DIFFERS  own  stops with {type(e).__name__}', file=text)
    differ = [line for line in text.getvalue().splitlines() if line.startswith('DIFFERS')]
    worked = [line for line in differ if line.split()[1] == 'example']
    first = (worked or differ or ['  ' * 2])[0].split('  ')[2].split(': program')[0]
    return len(differ), len(worked), first


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    load()
    import made_up
    good = list(made_up.cases(seed, count))
    names = {kind: (answer.__module__, answer.__name__) for kind, _, answer, _, _ in made_up.KINDS}
    assert run_examples()[0] == 0

    def try_all(title, changes):
        print(f'{title}\n checks  worked  made-up')
        unseen = [0, 0, 0]
        for section, what, name, old, new in changes:
            modules = dict(zip(('rule_1', 'rule_2'), load(name, old, new)))
            differ, worked, first = run_examples()
            other = 0
            for kind, case, got in good:
                module, function = names[kind]
                try:
                    answer = getattr(modules[module], function)(**case)
                except modules['rule_1'].Refused as e:
                    answer = {'refused': str(e)}
                except Exception:         # noqa: BLE001
                    answer = 'stops'
                other += answer != got
            unseen = [n + (not v) for n, v in zip(unseen, (differ, worked, other))]
            print(f'{differ:7} {worked:7} {other:8}  {section} {what}' + (f'  [{first}]' if first else ''))
        print(f'Of {len(changes)}, not seen: {unseen[0]} by examples.py, {unseen[1]} by its worked examples '
              f'alone, {unseen[2]} by {len(good)} made-up cases\n')

    try_all('Mistakes', MISTAKES)
    try_all('Other readings', READINGS)


if __name__ == '__main__':
    main()
