"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the kind of a question and for a
count (places in COUNTS) no other value makes a question, so these have only to change the line. QUIET says which other numbers do not show, and
why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
W = lambda w, j: 8 + 5 * w + j   # number j of window w, both from 0
CALM = (0, 0, -1_000_000, -1, -1); BAD = (1, 0, 0, 1000, 1000)
def season(windows, onset=19, crop=1, sown=80, usual=100, least=2, top=3, calm=CALM): return [5, onset, crop, sown, usual, least, top, 22, *(v for i in range(22) for v in windows.get(i, calm))]
EARLY = 'before the onset'; NONE = 'the window has no trigger, so its indices are not looked at'; OFF = 'nothing is given without an onset'; NO_CROP = 'without cropland only the weeks in the season are given'
MARK = 'a value is there, so what stands for none is not looked at'; FULL = 'every class has a week, so what stands for none is not looked at'; YEAR = 'no drought year, so no causes are given'; ANY = 'the season is not known'; KEPT = 'only whether the window counts matters without causes, and it has another trigger'; TWO = 'only class 2 or higher matters without causes, and the two other levels give that'
ONE = 'no list has more than one cause, and top is at least 1'
two = {3: BAD, 9: (0, 1, -2000, 5000, 6000), 15: (1, 0, 0, 9000, 9000)}
IDLE = 'no window counts, so no level is looked at'; AREA = 'the other area is missing, so the level is normal'
calm_places = lambda ws: {W(w, j): NONE for w in ws for j in (3, 4)}
BASES = {
 'weeks': ([1, 22, 1, 0, 25, *[0, 1, 2, 3, 1] * 5], {3: FULL, 5: EARLY, 6: EARLY, 7: EARLY}),
 'weeks, a class without a week': ([1, 19, 1, 0, 25, *[0, 1, 2, 1, 1] * 5], {}),
 'weeks without cropland': ([1, 22, 0, 0, 25, *[0, 1, 2, 3, 1] * 5], {3: NO_CROP, **{i: NO_CROP for i in range(5, 30)}}),
 'weeks without an onset': ([1, -1, 1, 0, 25, *[0, 1, 2, 3, 1] * 5], {2: OFF, 3: OFF, **{i: OFF for i in range(5, 30)}}),
 'VCI': ([2, 1, 0, 0, 4, 4000, 6000, 9000, 1000], {3: MARK}), 'MAI': ([2, 2, 0, 0, 4, 5000, 2500, 6000, 9000], {3: MARK}), 'SPI': ([2, 3, 0, 0, 3, 1500, 0, 1], {2: 'SPI has the same classes for both', 3: MARK}),
 'no value': ([2, 1, 0, 0, 2, -1, -1], {2: 'no value is there, so no limit is looked at'}),
 'marks': ([3, 4, 1, 0, 1, 1], {}), 'percent': ([4, 1, 100, 3], {}),
 'season': (season(two), calm_places([w for w in range(22) if w not in two])),
 'season, onset later': (season(two, onset=25, least=1), {**{W(w, j): EARLY for w in range(6) for j in range(5)}, **calm_places([w for w in range(6, 22) if w not in two]), 6: ONE}),
 'season without cropland': (season(two, crop=0), {i: ANY for i in (1, 3, 4, 5, 6, *range(8, 118))}), 'season without an onset': (season(two, onset=-1), {i: ANY for i in (2, 3, 4, 5, 6, *range(8, 118))}),
 'no drought year': (season({3: (1, 0, 0, 9000, 1000), 12: (1, 0, 0, 1000, 9000)}, least=20, calm=(0, 0, -1_000_000, 1000, 1000)),
   {6: YEAR, W(3, 1): KEPT, W(3, 2): KEPT, W(12, 1): KEPT, W(12, 2): KEPT, W(3, 3): TWO, W(12, 4): TWO, **calm_places([w for w in range(22) if w not in (3, 12)])}),
 'no window counts, least 0': (season({}, least=0), {3: IDLE, 4: IDLE, 6: ONE, **calm_places(range(22))}), 'usual area missing': (season(two, usual=-1), {3: AREA, **calm_places([w for w in range(22) if w not in two])}),
 'area sown missing': (season(two, sown=-1), {4: AREA, **calm_places([w for w in range(22) if w not in two])}),
 'text': ([6, 2, 1, 0, 1, 0, 1, 2], {}),
}
COUNTS = {1: (0, 4), 2: (0, 4), 3: (0, 1), 4: (0, 1), 5: (0, 7), 6: (0,)}
OTHERS = [0, 1, 2, 3, -1, 5, 19, 20, 21, 24, 25, 26, 30, 43, 74, 85, 100, 1000, 3999, 4000, 4500, 6000, 7000, 9000, -999, -1501, -5000, -1_000_000, 10 ** 6, 10 ** 17]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='dry-weeks-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        for name, (base, quiet) in BASES.items():
            every = [(-1, base), *changed(base)]; a.write_text(''.join(' '.join(map(str, l)) + '\n' for _, l in every)); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]; numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in COUNTS[base[0]] else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
    print(f'effects: {numbers} numbers of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
