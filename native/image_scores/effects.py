"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions of a kind have one layout, and a word has an
effect when it has one in one of them, as each choice hides some others: with [clouds] = all no quality number shows. The words that say how the line is laid out
have to change the line that is given out in each of the questions. The words without an effect have to be those that are listed."""
import pathlib, subprocess, sys, tempfile
DAY = 'day 14 is outside all windows'
# The places that say how the lines are laid out, the quiet places, and the questions. They were found by chance, so that each word shows in one of them.
KINDS = {
 'rain': ({0, 8, 15, 18}, {k: DAY for k in (34, 35, 36)}, [
  '1 3 1 0 100 1 6 7 3 1 2 3 5 9 10 2 1 2 6 1 3 4 3 1 6 4 7 2 6 1 1 9 0 6 14 8 4',
  '1 3 1 0 100 1 6 7 3 1 2 3 5 9 10 2 1 2 6 1 6 9 3 1 6 4 7 2 6 1 1 9 0 12 14 8 4',
 ]),
 'cells': ({0, 10, 17, 20}, {k: DAY for k in (36, 37, 38)}, [
  '3 3 1 0 0 7 100 1 6 7 3 1 2 3 5 9 10 2 1 2 6 1 3 4 3 1 6 4 7 2 6 1 1 9 0 6 14 8 4',
  '3 3 0 0 0 7 100 1 6 7 3 1 2 3 5 9 10 2 1 2 6 1 3 8 3 1 6 4 7 2 6 1 1 9 0 8 14 8 4',
 ]),
 'greenness, days': ({0, 1, 17, 24, 31}, {}, [
  '2 1 4 1 -5 30 1 2 1 0 2 1 1 0 0 7 1 3 6 14 16 24 27 35 6 3 9 16 20 27 30 2 1 22 M 13 1 40 10 3 0 30 M M 1 5 -3 34 1 3 20 23 0 30 16 7 0 2 21 -3 3 0 3 27 -3 M 5 -3 -3 1 28 28 21 3 5 -3 3 0 -3 16 40 4',
  '2 1 4 0 -5 30 0 0 1 1 2 0 0 0 0 30 1 3 6 14 16 24 27 35 6 3 9 16 20 27 30 2 5 39 22 M 4 -3 13 M 0 18 3 12 0 7 3 32 0 5 29 -3 4 27 M 1 4 2 25 17 11 1 11 13 29 1 36 2 16 1 15 -3 1 0 40 12 2 1 38 11 2 3',
  '2 1 5 0 -5 30 1 1 0 0 1 1 1 0 0 30 1 3 6 14 16 24 27 35 6 3 9 16 20 27 30 2 2 11 -3 -3 0 38 -3 35 0 3 28 3 0 29 3 10 M 36 21 M 0 -3 10 2 0 5 27 3 20 1 15 3 -3 1 32 3 M 0 6 5 3 1 1 26 19 M 32 3 24 1',
  '2 1 5 1 -5 30 0 1 1 1 1 1 1 1 0 7 1 3 6 14 16 24 27 35 6 3 9 16 20 27 30 2 1 21 23 M 3 M 5 24 M 35 40 35 1 10 -3 M 4 9 2 -3 3 37 7 29 1 5 12 -3 M 0 25 4 3 0 M 36 M 1 15 M M 3 34 3 M 0 27 19 24 0',
 ]),
 'greenness, start': ({0, 1, 16, 23, 30}, {}, [
  '2 0 0 -5 30 0 0 1 0 3 0 0 0 1 7 1 3 1 8 12 20 24 29 6 1 6 14 18 24 28 2 4 32 23 19 0 M 12 3 0 19 M M 4 13 20 -3 0 27 21 10 3 M 14 24 0 3 3 9 18 0 13 12 3 3 9 13 17 4 M 2 3 1 -3 14 11 1 -3 35 -3 0',
  '2 0 1 -5 30 0 0 1 1 1 1 0 0 1 7 1 3 1 8 12 20 24 29 6 1 6 14 18 24 28 2 3 22 21 -3 3 24 12 17 M 13 14 12 0 1 -3 35 0 M 5 5 1 -3 -3 28 M 4 -3 28 3 M 3 M 3 M 16 16 -3 4 -3 16 3 0 8 11 11 M 14 6 26 0',
  '2 0 1 -5 30 0 2 1 1 1 0 1 0 1 7 1 3 1 8 12 20 24 29 6 1 6 14 18 24 28 2 1 3 M 3 0 M 6 2 4 12 33 13 4 -3 31 M 0 2 -3 -3 0 3 21 -3 4 3 3 10 -3 M 11 19 -3 M 1 1 31 3 M 19 3 4 15 3 36 0 3 24 17 0',
  '2 0 1 -5 30 1 0 1 0 1 0 0 0 0 30 1 3 1 8 12 20 24 29 6 1 6 14 18 24 28 2 1 5 18 39 4 2 1 2 3 1 3 -3 4 9 -3 38 0 23 38 11 1 29 M 38 4 5 31 3 9 3 -3 32 -3 0 M 10 2 0 18 4 17 M 3 -3 14 M 31 3 5 0',
 ]),
}
def changed(base):
    for i, v in enumerate(base):
        n = int(v) if v != 'M' else 0
        for w in dict.fromkeys(map(str, [n + 1, n - 1, n + 4, n - 4, *range(-3, 12), 14, 16, 17, 18, 20, 30, 60, 100, 200, 1000, 65_535, 10 ** 6, 10 ** 8, -100, -1000, -10 ** 6, 'M'])):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='scores-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = count = 0
        def answers(lines): a.write_text(''.join(' '.join(l) + '\n' for l in lines)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_text().split('\n')[:-1]
        for name, (layout, quiet, bases) in KINDS.items():
            other = set(); size = len(bases[0].split())
            for base in bases:
                base = base.split(); every = list(changed(base)); first, *rest = answers([base, *(l for _, l in every)]); numbers += len(base); count += 1
                if first.split()[0] != '0' or len(rest) != len(every) or len(base) != size: sys.exit(f'{name}: {first}')
                other |= {i for (i, _), r in zip(every, rest) if r != first and r.split()[0] == '0'} - layout; still = layout - {i for (i, _), r in zip(every, rest) if r != first}
                if still: bad += 1; print(f'{name}: the layout does not change the line: {sorted(still)}')
            got = set(range(size)) - layout - other
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
    print(f'effects: {numbers} words of {count} questions changed alone, {bad} kinds not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
