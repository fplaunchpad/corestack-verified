"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The words without an effect have to be those that are
listed: there are none."""
import pathlib, random, subprocess, sys, tempfile
R = random.Random(2)
# Five years and six months, with a reference of all years, with one of a part of them, and with another scale and a low limit.
BASES = [' '.join(map(str, [2001, since, until, 4, a, b, far, *(R.randint(-60, 60) for _ in range(66))])) for since, until, a, b, far in ((2001, 2006, 100, 1, 800), (2001, 2005, 100, 1, 90), (2002, 2006, 7, 3, 9))]
def changed(base):
    for i, v in enumerate(base):
        n = int(v)
        for w in dict.fromkeys(map(str, [n + 1, n - 1, n + 4, n - 4, *range(-3, 12), 30, 100, 200, 1000, 2003, 2004, 9000, 10 ** 6, 10 ** 9, -100, -10 ** 6, 'M'])):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    quiet, seen = set(), set(); numbers = 0
    with tempfile.TemporaryDirectory(prefix='spei-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
        for base in BASES:
            base = base.split(); every = list(changed(base)); a.write_text(''.join(' '.join(l) + '\n' for l in [base, *(l for _, l in every)])); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]; numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every): sys.exit(first[:80])
            # Some word may be quiet in one of the questions, as a year at the end of a reference is, and in no question are the months.
            moved = {i for (i, _), r in zip(every, rest) if r != first and r.split()[0] == '0'}; quiet |= {i for i in range(7, len(base))} - moved; seen |= moved
    quiet |= set(range(7)) - seen
    print(f'effects: {numbers} words of {len(BASES)} questions changed alone, {len(quiet)} without an effect' + (f': {sorted(quiet)}' if quiet else '')); return quiet
if __name__ == '__main__': sys.exit(bool(check(sys.argv[1])))
