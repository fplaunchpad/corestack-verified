"""Compares the program with reference/land_cover_years, which another author wrote from the rule alone.
usage: against_reference.py [SEED] [COUNT]
A pair of kinds that has no place in the table cannot be written to a line, so these cases are left out and counted.
A fraction can be written, and the line is then unread: this counts as a refusal. This is a test, not a proof."""
import pathlib, random, subprocess, sys
from collections import Counter
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / 'reference/land_cover_years'))
import made_up, years
RUN = here.parent / 'build/land_cover_years/run'
seed, count = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((1, 1), (2, 100_000)))
def histories(c): return [len(c['y']), *c['y'], len(c['crop']), *c['crop']]
def unused():
    """Values of the five maps that are no input for the year. They refuse nothing, also out of range."""
    return [r.choice([-1, 0, 1, 5, 9, 14, 255, 10**9]) for _ in range(5)]
def line(part, c):
    if part == 'C':
        if any(k not in years.KINDS for p in c['may'] for k in p): return None
        return [5, c['later'], c['same'], c['again'], *(int((a, b) in set(map(tuple, c['may']))) for a in years.KINDS for b in years.KINDS), *histories(c)]
    if part == 'B': return [4, c['third'], c['wet'], c['town'], *histories(c)]
    five = [c[k] for k in ('built', 'water', 'bare', 'plant')] if 'built' in c else None
    if part == 'A' and r.random() < .5: return [1, *five, c['crop'], c['usual']]
    if part == 'A': return [2, r.randint(2017, 2030), *unused(), *five, c['usual'], c['crop']]
    if part == 'A before 2017': return [2, r.randint(1985, 2016), *five, c['usual'], *unused(), c['crop']]
    return [3, *c['three'], c['crop']]
def flat(part, a):
    """The answer in the order of the runner: for C all classes, and then all statuses."""
    return [a] if isinstance(a, int) else [v for column in zip(*a) for v in column] if part == 'C' else list(a)
r = random.Random(seed); cases, seen = [], Counter()
for _ in range(count):
    part = r.choices(list(made_up.PARTS), [10, 10, 2, 1, 1])[0]; c = made_up.PARTS[part][0](r); l = line(part, c)
    if l is None: seen['no place in the table'] += 1; continue
    cases.append((part, c, l, made_up.answer(part, c)))
out = subprocess.run([RUN, 'lines'], input=''.join(' '.join(map(str, l)) + '\n' for _, _, l, _ in cases), capture_output=True, text=True, check=True).stdout.split('\n')[:-1]
assert len(out) == len(cases); wrong = Counter()
for (part, c, l, a), o in zip(cases, out):
    seen[part + (', refused' if a == 'refused' else ', answered')] += 1
    same = o in ('refused', 'unread') if a == 'refused' else o not in ('refused', 'unread') and list(map(int, o.split())) == flat(part, a)
    if not same:
        wrong[part] += 1
        if wrong[part] <= 3: print('DIFFERS', part, c, a, o)
print(f'seed {seed}: {sum(wrong.values())} differ', dict(wrong), dict(sorted(seen.items()))); sys.exit(bool(wrong))
