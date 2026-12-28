#!/usr/bin/env python3
"""Changes one number of the input and nothing else, each number to each other one that may stand there, and looks for an effect: effects.py PROGRAM [MAPS]

A proof cannot show that an input was left out of every statement. This test does: it says for each change whether the output has to differ,
and an input that has no effect where it should have one is WRONG. What has no effect is listed at the end, by its reason. All results are also
compared with [model], a slow program for small maps by the same author, so this finds slips and no wrong reading of the rule."""
import collections, math, pathlib, random, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from files import *
PROGRAM = sys.argv[1]; MANY = int(sys.argv[2]) if len(sys.argv) > 2 else 300
folder = tempfile.TemporaryDirectory(); bad = runs = 0; quiet = collections.Counter()
def wrong(*said):
    global bad
    bad += 1; print('WRONG', *(str(s)[:300] for s in said)) if bad < 20 else None
def rounded(a, b): return (2 * a + b) // (2 * b)

def model(f):
    """The page and the two maps of an accepted file [f]: h, w, the arguments and the maps."""
    h, w, period, hectares, whole = (f[k] for k in ('h', 'w', 'period', 'hectares', 'whole')); g = math.isqrt(10_000 * hectares) // 25
    loss = f['early' if period == 1 else 'late']; near = lambda i: (2 * i + 1 + g) // (2 * g); cell = [(near(p // w), near(p % w)) for p in range(h * w)]
    size = collections.Counter(c for p, c in enumerate(cell) if f['inside'][p] == 1); top = max(size.values(), default=0)
    kept = sorted(c for c in size if (1000 * size[c] > 999 * top if whole == 0 else size[c] == g * g)); number = {c: i + 1 for i, c in enumerate(kept)}
    known = [loss[p] >= 0 and f['density'][p] >= 0 for p in range(h * w)]
    lines = [f'side {g}', f'found {len(size)}', f'kept {len(kept)}'] + [f'cell {number[c]} {c[0]} {c[1]} {size[c]}' for c in kept]
    for c in kept:
        mine = [p for p in range(h * w) if cell[p] == c and f['inside'][p] == 1 and known[p]]; actual = P * sum(loss[p] for p in mine); expected = sum(f['density'][p] for p in mine)
        lines.append(f'residual {number[c]} {len(mine)} {actual} {expected} {expected - actual}')
    able = [p for p in range(h * w) if f['inside'][p] == 1 and f['start'][p] == 1]; mine = [p for p in able if known[p]]
    e, o, d = P * len(mine), P * sum(loss[p] for p in mine), sum(f['density'][p] for p in mine)
    share = lambda a, b: rounded(10**6 * a, b) if b else M
    lines += [f'unjudged {len(able) - len(mine)}', f'eligible {e}', f'observed {o}', f'predicted {d}', f'difference {d - o}', f'error {share(d - o, o)}', f'observed_share {share(o, e)}', f'predicted_share {share(d, e)}']
    numbers = [number.get(cell[p], 0) if f['inside'][p] == 1 else 0 for p in range(h * w)]
    codes = [3 if l == 1 else -1 if l == -1 else 2 if y == 1 else -1 if y == -1 else x for x, y, l in zip(f['first'], f['early'], f['late'])]
    return '\n'.join(lines) + '\n', numbers, codes
def run(f):
    """The result of the program, which has to be that of the model."""
    global runs
    runs += 1; r = ran(PROGRAM, packed(f['h'], f['w'], f, f['period'], f['hectares'], f['whole']), folder.name); got = r.page, r.numbers, r.codes; want = model(f)
    if got != want: wrong('model', got, want, f)
    return got

def made(random, h, w):
    pick = lambda *values: [random.choice(values) for _ in range(h * w)]
    dull = random.random() < .3
    return dict(h=h, w=w, period=random.choice((1, 2)), hectares=random.choice((1, 1, 1, 2, 3)), whole=random.choice((0, 1)), inside=[1] * (h * w) if dull else pick(0, *[1] * random.choice((1, 3, 30))), first=pick(-1, 0, 1), start=pick(-1, 0, 1, 1),
                early=pick(-1, 0, 0, 1), late=pick(-1, 0, 0, 1), density=pick(-2, -1, 0, 1, 7, P // 2, P - 1, P))

def part(f, p, kept):
    """All that the pixel [p] adds to the output, when the cells that are kept do not change."""
    loss = f['early' if f['period'] == 1 else 'late'][p]; known = loss >= 0 and f['density'][p] >= 0; add = (known, loss if known else 0, f['density'][p] if known else 0)
    l, y = f['late'][p], f['early'][p]; code = 3 if l == 1 else -1 if l == -1 else 2 if y == 1 else -1 if y == -1 else f['first'][p]
    return code, add if kept and f['inside'][p] == 1 else None, add if f['inside'][p] == 1 and f['start'][p] == 1 else None
VALUES = {'inside': (0, 1), 'density': (-2, -1, 0, 1, 8, P // 2 + 1, P)}
def why_none(f, m, p, v, kept):
    """Why the rule wants no effect, for the README."""
    loss = 'early' if f['period'] == 1 else 'late'
    if m == 'inside': return 'inside: the cell is not kept with either, and the start is no forest'
    if m == 'first': return 'first: a loss, or one that is not known, stands before it'
    if m == 'start': return 'start: outside' if f['inside'][p] == 0 else 'start: 0 is the same as -1'
    if m == 'density':
        if f['inside'][p] == 0: return 'density: outside'
        if f[m][p] < 0 and v < 0: return 'density: -1 is the same as -2'
        if f[loss][p] < 0: return 'density: the loss is not known'
        return 'density: the cell is not kept, and the start is no forest'
    if m == loss: return f'the loss that is judged: the same code, and it counts nowhere or the density is not known'
    return f'the other loss: the same code' 

def one_by_one(f):
    base = run(f); n = f['h'] * f['w']
    for m in MAPS:
        for p in range(n):
            for v in VALUES.get(m, (-1, 0, 1)):
                if v == f[m][p]: continue
                g = {**f, m: f[m][:p] + [v] + f[m][p + 1:]}; got = run(g); differs = got != base
                if m == 'inside': has_to = model(g) != model(f)
                else: kept = base[1][p] > 0; has_to = part(f, p, kept) != part(g, p, kept)
                if differs != has_to: wrong(m, p, f[m][p], v, 'effect', differs, 'and not', has_to)
                if not has_to: quiet[why_none(f, m, p, v, None)] += 1
    for a, values in (('period', (1, 2)), ('whole', (0, 1)), ('hectares', (1, 2, 3))):
        if not any(run({**f, a: v}) != base for v in values if v != f[a]): quiet[f'{a}: on this map'] += 1
rng = random.Random(20261228)
for h, w, whole, hectares, period in ((9, 11, 0, 1, 2), (8, 8, 1, 1, 1), (3, 7, 0, 1, 1)):
    f = {**made(rng, h, w), 'whole': whole, 'hectares': hectares, 'period': period}
    if whole: f['inside'] = [1] * (h * w)
    one_by_one(f)
one = runs
for _ in range(MANY): run(made(rng, rng.randint(1, 14), rng.randint(1, 14)))
# The arguments: each has an effect on some map. A cell of 1,000,000 ha and one of 999,999 differ, and so do most neighbours; two areas with the same side do not.
f = {**made(rng, 8, 8), 'inside': [1] * 63 + [0], 'period': 1, 'whole': 0, 'hectares': 1}; f['inside'][27] = 0
for a, v in (('period', 2), ('whole', 1), ('hectares', 2)):
    if run(f) == run({**f, a: v}): wrong(a, 'has no effect')
if run({**f, 'hectares': 10_000}) != run({**f, 'hectares': 10_001}): wrong('10,000 and 10,001 ha differ')
for why, n in sorted(quiet.items()): print(f'  no effect {n:5} times: {why}')
print(f'effects: {one} files with one number changed and {runs - one} others, {bad} wrong'); sys.exit(bad > 0)
