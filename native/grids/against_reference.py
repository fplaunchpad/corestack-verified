#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/shapes/rule_2.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the eleven sections, from that folder's generator, and one run of the program for all. REFERENCE is another folder with its
files, such as a copy with a mistake in it. Every number and text is compared, and the reason of each refusal with its place. A case in which the second
program has lowered its limits is asked without them, and counted: the proved program has the limits of the rule only, so lists that are too long are not
compared here. The generator never makes a range from a number to itself in section 10, so nine texts with one are asked beside its cases."""
import collections, fractions, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/shapes')); import made_up
PROGRAM = root / 'native/build/grids/grids'
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('2.')]; assert len(made_up.KINDS) == 11
ANSWER = {k[0]: k[2] for k in made_up.KINDS}
REASONS = {2: 'Long Side Least Corner Large', 3: 'Long Over Crops Code', 4: 'Long Names Fields Twice Large', 5: 'Grid Flat', 6: 'Years Code', 7: 'Long Map Land Code Value',
           8: 'Long Window Day Value Weight', 9: 'Long Years Least Part Value', 10: 'Long Text Number Single Order', 11: 'Number', 12: 'Slope'}

def maybe(v): return [0] if v is None else [1, v]
def maybes(l): return [w for v in l for w in maybe(v)]
def text(t): return [-1] if t is None else [len(t), *map(ord, t)]
def texts(l): return [len(l), *(w for t in l for w in text(t))]
def listed(l): return [len(l), *l]
def table(t): return [*texts(t[0]), len(t[1]), *(w for key, values in t[1] for w in (*text(key), *texts(values)))]
def outline(o): return [len(o), *(w for part in o for w in (len(part), *(v for ring in part for v in (len(ring), *(z for corner in ring for z in corner)))))]

def question(n, c):
    if n == 2: return [['whole', 'parts'].index(c['by']), ['keep', 'fill'].index(c['holes']), c['side'], c['least'], *outline(c['outline'])]
    if n == 3: return [c['over'], *listed(c['crops']), len(c['cells']), *(w for cell in c['cells'] for w in (len(cell), *maybes(cell)))]
    if n == 4: return [['inner', 'left'].index(c['join']), ['all', 'refuse'].index(c['twice']), ['first', 'last'].index(c['clash']), *table(c['first']), len(c['further']), *(w for t in c['further'] for w in ([0] if t == 'absent' else [1, *table(t)]))]
    if n == 5: return [c['a'], c['b'], c['d'], c['e']]
    if n == 6: return [['vote', 'skip'].index(c['gaps']), ['low', 'middle', 'late', 'none'].index(c['tie']), c['Y'], len(c['pixels']), *(w for p in c['pixels'] for w in (len(p), *maybes(p)))]
    if n == 7: return [*listed(c['land']), len(c['values']), *maybes(c['values']), len(c['classes']), *maybes(c['classes'])]
    if n == 8: return [['without', 'with'].index(c['end']), c['first'], c['last'], *listed(c['drop']), len(c['dates']), *(w for day, value, weight in c['dates'] for w in (day, *maybe(value), *maybe(weight)))]
    if n == 9: return [c['Y'], c['least'], len(c['pixels']), *(w for part, *three in c['pixels'] for w in (part, *maybes(three)))]
    if n == 10: return text(c['text'])
    if n == 11: return maybe(c['C'])
    t = c['T']; return [0] if t is None else [1, fractions.Fraction(t).numerator, fractions.Fraction(t).denominator]

def expected(n, a):
    if isinstance(a, dict) and 'refused' in a: return [10 * n + REASONS[n].split().index(a['refused']), *([a['place']] if 'place' in a else [])]
    if n == 2: return [0, len(a), *(w for s in a for w in (len(s['cells']), *(v for cell in s['cells'] for v in cell), *maybe(s['left'])))]
    if n == 3: return [0, *(w for pixels, b, share, kept in a for w in (pixels, b, *maybe(share), int(kept)))]
    if n == 4: return [0, *texts(a['columns']), len(a['lines']), *(w for key, values, doubt in a['lines'] for w in (*text(key), *(v for t in values for v in text(t)), *texts(doubt))), *listed(a['absent'])]
    if n == 6: return [0, *(w for c, votes, known, tied in a for w in (*maybe(c), votes, known, int(tied)))]
    if n == 7: return [0, *maybes(a['values']), *a['numbers']]
    if n == 8: return [0, *maybes(a['series']), *maybe(a['mean']), a['k'], a['n']]
    if n == 9: return [0, *maybes([a['mean power'], a['peak'], a['days a year']]), a['parts'], a['parts with days']]
    if n == 10: return [0, *listed(a['cuts']), *a['labels']]
    return [0, a] if n == 5 else [0, *maybe(a)]

def equal_limits():
    for t in ('5-5', '5 - 5.0', '1-2,5-5', '0.0-0', '-1--1', '<5,5-5', '-0-0', '5-5,x', 'x,5-5'):
        try: a = ANSWER['2.10 intervals'](t)
        except made_up.one.Refused as e: a = {'refused': e.reason, 'place': e.place}
        yield '2.10 intervals', {'text': t}, a

done, asked, wrong = collections.Counter(), [], []
for kind, c, a in [*made_up.cases(seed, count), *equal_limits()]:
    n = int(kind.split(' ')[0].split('.')[1])
    if any(k.startswith('most_') for k in c):
        c = {k: v for k, v in c.items() if not k.startswith('most_')}; done['asked without lowered limits'] += 1
        try: a = ANSWER[kind](**c)
        except made_up.one.Refused as e: a = {'refused': e.reason, **({} if e.place is None else {'place': e.place})}
    asked.append((kind, c, ' '.join(map(str, [n, *question(n, c)])), ' '.join(map(str, expected(n, a)))))
with tempfile.TemporaryDirectory(prefix='grids-') as d:
    IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(q + '\n' for _, _, q, _ in asked))
    p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
    got = OUT.read_text().split('\n')[:-1]
assert len(got) == len(asked) == 11 * count + 9, (len(got), len(asked))
for (kind, c, q, want), g in zip(asked, got):
    done[f'{kind}: ' + ('answered' if want.split(' ')[0] == '0' else 'refused')] += 1
    if want != g: wrong.append((kind, c, want, g))
for kind, c, w, g in wrong[:4]: print(kind, '\n  asked    ', str(c)[:700], '\n  second   ', w[:300], '\n  proved   ', g[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
