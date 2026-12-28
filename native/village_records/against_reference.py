#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/places/rule_2.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the seven kinds, from that folder's generator. REFERENCE is another folder with its files, such as a copy with a
mistake in it. Every number is compared, and the reason of each refusal. A case in which the second program has lowered its limits is asked without
them, and counted: the proved program has the limits of the rule only, so lists that are too long are not compared here. A number that is not whole is
written as 1.5, and an argument that is no word of the rule as 9. Section 4 is asked for two villages in one line."""
import collections, fractions, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/places')); import made_up
PROGRAM, REFUSED = root / 'native/build/village_records/village_records', {'Argument': 11, 'Size': 12, 'Range': 13}
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('2.')]; assert len(made_up.KINDS) == 7

def number(v): return '1.5' if isinstance(v, fractions.Fraction) else v
def table(lines): return [0] if lines is None else [1, len(lines), *(number(v) for l in lines for v in l)]
def layer(lines, counted=False): return table(None if lines is None else [(k, *([len(vs)] if counted else []), *vs) for k, vs in lines])
def choice(v, *names): return names.index(v) if v in names else 9
def text(t): return [0, 0] if t is None else [1, len(t), *map(ord, t)]
def limit(v): return [0, 0] if v == 'none' else [1, v]

def line(kind, c, villages):
    if kind == '2.3 rows': w = [3, c['F'], 0, 0, 0, *table([[v] for v in c['rows']]), *layer(c['records'], True)]
    if kind == '2.4 animals': w = [4, c['quiet'], 0, 0, 0, *table([[v] for v in villages]), *layer(c['records'])]
    if kind == '2.5 numbers': w = [51, *limit(c['lo']), *limit(c['hi']), *table(None if c['column'] is None else [[0, 0] if v is None else [2, 0] if v == 'N' else [1, v] for v in c['column']]), 0]
    if kind == '2.5 names': w = [52, 0, 0, 0, 0, *table([text(t) for t in c['allowed']]), *table(None if c['column'] is None else [text(t) for t in c['column']])]
    if kind == '2.6 groups': w = [6, choice(c['repeat'], 'once', 'each'), choice(c['gaps'], 'strict', 'skip'), choice(c['weigh'], 'equal', 'people'), 0, *table(c['rows']), *layer(c['records'])]
    if kind == '2.7 large': w = [7, c['W'], choice(c['from_'], 'own', 'shape', 'each', 'column'), c['least'], 0, *layer(c['areas']), *layer(c['terrain'])]
    if kind == '2.8 heights': w = [8, choice(c['gaps'], 'strict', 'skip'), 0, 0, 0, *table(None if c['pixels'] is None else [[v] for v in c['pixels']]), 0]
    return ' '.join(str(number(v)) for v in w)

def expected(kind, answers):
    a = answers[0]
    for b in answers:
        if isinstance(b, dict) and 'refused' in b: return [REFUSED[b['refused']]]
    if kind == '2.3 rows': return [0, *(v for of in ('of_rows', 'of_villages') for x in a[of] for v in (x if isinstance(x, tuple) else [x])), a['unused'], *(v for state, figures in a['rows'] for v in [state, *(w for f in figures for w in f)])]
    if kind == '2.4 animals': return [0, *(v for b in answers for v in [*(w for f in b['figures'] for w in f), b['known']])]
    if kind == '2.5 numbers': return [0, *a['ok'], *(a[k] for k in ('missing', 'no_number', 'below', 'above', 'first') if k in a)]
    if kind == '2.5 names': return [0, *a['ok'], *a.get('allowed', []), *(a[k] for k in ('missing', 'other', 'first') if k in a)]
    if kind == '2.6 groups': return [0, *(v for g in a for v in [g['group'], g['rows'], g['places'], g['matched'], *g['animals'], g['animals_k'], *g['mean'], g['mean_k'], *g['classes']])]
    if kind == '2.7 large': return [0, *(v for w in a for f in w for v in f)]
    return [0, *a['lowest'], *a['highest'], *a['mean'], a['k'], a['n']]

asked, wanted, done = [], [], collections.Counter()
for i, (kind, c, a) in enumerate(made_up.cases(seed, count)):
    if 'limits' in c:
        done[f'{kind}: asked without the lowered limits'] += 1; c = {k: v for k, v in c.items() if k != 'limits'}; a = made_up.answer_of(kind, c)
    villages, answers = None, [a]
    if kind == '2.4 animals': villages = [c['village'], [1, 2, 10**9][i // 7 % 3]]; answers = [a, made_up.answer_of(kind, dict(c, village=villages[1]))]
    asked.append((kind, line(kind, c, villages))); wanted.append(' '.join(map(str, expected(kind, answers)))); done[f'{kind}: refused {a["refused"]}' if isinstance(a, dict) and 'refused' in a else f'{kind}: answered'] += 1
assert len(asked) == 7 * count
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); (d / 'in').write_text(''.join(l + '\n' for _, l in asked)); r = subprocess.run([PROGRAM, d / 'in', d / 'out'], capture_output=True, text=True)
    assert r.returncode == 0 and r.stdout == 'done\n', (r.returncode, r.stdout[-300:], r.stderr[-300:]); got = (d / 'out').read_text().split('\n')[:-1]
assert len(got) == len(asked); wrong = [(k, l, w, g) for (k, l), w, g in zip(asked, wanted, got) if w != g]
for kind, l, w, g in wrong[:5]: print(kind, '\n  asked    ', l[:600], '\n  second   ', w[:300], '\n  proved   ', g[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
