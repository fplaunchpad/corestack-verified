#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/report_texts/rule_2.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the thirteen sections, from that folder's generator, and one run of the program for all. REFERENCE is another folder with
its files, such as a copy with a mistake in it. Every number, reason and refusal is compared. A case in which the second program has lowered its limits is
asked without them, and counted: the proved program has the limits of the rule only, so most lists that are too long are not compared here. A number that is
not whole is a word such as 1/2, and an option that the rule does not know is the number 9 or a word."""
import collections, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/report_texts')); import made_up_2
PROGRAM = root / 'native/build/village_texts/village_texts'; assert len(made_up_2.KINDS) == 13
M = -10 ** 12; ANSWER = {k[0]: k[2] for k in made_up_2.KINDS}; REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}

def option(v, *names): return names.index(v) if v in names else 'x' if v == '' else 9
def gaps(c): return option(c['gaps'], 'strict', 'skip')
def text(t): return [M] if t is None else [len(t), *map(ord, t)]
def listed(l): return [M] if l == M else [len(l), *l]
def table(l): return [0] if l == 'absent' else [1, len(l), *(w for line in l for w in line)]
def day(d): return ['x'] * 3 if d is None else d

def question(n, c):
    """The arguments, and the tables."""
    if n == 3: return [], [[*text(s), *text(k)] for s, k in c['works']]
    if n == 4: return [c['from_'], c['to'], option(c['put'], 'start', 'days'), option(c['take'], 'sum', 'last'), gaps(c)], [[*day(d), length, v] for d, length, v in c['periods']]
    if n == 5: return [c['la'], c['lb'], option(c['need'], 'both', 'one'), gaps(c)], [[v] for v in c['rows']], c['census']
    if n == 6: return [c['W'], gaps(c)], [[v] for v in c['villages']], c['lists'] if c['lists'] == 'absent' else [[w, *listed(l)] for w, l in c['lists']], c['marks']
    if n == 7: return [c['l']], [[c['r'], c['z'], c['t']]]
    if n == 8: return [option(c['use'], 'name', 'number', 'either'), c['low'], c['high'], option(c['top'], 'in', 'out')], [[v, *text(name)] for name, v in c['lines']]
    if n == 9: return [c['le'], c['lh']], [[c['e'], c['h']]]
    if n == 10: return [], [[*text(s), *text(k)] for s, k in c['records']]
    if n == 11: return [c['least']], [[v] for v in c['shares']]
    if n == 12: return [c['W']], c['patterns'] if c['patterns'] == 'absent' else [[number, kind, *listed(l)] for number, kind, l in c['patterns']]
    if n == 13: return [], c['settlements']
    if n == 14: return [], [[v] for v in c['areas']]
    return [option(c['with_'], 'alone', 'approved', 'later')], c['records']

def line(n, c):
    arguments, *tables = question(n, c); arguments += [0] * (5 - len(arguments)); tables += ['absent'] * (3 - len(tables))
    return ' '.join(map(str, [n, *arguments, *(w for t in tables for w in table(t))]))

def expected(n, a):
    if isinstance(a, dict) and 'refused' in a: return [REASONS[a['refused']]]
    if n in (3, 8): return [0, *(w for figure, v in a for w in (*figure, v))]
    if n == 4: return [0, *(w for s in a for w in (*s['figure'], s['k'], s['n'], s['days'], s['of']))]
    if n == 5: return [0, a['without'], *(w for f in a['figures'] for w in f), a['k'], a['n'], *(w for village, level in a['levels'] for w in (village, *level))]
    if n == 6: return [0, *a['counts'], a['without'], *(w for v in a['villages'] for w in (*v['figure'], v['k'], v['n']))]
    if n == 7: return [0, *a['score'], *a['flag']]
    if n == 9: return [0, *a[0], a[1]]
    if n == 10: return [0, len(a['first']), *a['groups'], *a['first']]
    if n == 11: return [0, *a['rest'], *a['shown'], *a['over'], *(w for pair in a['order'] for w in pair)]
    if n == 12: return [0, *a['stresses'], *(w for f in a['watersheds'] for w in f)]
    if n == 13: return [0, *(w for figure, there in a for w in (*figure, *there))]
    if n == 14: return [0, *(w for two in a for v in two for w in (v, 4 if v == M else 0))]
    return [0, *(w for side in a['sides'] for w in side), a['left out']]

done, asked, wrong = collections.Counter(), [], []
for kind, c, a in made_up_2.cases(seed, count):
    n = int(kind.split(' ')[0])
    if any(k.startswith('most_') for k in c):
        c = {k: v for k, v in c.items() if not k.startswith('most_')}; done['asked without lowered limits'] += 1
        try: a = ANSWER[kind](**c)
        except made_up_2.two.Refused as e: a = {'refused': e.args[0]}
    asked.append((kind, c, line(n, c), ' '.join(map(str, expected(n, a)))))
with tempfile.TemporaryDirectory(prefix='village-texts-') as d:
    IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(q + '\n' for _, _, q, _ in asked))
    p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
    got = OUT.read_text().split('\n')[:-1]
assert len(got) == len(asked) == 13 * count, (len(got), len(asked))
for (kind, c, q, want), g in zip(asked, got):
    done[f'{kind}: ' + ('answered' if want.split(' ')[0] == '0' else 'refused')] += 1
    if want != g: wrong.append((kind, c, want, g))
for kind, c, w, g in wrong[:4]: print(kind, '\n  asked    ', str(c)[:700], '\n  second   ', w[:300], '\n  proved   ', g[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
