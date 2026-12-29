#!/usr/bin/env python3
"""Compares sections 15 to 17 of the proved program with the program that another author wrote from the rule alone (reference/report_texts/rule_1_entries.py).

    against_entries.py SEED COUNT [REFERENCE]

COUNT made-up questions of each of the fourteen kinds, from that folder's generator, and one run of the program for all. REFERENCE is another folder with its
files, such as a copy with a mistake in it. Every number, reason and refusal is compared, the final figures and those of the steps. In the rule all rows of a
question have the same length. A question whose rows differ in length is asked as one question for each length, and these are counted. With `c` of 0 or 3 no
one knows how the line goes on, so the proved program has "no question" there, 2, where the second has *Argument*. These are counted too. A word that the rule does not know is the number 9, or a word when it is empty."""
import collections, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/report_texts')); import made_up_1_entries as made
PROGRAM = root / 'native/build/watershed_texts/watershed_texts'; REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}
KINDS = ['rows', 'names', 'e297', 'e298', 'e300', 'e304', 'e305', 'e306', 'e307', 'e308', 'e311', 'e312', 'e313', 'e316']; assert sorted(made.KINDS) == sorted(KINDS)
ARGUMENTS = {297: 'gaps first second third fourth', 298: 'w on limit gaps', 300: 'trees shrubs farms single', 304: 'gaps low high c d', 305: 'least gaps crit', 306: 'w filled gaps weeks edge on crit', 307: 'turn gaps crit zero flat', 308: 'weeks edge gaps ratio',
    311: 'turn gaps crit unknown unrated', 312: 'weeks edge', 313: 'gaps weigh', 316: 'gaps crit unknown c d'}
FIRST, NAMES = {'turn': 1, 'how': 1}, {'turn': 'change level', 'gaps': 'strict skip', 'edge': 'at_least above', 'ratio': 'sums years', 'zero': 'plus own', 'flat': 'falling own', 'filled': 'nonzero known', 'unknown': 'open fails',
    'unrated': 'stressed blank', 'weigh': 'alike area', 'on': 'distance divergence', 'single': 'kharif both', 'how': 'total mean ratio ratios frequent trend level', 'table': 'aquifer groundwater'}

def flat(v): return [w for x in v for w in flat(x)] if isinstance(v, (list, tuple)) else [v]
def argument(name, v, entry=0):
    if name not in NAMES: return v
    l = ('percent amount trend' if entry == 306 and name == 'on' else NAMES[name]).split(' '); return l.index(v) + FIRST.get(name, 0) if v in l else 'x' if v == '' else 9
def text(v): return [0, v] if isinstance(v, int) else [1, len(v), *v]
def line(q):
    kind = q['question']; a = lambda names: [argument(n, q[n]) for n in names.split(' ')]
    if kind == 'rows': return [15, *a('c how gaps scale crit'), len(q['rows']), len(q['rows'][0]) if q['rows'] else 0, *flat(q['rows'])]
    if kind == 'names': return [16, *a('table'), len(q['names']), *(w for v in q['names'] for w in text(v))]
    entry = int(kind[1:]); return [17, entry, len(q['cells']), q['Y'], *[argument(n, q[n], entry) for n in ARGUMENTS[entry].split(' ')], *(w for pair in q.get('names', []) for v in pair for w in text(v)), *flat(q['cells'])]
def expected(a, q):
    if q['question'] == 'rows' and q['c'] not in (1, 2): assert a == {'refused': 'Argument'}; done['rows: `c` is not 1 or 2'] += 1; return [2]
    if isinstance(a, dict): return [REASONS[a['refused']]] if 'refused' in a else [0, *flat(a['final']), *flat(a['then'])]
    return [0, *flat(a)]

done, asked = collections.Counter(), []
for kind in KINDS:
    for q, a, _ in made.questions(kind, seed, count, lambda q: made.own.answer(q)):
        if kind == 'rows' and len({len(r) for r in q['rows']}) > 1:
            done['rows: of different lengths, asked by length'] += 1; several = [{**q, 'rows': [r for r in q['rows'] if len(r) == n]} for n in sorted({len(r) for r in q['rows']})]
            asked += [(kind, line(o), expected(made.own.answer(o), o)) for o in several]
        else: several = [q]; asked.append((kind, line(q), expected(a, q)))
        done['rows: two or more in one question'] += sum(kind == 'rows' and len(o['rows']) > 1 for o in several)
with tempfile.TemporaryDirectory(prefix='watershed-texts-') as d:
    IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(' '.join(map(str, q)) + '\n' for _, q, _ in asked))
    p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
    got = OUT.read_text().split('\n')[:-1]
assert len(got) == len(asked), (len(got), len(asked)); wrong = []
for (kind, q, want), g in zip(asked, got):
    want = ' '.join(map(str, want)); done[f'{kind}: ' + ('answered' if want[:2] == '0 ' else 'refused ' + want)] += 1
    if want != g: wrong.append((kind, ' '.join(map(str, q)), want, g)); done[f'{kind}: DIFFERENT'] += 1
for kind, q, w, g in wrong[:6]: print(kind, '\n  asked    ', q[:500], '\n  second   ', w[:300], '\n  proved   ', g[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
