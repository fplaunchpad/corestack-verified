#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/dry_weeks/rule_2.py).

    against_reference.py SEED COUNT

COUNT made-up cases for each of the six questions: weeks, most frequent class and causes from that folder's generator, and marks, the class of the
area sown and the text of a cause from here. Every number of the answers is compared, and the reason of each refusal that the rule names. A question
has one number of windows, so where the case has lists of unequal length all are cut to the shortest."""
import collections, fractions, pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / 'reference/dry_weeks')); import made_up, rule_1, rule_2
seed, count = int(sys.argv[1]), int(sys.argv[2]); r = random.Random(seed)
FIRST = {'2.7 weeks': 10, '2.8 index': 20, '2.9 causes': 50}
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0] in FIRST]; REASONS = {k[0]: k[3].split(', ') for k in made_up.KINDS}

def question(kind, c):
    if kind == '2.7 weeks': return [1, c['onset'], c['crop'], int(c['empty'] == 'zero'), len(c['labels']), *c['labels']]
    if kind == '2.8 index':
        return [2, ['VCI', 'MAI', 'SPI'].index(c['index']) + 1, int(c['limits'] == 'manual'), int(c['empty'] == 'worst'), len(c['values']), *c['values']]
    rows = list(zip(*(c[k] for k in ('dry', 'scanty', 'spi', 'vci', 'mai'))))
    return [5, c['onset'], c['crop'], c['sown'], c['usual'], c['least'], c['top'], len(rows), *(v for row in rows for v in row)]

def cause(item):
    (k, triggers, levels), n = item; return [k, *triggers, *levels, n]

def expected(kind, a):
    if isinstance(a, dict) and 'refused' in a: return [FIRST[kind] + REASONS[kind].index(a['refused'])]
    if kind == '2.7 weeks':
        if a is None: return [0]
        return [0, a['weeks']] + ([] if len(a) == 1 else [*a['in class'], *a['how often'], *(-1 if v is None else v for v in a['how strong'])])
    if kind == '2.8 index': return [0, *a]
    if a == 'not known': return [0]
    if not a['drought year']: return [0, a['drought weeks'], 0]
    lists = [a[n] for n in ('moderate and severe', 'mild')]
    return [0, a['drought weeks'], 1, *a['labels'], *(v for l in lists for v in [l['windows'], l['different'], len(l['list']), *(x for i in l['list'] for x in cause(i))])]

def more():
    for _ in range(count):
        flags = [int(r.random() < 0.4) for _ in range(r.choice([1, 22, 60, r.randint(1, 60)]))]; yield 'marks', [3, len(flags), *flags], [0, rule_2.windows_with_a_one(flags)]
        q = r.choice([1, 3, 10, 30, 1000, r.randint(1, 10**12)]); p = r.choice([0, 50 * q, 333 * q // 10, r.randint(0, 200 * q)]) + r.choice([-1, 0, 0, 1])
        known = r.random() < 0.9; yield 'area sown', [4, 1, p, q] if known else [4, 0], [0, rule_2.class_of_sown(fractions.Fraction(p, q) if known else None)]
        c = r.randint(1, 3), r.choice(rule_2.TRIGGERS), tuple(r.randint(0, 2) for _ in range(3)); yield 'text', [6, c[0], *c[1], *c[2]], '0 ' + rule_2.as_text(c)

jobs = [(k, question(k, c), expected(k, a)) for k, c, a in made_up.cases(seed, count)] + list(more())
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); (d / 'in').write_text(''.join(' '.join(map(str, q)) + '\n' for _, q, _ in jobs))
    subprocess.run([root / 'native/build/dry_weeks/dry_weeks', d / 'in', d / 'out'], check=True, capture_output=True); lines = (d / 'out').read_text().split('\n')
assert lines.pop() == '' and len(lines) == len(jobs), (len(lines), len(jobs))
done, wrong = collections.Counter(), 0
for (kind, q, want), line in zip(jobs, lines):
    done[f'{kind}, refused {want[0]}' if want[0] not in (0, '0') else f'{kind}, answered'] += 1
    if line != (want if isinstance(want, str) else ' '.join(map(str, want))):
        wrong += 1
        if wrong < 6: print('DIFFERS', kind, 'question', str(q)[:300], 'program', line[:200], 'reference', str(want)[:200])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {len(jobs)} differ'); sys.exit(wrong > 0)
