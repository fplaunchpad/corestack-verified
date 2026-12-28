#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/report_indicators/rule_2.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the four kinds of rule 2, from that folder's generator. REFERENCE is another folder with its files, such as a copy with a
mistake in it. Every number is compared, and the reason of each refusal. The generator plants one or two mistakes in a part of the cases. For each pair
of reasons in sections 3 to 5 further cases are added here, in which both hold. An answered question of section 3 is asked once more for three watersheds
in one line. Layers of more than 10,000,000 lines are not compared."""
import collections, pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/report_indicators')); import made_up, rule_1, rule_2 as two
M, r = -10**12, random.Random(seed); assert rule_1.M == M; REFUSED = {'Argument': 11, 'Size': 12, 'Range': 13}
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('2.')]; ANSWER = {k[0]: k[2] for k in made_up.KINDS}; assert len(ANSWER) == 4
PROGRAM = root / 'native/build/village_indicators/village_indicators'

def choice(v, *names): return names.index(v) if v in names else 2
def flat(v): return [len(v), *v] if isinstance(v, (list, tuple)) else [v]
def layer(lines): return [0] if lines is None else [1, len(lines), *(v for l in lines for f in l for v in flat(f))]

def question(kind, c, ws=None):
    if kind == '2.3 villages': ws = ws or [c['w']]; return [3, choice(c['of'], 'all', 'any'), choice(c['over'], 'first', 'largest'), choice(c['gaps'], 'strict', 'skip'), c['W'], len(ws), *ws, *(v for n in ('lists', 'distances', 'animals', 'people') for v in layer(c[n]))]
    if kind == '2.4 features': return [4, c['S'], c['W'], *layer(c['layer'])]
    if kind == '2.5 relief': return [5, choice(c['gaps'], 'strict', 'skip'), choice(c['weigh'], 'equal', 'area'), c['W'], *layer(c['heights']), *layer(c['areas'])]
    return [6, len(c['ours']), *c['ours'], len(c['source']), *(v for pair in c['source'] for v in pair)]

def expected(kind, a):
    if 'refused' in a: return [REFUSED[a['refused']]]
    if kind == '2.3 villages': return [0, *(v for n in ('bank', 'cooperative', 'animals', 'groups') for v in a[n])]
    if kind == '2.4 features': return [0, *(v for f, n in zip(a['flags'], a['numbers']) for v in (*f, *n)), *(v for s in a['sectors'] for v in s), *a['without']]
    if kind == '2.5 relief': return [0, *a['mean'], *(v for x, y in zip(a['relief'], a['relative']) for v in (*x, *y))]
    return [0, a['missing'], a['two or more'], *(v for l in a['lines'] for v in l)]

def answer(kind, c):
    try: return ANSWER[kind](**c)
    except rule_1.Refused as e: return {'refused': str(e)}

def two_wrong():
    """Cases that hold two reasons for a refusal each, in every section that has them."""
    good = {'2.3 villages': dict(W=2, w=1, lists=[(1, [11])], distances=[(11, 1, 2, 3, 4)], animals=[(11, 1, 2)], people=[(11, 5)], of='all', over='first', gaps='strict'),
            '2.4 features': dict(W=2, S=1, layer=[(1, 1, 1)]), '2.5 relief': dict(W=2, heights=[(1, 1, 2, 3)], areas=[(1, 5)], weigh='area', gaps='strict')}
    wrong = {'2.3 villages': [[dict(of='some'), dict(over='last'), dict(gaps='zero'), dict(w=0)], [dict(W=100_001), dict(lists=[(1, [1] * 1001)])], [dict(distances=[(11, 1, 2, 3, -1)]), dict(animals=[(0, 1, 2)]), dict(people=[(11, 10_001)])]],
             '2.4 features': [[dict(S=-1), dict(S=1001)], [dict(W=0), dict(W=100_001)], [dict(layer=[(1, 2, 1)]), dict(layer=[(0, 1, 1)]), dict(layer=[(1, 0, 2000)])]],
             '2.5 relief': [[dict(weigh='mean'), dict(gaps='zero')], [dict(W=0), dict(W=100_001)], [dict(heights=[(1, 1, 2, 10**7 + 1)]), dict(areas=[(1, -1)]), dict(heights=[(M, 1, 2, 3)])]]}
    for kind, groups in wrong.items():
        for i in range(3):
            for j in range(i + 1, 3):
                for x in groups[i]:
                    for y in groups[j]: c = {**good[kind], **x, **y}; yield kind, c, answer(kind, c)

lines, done = [], collections.Counter()
for kind, c, a in [*made_up.cases(seed, count), *two_wrong()]:
    lines.append((kind, question(kind, c), expected(kind, a))); done[f'{kind}: ' + (f'refused {a["refused"]}' if 'refused' in a else 'answered')] += 1
    if kind == '2.3 villages' and 'refused' not in a:
        ws = [c['w'], 1, r.randint(1, c['W'])]; lines.append((kind, question(kind, c, ws), [0, *(v for w in ws for v in expected(kind, answer(kind, dict(c, w=w)))[1:])])); done[f'{kind}: three watersheds'] += 1
assert len(lines) > 4 * count
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); (d / 'in').write_text(''.join(' '.join(map(str, q)) + '\n' for _, q, _ in lines)); p = subprocess.run([PROGRAM, d / 'in', d / 'out'], capture_output=True, text=True)
    assert p.returncode == 0 and p.stdout == 'done\n', (p.returncode, p.stdout[-300:], p.stderr[-300:]); got = (d / 'out').read_text().split('\n')[:-1]
assert len(got) == len(lines); wrong = [(k, q, w, g) for (k, q, w), g in zip(lines, got) if ' '.join(map(str, w)) != g]
for kind, q, w, g in wrong[:5]: print(kind, '\n  asked    ', str(q)[:600], '\n  second   ', ' '.join(map(str, w))[:300], '\n  proved   ', g[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(len(wrong), 'of', len(lines), 'differ'); sys.exit(bool(wrong))
