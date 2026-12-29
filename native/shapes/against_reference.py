#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/shapes/rule_1.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the six sections, from that folder's generator, and one run of the program for all. REFERENCE is another folder with its
files, such as a copy with a mistake in it. Every number, text and outline is compared, and the reason of each refusal. A case in which the second program
has lowered its limits is asked without them, and counted: the proved program has the limits of the rule only, so lists that are too long are not compared."""
import collections, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).absolute().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/shapes')); import made_up, rule_1
PROGRAM = root / 'native/build/shapes/shapes'
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('1.')]; assert len(made_up.KINDS) == 6
ANSWER = {k[0]: k[2] for k in made_up.KINDS}
REASONS = {2: 'Long Scale Corner Point', 3: 'Long Least Area', 4: 'Long Scale Area Corner Margin Grid Map Value', 5: 'Long Corner Number', 6: 'Long Reach Scale Corner Point Area Names Fields', 7: 'Long Corner'}

def maybe(v): return [0] if v is None else [1, v]
def text(t): return [-1] if t is None else [len(t), *map(ord, t)]
def many(l, write): return [len(l), *(w for v in l for w in write(v))]
def texts(l): return many(l, text)
def listed(l): return [len(l), *l]
def outline(o): return many(o, lambda part: many(part, lambda ring: many(ring, list)))
def named(l): return many(l, lambda v: [*text(v[0]), *outline(v[1])])
def raster(m): return [*m[:4], *many(m[4], lambda row: many(row, maybe))]

def question(n, c):
    if n == 2: return [['odd', 'round', 'side'].index(c['fill']), c['kx'], c['ky'], *outline(c['outline']), *many(c['points'], list)]
    if n == 3: return [['column', 'each', 'drawn'].index(c['source']), c['least'], *many(c['shapes'], lambda s: [*maybe(s[0]), *maybe(s[1])])]
    if n == 4: return [['centre', 'touched'].index(c['take']), c['kx'], c['ky'], c['area'], c['grow'], c['small'], *outline(c['outline']), *(w for m in c['maps'] for w in raster(m))]
    if n == 5: return [['touch', 'area'].index(c['meet']), *many(c['bodies'], outline), *named(c['watersheds']), *([-1] if c['villages'] == 'absent' else named(c['villages']))]
    if n == 6: return [['zero', 'only'].index(c['noarea']), ['closest', 'first'].index(c['keep']), c['reach'], *texts(c['body_columns']), *texts(c['census_columns']),
                       *many(c['bodies'], lambda b: [b[1], *texts(b[2]), *outline(b[0])]), *many(c['points'], lambda p: [*p[:4], *maybe(p[4]), *texts(p[5])])]
    return [['touch', 'area'].index(c['meet']), ['groups', 'each'].index(c['join']), *many(c['bodies'], outline), *many(c['ponds'], outline)]

def expected(n, a):
    if isinstance(a, dict) and 'refused' in a: return [10 * n + REASONS[n].split().index(a['refused'])]
    if n == 2: return [0, a['area'], a['lost'], a['added'], int(a['same']), *map(int, a['in'])]
    if n == 3: return [0, *listed(a['remain']), *(w for reason, area in zip(a['reasons'], a['areas'], strict=True) for w in (reason, *maybe(area)))]
    if n == 4: return [0, *(w for figure, pixels, known in a for w in (*maybe(figure), pixels, known))]
    if n == 5: return [0, *(w for b in a for w in (*text(b['identifier']), b['watersheds'], *([0] if b['villages'] is None else [1, b['villages'], b['without a name'], b['names'], *text(b['text']), *text(b['list'])])))]
    if n == 6: return [0, *listed(a['chosen']), *listed(a['kept']), *texts(a['columns']), *(w for l in a['values'] for t in l for w in text(t))]
    return [0, *many(a['lines'], lambda l: [*listed(l[0]), *listed(l[1]), *outline(l[2])]), *listed(a['several'])]

done, asked, wrong = collections.Counter(), [], []
for kind, c, a in made_up.cases(seed, count):
    n = int(kind.split(' ')[0].split('.')[1])
    if any(k.startswith('most_') for k in c):
        c = {k: v for k, v in c.items() if not k.startswith('most_')}; done['asked without lowered limits'] += 1
        try: a = ANSWER[kind](**c)
        except rule_1.Refused as e: a = {'refused': e.reason}
    asked.append((kind, c, ' '.join(map(str, [n, *question(n, c)])), ' '.join(map(str, expected(n, a)))))
with tempfile.TemporaryDirectory(prefix='shapes-') as d:
    IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(q + '\n' for _, _, q, _ in asked))
    p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
    got = OUT.read_text().split('\n')[:-1]
assert len(got) == len(asked) == 6 * count, (len(got), len(asked))
for (kind, c, q, want), g in zip(asked, got):
    done[f'{kind}: ' + ('answered' if want.split(' ')[0] == '0' else 'refused')] += 1
    if want != g: wrong.append((kind, c, want, g))
for kind, c, w, g in wrong[:4]: print(kind, '\n  asked    ', str(c)[:700], '\n  second   ', w[:300], '\n  proved   ', g[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
