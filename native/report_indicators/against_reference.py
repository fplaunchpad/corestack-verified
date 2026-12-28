#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/report_indicators/rule_1.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each kind of question of rule 1, from that folder's generator. REFERENCE is another folder with its files, such as a copy
with a mistake in it. Every number of the answers is compared, and the reason of each refusal. Where the case is answered, the same layers are asked
once more for three watersheds in one line. The cells of section 2 are asked for fields that are numbers, as the proved program takes no others there;
fields that are lists are in sections 7, 10 and 12."""
import collections, pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/report_indicators')); import made_up, rule_1
M, r = rule_1.M, random.Random(seed); assert M == -10**12
REFUSED = {'Argument': 11, 'Size': 12, 'Range': 13, 'Clash': 14}; TABLES = ['aquifer', 'groundwater', 'drainage', 'texture']
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('1.')]; ANSWER = {k[0]: k[2] for k in made_up.KINDS}; assert len(ANSWER) == 14

def choice(v, *names): return names.index(v) if v in names else 2

def layer(lines, fields=None):
    """The numbers of a layer. A line gets as many fields as the question says; the generator makes other lines only where the question is refused before."""
    if lines is None: return [0]
    out = [1, len(lines)]
    for key, *f in lines:
        out.append(key)
        for v in (f if fields is None else (f + [M] * fields)[:fields]): out += [len(v), *v] if isinstance(v, (list, tuple)) else [v]
    return out

def question(kind, c, ws):
    """The numbers of the line; `ws` are the watersheds asked for."""
    head = lambda s, a=0, b=0, n=0: [s, a, b, c['W'], len(ws), n, *ws]
    if kind == '1.2 cell': return head(2) + layer(c['layer'])
    if kind == '1.2 read': return [21, len(c['marks']), *c['marks'], len(c['column']), *(v for x in c['column'] for v in ((0, 0) if x is None else (1, x)))]
    if kind == '1.2 write': return [22, *((0, 0) if c['mark'] is None else (1, c['mark'])), len(c['column']), *c['column']]
    if kind == '1.3 cropping': return head(3, choice(c['second'], 'all', 'less'), c['L']) + layer(c['farmland']) + layer(c['crops'])
    if kind == '1.4 tree cover': return head(4, c['part']) + layer(c['gained']) + layer(c['lost'])
    if kind == '1.5 name': name = c['name'] or ''; return [5, TABLES.index(c['table']) + 1 if c['table'] in TABLES else 5, len(name), *map(ord, name)]
    if kind == '1.5 landform': return [51, c['number']]
    if kind == '1.6 land cover': return head(6, choice(c['gaps'], 'strict', 'skip'), 0, c['n']) + layer(c['cover'], 1 + c['n']) + layer(c['cropped'])
    if kind == '1.7 upstream': return head(7, c['quiet']) + layer(c['upstream']) + layer(c['fires'])
    if kind == '1.8 nutrient': return head(8, choice(c['edge'], 'with', 'below'), c['t']) + layer(c['soil']) + layer(c['cropped'])
    if kind == '1.9 trees': return head(9, choice(c['gaps'], 'strict', 'skip')) + layer(c['cover']) + layer(c['change'])
    if kind == '1.10 streams': return head(10) + layer(c['lengths'])
    if kind == '1.12 drought': return head(12) + layer(c['labels'])
    n = len(c['years']); areas = c['areas'] and [(l[0], l[-1], *(l[1:-1] + (M,) * n)[:n]) for l in map(tuple, c['areas'])]     # s stands first there
    return head(11, choice(c['year'], 'asked', 'latest'), c['e'], n) + c['years'] + layer(areas)

def flat(kind, a):
    """The numbers behind the 0 for one watershed."""
    if kind in ('1.2 cell', '1.5 name', '1.2 read'): return list(a)
    if kind == '1.2 write': return [v for x in a for v in ((0, 0) if x is None else (1, x))]
    if kind == '1.5 landform': return [a[1], M] if a[1] else [0, len(a[0]), *map(ord, a[0])]
    return [v for f in a.values() for v in (f if isinstance(f, tuple) else [f])]

jobs = []
for kind, c, a in made_up.cases(seed, count):
    if kind == '1.2 cell' and any(isinstance(l[1], (list, tuple)) for l in c['layer'] or []): continue
    if isinstance(a, dict) and 'refused' in a: jobs.append((kind, question(kind, c, [c['w']] if 'w' in c else []), [REFUSED[a['refused']]])); continue
    jobs.append((kind, question(kind, c, [c['w']] if 'w' in c else []), [0] + flat(kind, a)))
    if 'w' in c:
        ws = [r.choice([c['w'], r.randint(1, c['W'])]) for _ in range(3)]
        jobs.append((kind + ', three at once', question(kind, c, ws), [0] + [v for w in ws for v in flat(kind, ANSWER[kind](**{**c, 'w': w}))]))
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); (d / 'in').write_text(''.join(' '.join(map(str, q)) + '\n' for _, q, _ in jobs))
    subprocess.run([root / 'native/build/report_indicators/report_indicators', d / 'in', d / 'out'], check=True, capture_output=True); lines = (d / 'out').read_text().split('\n')
assert lines.pop() == '' and len(lines) == len(jobs), (len(lines), len(jobs))
done, wrong, by = collections.Counter(), 0, collections.Counter()
for (kind, q, want), line in zip(jobs, lines):
    done[f'{kind}, refused {want[0]}' if want[0] else f'{kind}, answered'] += 1
    if line != ' '.join(map(str, want)):
        wrong += 1; by[kind] += 1
        if by[kind] < 3: print('DIFFERS', kind, 'question', str(q)[:300], 'program', line[:200], 'reference', str(want)[:200])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {len(jobs)} differ'); sys.exit(wrong > 0)
