#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/places/rule_1.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the seven sections, from that folder's generator, and one run of the program for each. REFERENCE is another folder with
its files, such as a copy with a mistake in it. Every number is compared, and the reason of each refusal. A case in which the second program has lowered
its limits is asked without them, and counted: the proved program has the limits of the rule only, so lists that are too long are not compared here. An
argument that is no word of the rule is written as 9. The proved program may say of a distance that it is not sure (state 4); the second one never does.
Such a class is counted and not compared."""
import collections, pathlib, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/places')); import made_up
PROGRAM, REFUSED = root / 'native/build/places/places', {'Argument': 10, 'Size': 11, 'Range': 12}
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('1.')]; assert len(made_up.KINDS) == 7

def choice(v, *names): return names.index(v) if v in names else 9
def number(v): return [0] if v is None else [1, v]
def row(v): return [-1] if v is None else [len(v), *(map(ord, v) if isinstance(v, str) else v)]
def place(p):
    if p is None: return [0]
    if isinstance(p, tuple): return [1, *p]
    return [2, len(p), *(v for part in p for v in (len(part), *(w for ring in part for w in (len(ring), *(z for corner in ring for z in corner)))))]
def items(l): return [len(l), *(v for n, rows, p in l for v in (*number(n), len(rows), *(w for t in rows for w in row(t)), *place(p)))]

def question(kind, c):
    asked, one, two = [], [], []
    if kind == '1.3 tehsil':
        head = [3, choice(c['meet'], 'share', 'touch'), c['least'], 0]; asked = c['asked']
        one = [(None, l[:3], l[3]) for l in c['tehsils']]; two = [(n, [], p) for n, p in c['watersheds']]
    elif kind == '1.4 features': head = [4, choice(c['pick'], 'largest', 'first'), 0, 0]; one = [(n, [], p) for n, p in c['watersheds']]; two = [(None, [], p) for p in c['features']]
    elif kind == '1.5 works': head = [5, 0, 0, 0]; one = [(None, [], p) for p in c['area']]; two = [(None, [], p) for p in c['works']]
    elif kind == '1.6 facilities': head = [6, 0, 0, 0]; one = [(n, [], p) for n, p in c['villages']]; two = [(n, [t], p) for n, p, t in c['facilities']]
    elif kind == '1.7 point': head = [7, 0, 0, 0]; one = [(None, [], c['outline'])]
    elif kind == '1.8 nearest': head = [8, c['K'], 0, 0]; one = [(None, [], p) for p in c['places']]; two = [(n, [], p) for n, p in c['facilities']]
    elif kind == '1.9 groups': head = [9, choice(c['take'], 'far', 'near'), choice(c['gaps'], 'strict', 'skip'), c['K']]; one = [(d, [], None) for d in c['distances']]; two = [(None, [list(g)], None) for g in c['groups']]
    return [*head, len(asked), *(v for t in asked for v in row(t)), *items(one), *items(two)]

def expected(kind, a):
    if isinstance(a, dict) and 'refused' in a: return [[REFUSED[a['refused']]]]
    if kind == '1.3 tehsil': return [[0], [a['found'], a['blank'], a['without_area']], *a['chosen']]
    if kind == '1.5 works': return [[0], [a['in'], a['out'], a['missing']], *([v] for v in a['works'])]
    if kind == '1.6 facilities': return [[0], [a['inside'], a['in_two'], a['repeats'], a['without_place']], *a['pairs']]
    if kind == '1.7 point': return [[0], a or [None, None]]
    if kind == '1.8 nearest': return [[0], *(l for p in a for l in p)]
    return [[0], *a]

done, wrong, unsure = collections.Counter(), [], 0
with tempfile.TemporaryDirectory(prefix='places-') as d:
    IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'
    for kind, c, a in made_up.cases(seed, count):
        if 'limits' in c: c = {k: v for k, v in c.items() if k != 'limits'}; a = made_up.answer_of(kind, c); done['asked without lowered limits'] += 1
        q = question(kind, c); IN.write_bytes(struct.pack(f'<{len(q)}q', *q)); p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True)
        assert p.returncode == 0 and p.stdout == 'done\n', (kind, c, p.returncode, p.stdout, p.stderr[-300:])
        want = [['M' if v is None else str(v) for v in l] for l in expected(kind, a)]; got = [l.split(' ') for l in OUT.read_text().split('\n')[:-1]]
        if kind == '1.8 nearest' and len(want) == len(got):
            for i, l in enumerate(got):
                if i and l[0] == '4': unsure += 1; want[i] = l
        done[f'{kind}: ' + ('answered' if want[0] == ['0'] else 'refused')] += 1
        if want != got: wrong.append((kind, c, want, got))
for kind, c, w, g in wrong[:4]: print(kind, '\n  asked    ', str(c)[:700], '\n  second   ', str(w)[:300], '\n  proved   ', str(g)[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
total = sum(n for k, n in done.items() if k.startswith('1.')); assert total == 7 * count
print(unsure, 'distances not sure'); print(len(wrong), 'of', total, 'differ'); sys.exit(bool(wrong))
