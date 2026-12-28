#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/dry_weeks/rule_2.py).

    against_reference.py SEED [COUNT] [PROGRAM] [REFERENCE]

COUNT made-up cases, 2,000 without it, for each of sections 2 to 6 from that folder's generator. The outlines of section 2 are also asked for their
areas. Every number of the answers is compared, and the reason of each refusal that the rule names. REFERENCE is another folder with the files of the
second program, such as a copy with a mistake in it."""
import collections, fractions, pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, sys.argv[4] if len(sys.argv) > 4 else str(root / 'reference/dry_weeks')); import made_up, rule_1, rule_2
seed = int(sys.argv[1]); count = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
program = sys.argv[3] if len(sys.argv) > 3 else root / 'native/build/drought_layers/drought_layers'
FIRST = {'2.2 pixels': 20, '2.3 figures': 30, '2.4 stored': 40, '2.5 mask': 50, '2.6 tiles': 60}
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0] in FIRST]; REASONS = {k[0]: k[3].split(', ') for k in made_up.KINDS}
assert len(made_up.KINDS) == 5

def outline(o): return [len(o), *(v for part in o for v in [len(part), *(v for ring in part for v in [len(ring), *(v for corner in ring for v in corner)])])]
def given(v): return [0, 0] if v is None else [1, v]
def fraction(v): return [v.numerator, v.denominator]

def question(kind, c):
    if kind == '2.2 pixels':
        return [2, int(c['claim'] == 'last'), c['s'], c['x0'], c['y0'], c['down'], c['across'], len(c['watersheds']), *(v for o in c['watersheds'] for v in outline(o))]
    if kind == '2.3 figures':
        ratio = c['figure'] == 'ratio'; n = len(c['group'])
        members = [[c['group'][i], c['weight'][i], *given(c['value'][i]), *(given(c['second'][i]) if ratio else [])] for i in range(n)]
        return [3, ['mean', 'ratio', 'median'].index(c['figure']) + 1, ['nearest', 'down', 'up'].index(c['turn']), c['times'], c['G'], n, *(v for m in members for v in m)]
    if kind == '2.4 stored':
        limit = [0, 0, 1] if c['limit'] is None else [1 + (c['side'] == 'upto'), *fraction(fractions.Fraction(c['limit']))]
        value = [0, 0, 1] if c['v'] is None else [1, *fraction(fractions.Fraction(c['v']))]
        return [4, int(c['half'] == 'up'), int(c['kind'] == 'uint16'), c['scale'], *limit, 1, *value]
    if kind == '2.5 mask': return [5, c['s'], c['x0'], c['y0'], c['reach'], *outline(c['outline'])]
    tiles = [[h, v, made, len(rows), len(rows[0]) if rows else 0, *(x for row in rows for x in row)] for h, v, made, rows in c['tiles']]
    return [6, c['size'], c['down'], c['across'], c['row0'], c['col0'], c['gap'], len(c['mask']), *c['mask'], len(tiles), *(v for t in tiles for v in t)]

def expected(kind, c, a):
    if 'refused' in a: return [FIRST[kind] + REASONS[kind].index(a['refused'])]
    if kind == '2.2 pixels': return [0, *(v for places, touched in a['watersheds'] for v in [touched, len(places), *places])]
    if kind == '2.3 figures': return [0, *(v for g in a['given'] for v in given(g))]
    if kind == '2.4 stored':
        back = rule_2.read_back(a['stored'], c['scale'], c['kind'])
        return [0, a['stored'], ['missing', 'low', 'high', 'kept'].index(a['word']), a['moved'] or 0, *([0, 0] if back is None else [1, int(back * c['scale'])])]
    if kind == '2.5 mask': return [0, a['row'], a['col'], a['down'], a['across'], *a['mask']]
    return [0, *a['values'], len(a['missing']), *(v for tile in a['missing'] for v in tile)]

def areas(c):
    sheds = c['watersheds']; q = [1, len(sheds), *(v for o in sheds for v in outline(o))]
    try: rule_2.check_corners(sheds)
    except rule_1.Refused: return q, [10]
    return q, [0, *map(rule_2.area_on_plane, sheds)] if 1 <= len(sheds) <= 1_000_000 else [11]

jobs = []
for k, c, a in made_up.cases(seed, count):
    jobs.append((k, question(k, c), expected(k, c, a)))
    if k == '2.2 pixels': jobs.append(('2.2 areas', *areas(c)))
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); (d / 'in').write_text(''.join(' '.join(map(str, q)) + '\n' for _, q, _ in jobs))
    subprocess.run([program, d / 'in', d / 'out'], check=True, capture_output=True); lines = (d / 'out').read_text().split('\n')
if lines.pop() != '' or len(lines) != len(jobs): sys.exit(f'{len(lines)} lines for {len(jobs)} questions')
done, wrong = collections.Counter(), 0
for (kind, q, want), line in zip(jobs, lines):
    done[f'{kind}, refused {want[0]}' if want[0] else f'{kind}, answered'] += 1
    if line != ' '.join(map(str, want)):
        wrong += 1
        if wrong < 6: print('DIFFERS', kind, 'question', str(q)[:300], 'program', line[:200], 'reference', str(want)[:200])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {len(jobs)} differ'); sys.exit(wrong > 0)
