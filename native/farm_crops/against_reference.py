#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/farms/rule_1.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the five sections, from that folder's generator. REFERENCE is another folder with its files, such as a copy with a
mistake in it. Every number of the answers is compared, and the reason of each refusal. A case for each two reasons of a section is added."""
import collections, itertools, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/farms')); import made_up, rule_1
PROGRAM = root / 'native/build/farm_crops/farm_crops'; assert rule_1.M == -10**18
FIRST = {'1.2 tehsil': 21, '1.3 farms': 31, '1.4 year': 41, '1.5 crops': 51, '1.6 windows': 61}
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0] in FIRST]; REASONS = {k[0]: k[3].split(', ') for k in made_up.KINDS}; assert len(REASONS) == 5

def flat(rows): return [v for row in rows for v in row]

def question(kind, c):
    if kind == '1.2 tehsil':
        out = [2, c['t'], len(c['watersheds'])]
        for shed in c['watersheds']:
            out.append(len(shed))
            for part in shed:
                out.append(len(part))
                for ring in part: out += [len(ring), *flat(ring)]
        return [*out, len(c['points']), *flat(c['points'])]
    if kind == '1.3 farms': return [3, c['cut'], ['drop', 'one'].index(c['blank']), len(c['records']), *flat(c['records'])]
    if kind == '1.4 year': return [4, c['start'], c['end'], c['shift']]
    if kind == '1.5 crops': return [5, c['shift'], ['long', 'sure'].index(c['first']), len(c['predictions']), *flat(c['predictions'])]
    return [6, c['first'], c['last']]

def expected(kind, a):
    if isinstance(a, dict) and 'refused' in a: return [FIRST[kind] + REASONS[kind].index(a['refused'])]
    if kind == '1.2 tehsil': return [0, *a]
    if kind == '1.3 farms': return [0, *a['kept'], a['twice'], a['left_out']]
    if kind == '1.4 year': return [0, 0] if a is None else [0, 1, *a]
    if kind == '1.5 crops': return [0, *flat(a)]
    return [0, len(a['windows']), *flat(a['windows']), a['reached'], *a['dates']]

RING = [(0, 0), (9, 0), (0, 9)]; RECORD = (1, 1, 0, 0, 0); PREDICTION = (1, 0, 9, 1, 1, 1, 0, 0, 0); TOO_MUCH = 10**19
def changed(row, place): return row[:place] + (TOO_MUCH,) + row[place + 1:]
# For each section a good case, and for each reason what makes the case wrong. A list is made longer, so that two reasons can meet in it.
GOOD = {'1.2 tehsil': dict(watersheds=[[[RING]]], t=1, points=[(1, 1)]), '1.3 farms': dict(records=[RECORD], cut=1, blank='drop'),
        '1.4 year': dict(start=0, end=9, shift=0), '1.5 crops': dict(predictions=[PREDICTION], shift=0, first='long')}
WRONG = {'1.2 tehsil': [('t', -1), ('watersheds', None), ('watersheds', [[[[(0, 0), (1, 1)]]]]), ('watersheds', [[[[(0, 0), (1, 1), (TOO_MUCH, 0)]]]]), ('points', [(TOO_MUCH, 0)])],
         '1.3 farms': [('records', [changed(RECORD, i)]) for i in (0, 1, 2)], '1.4 year': [('start', TOO_MUCH), ('shift', TOO_MUCH)],
         '1.5 crops': [('shift', TOO_MUCH), *(('predictions', [changed(PREDICTION, i)]) for i in (0, 1, 3, 6))]}

def two_wrong():
    """Each two reasons of a section in one case, in both orders, which the generator makes by chance only."""
    answers = {k[0]: k[2] for k in made_up.KINDS}
    for kind, faults in WRONG.items():
        assert len(faults) == len(REASONS[kind])
        for two in itertools.permutations(faults, 2):
            c = dict(GOOD[kind])
            for name, v in two: c[name] = [] if v is None else c[name] + v if isinstance(v, list) else v
            try: answers[kind](**c)
            except rule_1.Refused as e: yield kind, c, {'refused': str(e)}
            else: raise AssertionError(('not refused', kind, c))

cases = [(kind, question(kind, c), expected(kind, a)) for kind, c, a in [*made_up.cases(seed, count), *two_wrong()]]; assert len(cases) == 5 * count + 48
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); (d / 'in').write_text(''.join(' '.join(map(str, q)) + '\n' for _, q, _ in cases))
    subprocess.run([PROGRAM, d / 'in', d / 'out'], check=True, capture_output=True); lines = (d / 'out').read_text().split('\n')
assert lines.pop() == '' and len(lines) == len(cases), (len(lines), len(cases))
done, wrong = collections.Counter(), 0
for (kind, q, want), line in zip(cases, lines):
    done[f'{kind}, ' + (f'refused {want[0]}' if want[0] else 'answered')] += 1
    if kind == '1.2 tehsil' and want[0] == 0:
        for v in want[1:]: done['points: ' + ['outside', 'on the land', 'in a closed gap'][v]] += 1
    got = [int(w) for w in line.split()]
    if got != want:
        wrong += 1
        if wrong < 6: print('DIFFERS', kind, str(q)[:300], 'program', str(got)[:250], 'reference', str(want)[:250])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {len(cases)} differ'); sys.exit(wrong > 0)
