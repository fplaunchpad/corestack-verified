#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/farms/rule_2.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the five sections, from that folder's generator. REFERENCE is another folder with its files, such as a copy with a
mistake in it. Every number of the answers is compared, and the reason of each refusal. The exact year of section 3 is compared as a fraction.
A question has one row of numbers for its months, so a case with lists of the wrong length becomes a row of the wrong length.
Of more than 1,001 years, which are refused for their number, the first 1,001 are asked."""
import collections, fractions, pathlib, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/farms')); import made_up, rule_1
M, PROGRAM = rule_1.M, root / 'native/build/farm_water/farm_water'; assert M == -10**18
FIRST = {'2.2 map': 21, '2.3 corrected': 31, '2.4 adequacy': 41, '2.5 droughts': 51, '2.6 types': 61}
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0] in FIRST]; REASONS = {k[0]: k[3].split(', ') for k in made_up.KINDS}; assert len(REASONS) == 5

def rows(lists, right):
    """The lists side by side, with one number too many or too few when a list has not the right length."""
    out = [v for row in zip(*lists) for v in row]; return out + [0] * (any(len(l) != right for l in lists) and len(out) == right * len(lists))

def years(c):
    out = [rows(y, 4) for y in c['years'][:1001]]; flat = [v for y in out for v in y]
    return [len(out), *flat, *[0] * (any(len(y) != 8 for y in out) and len(flat) == 8 * len(out))]

def question(kind, c):
    if kind == '2.3 corrected': return [3, ['skip', 'empty', 'scale'].index(c['gaps']), c['year'], c['x'], *c['aet']]
    if kind == '2.4 adequacy':
        q = fractions.Fraction(c['W_year'])
        return [4, ['raw', 'only', 'mixed'].index(c['water']), int(c['decide'] == 'rounded'), int(c['annual'] == 'corrected'), c['aetyear'], c['petyear'],
                q.numerator, q.denominator, *rows([c['aet'], c['pet'], c['W']], 12)]
    if kind == '2.5 droughts': return [5, c['need'], c['dry'], *years(c)]
    return [6, c['need'], int(c['kind'] == 'worst'), *years(c)]

def expected(kind, a):
    if isinstance(a, dict) and 'refused' in a: return [FIRST[kind] + REASONS[kind].index(a['refused'])]
    if kind == '2.3 corrected': return [0, *a['months'], a['year'], a['count'], *a['W'], fractions.Fraction(a['W_year'])]
    if kind == '2.4 adequacy': return [0, *rows([a['mai'], a['class']], 12), a['season'], a['year'], a['above']]
    return [0, *(v for f in ([a] if kind == '2.5 droughts' else [a['moderate'], a['severe']]) for v in [['no data', 'none', 'drought'].index(f[0]), *f[1:]])]

def told(kind, line):
    v = [int(w) for w in line.split()]
    if kind != '2.3 corrected' or v[0] != 0: return v
    assert len(v) == 29 and v[28] > 0, line; return v[:27] + [fractions.Fraction(v[27], v[28])]

def maps(c, d):
    head = [int(c['low'] == 'zero'), int(c['by'] == 'pixel'), len(c['maps']), c['B'], c['P']]
    for m in c['maps']: head += [len(m), next((len(b) for b in m if len(b) != c['P']), c['P'])]
    v = head + [v for m in c['maps'] for b in m for v in b]; (d / 'in').write_bytes(struct.pack(f'<{len(v)}q', *v)); (d / 'out').unlink(missing_ok=True)
    p = subprocess.run([PROGRAM, 'maps', d / 'in', d / 'out'], capture_output=True, text=True)
    if p.returncode == 2: assert not (d / 'out').exists(); return [int(p.stdout.split()[0])]
    assert p.returncode == 0, (p.returncode, p.stdout, p.stderr); return [0, *struct.iter_unpack('<qB', (d / 'out').read_bytes())]

def expected_maps(a):
    return expected('2.2 map', a) if 'refused' in a else [0, *((v, k) for vs, ks in zip(a['value'], a['place']) for v, k in zip(vs, ks))]

def both_wrong():
    """Questions of section 5 with `need` and `dry` both out of range, which the generator hardly ever makes."""
    for need in (0, 5):
        for dry in (0, 5):
            c = {'years': [([1] * 4, [2] * 4)], 'need': need, 'dry': dry}
            try: made_up.two.droughts(**c)
            except rule_1.Refused as e: yield '2.5 droughts', c, {'refused': str(e)}

done, wrong, lines, jobs = collections.Counter(), 0, [], []
def look(kind, case, got, want):
    global wrong
    done[f'{kind}, ' + (f'refused {want[0]}' if want[0] else 'answered')] += 1
    if got != want:
        wrong += 1
        if wrong < 6: print('DIFFERS', kind, str(case)[:300], 'program', str(got)[:250], 'reference', str(want)[:250])
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d)
    for kind, c, a in [*made_up.cases(seed, count), *both_wrong()]:
        if kind == '2.2 map': look(kind, c, maps(c, d), expected_maps(a))
        else: jobs.append((kind, question(kind, c), expected(kind, a)))
    (d / 'in').write_text(''.join(' '.join(map(str, q)) + '\n' for _, q, _ in jobs))
    subprocess.run([PROGRAM, d / 'in', d / 'out'], check=True, capture_output=True); lines = (d / 'out').read_text().split('\n')
assert lines.pop() == '' and len(lines) == len(jobs), (len(lines), len(jobs))
for (kind, q, want), line in zip(jobs, lines): look(kind, q, told(kind, line), want)
total = sum(done.values()); assert total == 5 * count + 4
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {total} differ'); sys.exit(wrong > 0)
