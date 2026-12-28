#!/usr/bin/env python3
"""Compares the built program with rule_1.py of reference/dry_weeks, which another author wrote from the rule alone. A test, not a proof.

    against_reference.py [SEED] [COUNT]      needs build.sh first

COUNT made-up cases of that folder for each of the regions, the onset, the deviation with its class, the zone, and the older onset. Every number
of the answers is compared, q as a fraction, and the reason of each refusal. A file has one length for all days and all years, so
where the case has lists of unequal length all are cut to the shortest."""
import collections, concurrent.futures, fractions, itertools, math, os, pathlib, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]
sys.path[:0] = [str(here), str(root / 'reference/dry_weeks')]; import files, made_up, rule_1
RUN = root / 'native/build/onset_rain/onset'; F = fractions.Fraction
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; count = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
KINDS = [k for k in made_up.KINDS if k[0] in ('1.2 regions', '1.3 onset', '1.4 deviation', '1.6 zone', '1.6 onset')]; made_up.KINDS[:] = KINDS
REASONS = {k[0]: k[3].split(', ') for k in KINDS}

def corners(o): return [c for p in o for r in p for c in r]
def even(block):
    """years, days of each and numbers of each day, all lists cut to the shortest"""
    days = min(map(len, block), default=117); wide = min((len(d) for y in block for d in y), default=1)
    return [[list(d[:wide]) for d in y[:days]] for y in block], (len(block), days, wide)

def numbers(kind, c, older):
    if kind == '1.2 regions':
        shapes = [o for o, _ in c['areas']] + list(c['mainland']); u = math.lcm(40, *(F(v).denominator for o in shapes for p in corners(o) for v in p))
        whole = lambda o: [[[(int(x * u), int(y * u)) for x, y in r] for r in p] for p in o]
        return files.regions(c['row'], c['col'], c['down'], c['across'], c['land'], [(code, whole(o)) for o, code in c['areas']], [whole(o) for o in c['mainland']], unit=u)
    if kind == '1.3 onset':
        rain, a = even(c['rain']); stations, b = even(c['stations'])
        return files.onset(c['season'], c['row'], c['col'], c['down'], c['across'], c['region'], c['india'], stations, rain,
                           table=[[-1 if l is None else l, s, m] for l, s, m in c['table']], years=c['Y'], shape=(*a, *b))
    if kind == '1.4 deviation':
        days = min((len(l) for _, s, p in c['cells'] for l in (s, *p)), default=28); lists = min((len(p) for *_, p in c['cells']), default=c['P'])
        return files.deviation([(w, list(s[:days]), [list(l[:days]) for l in p[:lists]]) for w, s, p in c['cells']], ratios=int(c['mean'] == 'ratios'), strict=int(c['gaps'] == 'strict'),
                               older=older, past=c['P'], shape=(len(c['cells']), 1 + lists, days))
    if kind == '1.6 zone':
        u = math.lcm(1, *(F(v).denominator for p in corners(c['outline']) for v in p)); v = math.lcm(1, *(F(x).denominator for l in c['table'] for x in l[:4]))
        return files.zone([[[(int(x * u), int(y * u)) for x, y in r] for r in p] for p in c['outline']], int(c['pick'] == 'largest'), u,
                          [[*(int(x * v) for x in l[:4]), l[4]] for l in c['table']], v)
    return files.older([list(y) for y in c['years']], c['percent'], int(c['rank'] == 'step'), int(c['bins'] == 'seven'), int(c['day'] == 'on'), c['own'])

def expected(kind, a, older):
    if 'refused' in a: return [('refused', REASONS[kind].index(a['refused']) + 1)]
    if kind == '1.2 regions': return [list(p) for p in zip(a['region'], a['india'])]
    if kind == '1.3 onset': return [[a['K']], *(None if v is None else list(v) for v in a['cells'])]
    if kind == '1.4 deviation': return [[a['given'], rule_1.class_of_deviation(a['q'], 'older' if older else 'manual'), a['q']]]
    if kind == '1.6 zone': return [[a['zone'], a['percent']]]
    return [[a[n] for n in ('bin', 'day', 'passed', 'rose')]]

def given(kind, lines):
    if kind != '1.4 deviation' or isinstance(lines[0], tuple): return lines
    d, c, top, bottom = lines[0]; assert len(lines) == 1; return [[d, c, F(top, bottom) if bottom else None]]

def part(jobs):
    p = files.Program(RUN); return [(kind, given(kind, p(numbers(kind, c, older))), expected(kind, a, older), c) for kind, c, a, older in jobs]

jobs = [(k, c, a, i // len(KINDS) % 2) for i, (k, c, a) in enumerate(made_up.cases(seed, count))]
done, wrong = collections.Counter(), 0
with concurrent.futures.ThreadPoolExecutor(3) as pool:
    for kind, mine, other, c in itertools.chain.from_iterable(pool.map(part, [jobs[i::60] for i in range(60)])):
        done[kind + (f', refused {REASONS[kind][other[0][1] - 1]}' if other and isinstance(other[0], tuple) else ', answered')] += 1
        if mine != other:
            wrong += 1
            if wrong < 5: print('DIFFERS', kind, 'program', str(mine)[:300], 'reference', str(other)[:300], str(c)[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {len(jobs)} differ'); sys.exit(wrong > 0)
