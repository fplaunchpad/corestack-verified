#!/usr/bin/env python3
"""Compares the built program with rule_2.py of reference/additionality, which another author wrote from the rule alone. A test, not a proof.

    against_reference.py [SEED] [COUNT]      needs build.sh first

COUNT made-up cases of that folder, its fixed ones, and six larger maps. Each is a file for `judged`, and every line of the page, every
pixel of both maps and every reason of a refusal is compared. A map with rows of unequal length cannot be said: it is given with
the number of columns of a row that is wrong."""
import collections, concurrent.futures, pathlib, random, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0, str(root / 'reference/additionality')); import made_up, rule_2
RUN = root / 'native/build/judged_proof/judged'; seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; count = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
REASON = {'1 H': 'rows', '1 W': 'columns', '1 pixels': 'pixels', '2 period': 'period', '2 hectares': 'hectares', '2 whole': 'whole',
          **{'3 ' + n: 'size ' + n for n in rule_2.NAMES}, **{'4 ' + n: 'value ' + n for n in rule_2.NAMES}}

def file(g):
    maps = [g[n] for n in rule_2.NAMES]
    sizes = [v for m in maps for v in (len(m), next((len(r) for r in m if len(r) != g['W']), g['W']))]
    numbers = [v for m in maps for r in m for v in r]
    return struct.pack('<17q', g['H'], g['W'], g['period'], g['hectares'], g['whole'], *sizes) + struct.pack(f'<{len(numbers)}i', *numbers)

def expected(g):
    try: a = rule_2.compare(**g)
    except rule_2.Refused as e: return 2, 'refused ' + REASON[e.reason], None
    page = [f"side {a['g']}", f"found {a['found']}", f"kept {len(a['kept'])}", *('cell ' + ' '.join(map(str, k)) for k in a['kept']),
            *(f'residual {k[0]} ' + ' '.join(map(str, v)) for k, v in zip(a['kept'], a['residuals'])),
            *(f'{n} {v}' for n, v in a['district'].items())]
    numbers = [v for m in (a['numbers'], a['codes']) for r in m for v in r]
    return 0, '\n'.join(page), struct.pack(f'<{len(numbers)}i', *numbers)

def larger(r):
    """Maps with many cells, most of them full."""
    H, W = r.randint(150, 300), r.randint(150, 300); pick = lambda values, weights: [r.choices(values, weights, k=W) for _ in range(H)]
    state = lambda: pick([0, 1, -1], [6, 3, 1])
    return dict(H=H, W=W, inside=pick([1, 0], [9999, 1]), first=state(), start=state(), early=state(), late=state(),
                density=pick([0, rule_2.P, 312_500_001, -1, -2], [3, 3, 3, 1, 1]), period=r.randint(1, 2), hectares=r.randint(1, 40), whole=r.randint(0, 1))

def one(job):
    i, g = job; a, b = t / f'in{i}', t / f'out{i}'; a.write_bytes(file(g))
    r = subprocess.run([RUN, a, b], capture_output=True, text=True); out = b.read_bytes() if b.exists() else None
    a.unlink(); b.unlink(missing_ok=True); return g, (r.returncode, r.stdout.rstrip('\n'), out), expected(g)

r = random.Random(f'judged {seed}'); jobs = [*(made_up.case_r(r) for _ in range(count)), *made_up.fixed_r(), *(larger(r) for _ in range(6))]
done, wrong = collections.Counter(), 0
with tempfile.TemporaryDirectory() as t, concurrent.futures.ThreadPoolExecutor(3) as pool:
    t = pathlib.Path(t)
    for g, mine, other in pool.map(one, enumerate(jobs)):
        done[other[1] if other[0] else 'made'] += 1
        if mine != other:
            wrong += 1
            if wrong < 5: print('DIFFERS', mine[:2], other[:2], str(g)[:500])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {len(jobs)} differ'); sys.exit(wrong > 0)
