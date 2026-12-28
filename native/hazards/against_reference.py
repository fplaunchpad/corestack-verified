#!/usr/bin/env python3
"""Compares the built program with reference/hazards, which another author wrote from the rule alone. A test, not a proof.

    against_reference.py [SEED] [COUNT]      needs build.sh first

COUNT cases of reference/hazards/made_up.py: pixels, balances and fire figures as lines of `run answers`, each map as a file of
`run areas`. Then the accepted pixels once more, as maps whose pixels come with their lists, against the results of the reference
added up by the reference. A line of `run areas` gives the results of a pixel year by year, so a map with lists of unequal
length for one pixel cannot be written, and is counted and left out. Of a refusal only that both refuse is compared, as the rule fixes no reason. The number of each kind is
printed, so that an empty comparison is seen."""
import collections, pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0, str(root / 'reference/hazards')); import hazards as h, made_up
RUN = root / 'native/build/hazards/run'; seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; count = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
ARGUMENTS = 'way edge spread start stop end reach fill latest always least'.split(); done, wrong = collections.Counter(), 0
def words(*l): return ' '.join(str(v) for x in l for v in ([len(x), *x] if isinstance(x, (list, tuple)) else [x]))
def pixel_words(a): return words(*(a[k] for k in ARGUMENTS), a['index'], a['tree'], a['green'])
def line(kind, a): return '1 ' + pixel_words(a) if kind == 'pixel' else words(2, a['years'], a['rain'], a['pet']) if kind == 'balance' else words(3, a['blank'], a['frp'], a['days'])
def flat(kind, x):
    if kind == 'balance': return list(x)
    if kind == 'fire': return [x['mean'], x['largest'], x['days']]
    years = zip(x['state'], x['resistance'], x['resilience'], x['resistance_class'], x['resilience_class'])
    return [*x['z'], *x['forest'], *x['period'], x['baseline'], x['normal_years'], *(v for y in years for v in y), *x['means']]
def table(x, end): return [[w, y + 1, *(v for k in ('resistance', 'resilience', 'state') for v in m[k][y])] for w, m in enumerate(x, 1) for y in range(end)]
def differ(what, a, got, want):
    global wrong; wrong += 1
    if wrong <= 5: print('DIFFERS', what, str(a)[:600], '\n  program  ', str(got)[:300], '\n  reference', str(want)[:300])
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t)
    def run(command, text):
        (t / 'in').write_text(text); r = subprocess.run([RUN, command, t / 'in', t / 'out'], capture_output=True, text=True); assert (r.returncode, r.stdout) == (0, 'done\n'), r
        return (t / 'out').read_text().splitlines()
    def compare_map(what, a, text, want, end):
        got = run('areas', text); done[what + (', refused' if want is None else '')] += 1
        if got[:1] and got[0].startswith('refused'): got = None
        else: got = [[int(v) for v in l.split()] for l in got]
        if got != (None if want is None else table(want, end)): differ(what, a, got, want)
    cases = [made_up.case(seed * 1_000_000 + i) for i in range(count)]; answers = [made_up.answer(k, a) for k, a in cases]; refused = lambda x: isinstance(x, dict) and 'refused' in x
    single = [i for i, (k, _) in enumerate(cases) if k != 'areas']; out = run('answers', '\n'.join(line(*cases[i]) for i in single) + '\n'); assert len(out) == len(single)
    for i, l in zip(single, out):
        k, a = cases[i]; x = answers[i]; done[k + (', refused' if refused(x) else '')] += 1; got = None if l.startswith('refused') else [int(v) for v in l.split()]
        if got != (None if refused(x) else flat(k, x)): differ(k, a, l, x)
    for (k, a), x in zip(cases, answers):
        if k != 'areas': continue
        if any(len({len(years) for years in p[2:]}) > 1 for p in a['pixels']): done['map of results, lists of unequal length, cannot be written'] += 1; continue
        # a pixel with results: watershed, area, 0, the number of years, and state and both classes of each year
        text = f"{a['watersheds']} {a['end']}\n" + ''.join(words(p[0], p[1], 0, len(p[2]), *(v for y in zip(*p[2:]) for v in y)) + '\n' for p in a['pixels'])
        compare_map('map of results', a, text, None if refused(x) else x, a['end'])
    r = random.Random(seed); by_end = collections.defaultdict(list)
    for (k, a), x in zip(cases, answers):
        if k == 'pixel' and not refused(x): by_end[a['end']].append((a, x))
    for end, l in by_end.items():
        for i in range(0, len(l), 25):
            W = r.randint(1, 6); part = [(r.randint(0, W), r.choice([r.randint(1, 10**11), 9_000_000, 5_000]), a, x) for a, x in l[i:i + 25]]
            compare_map('map of lists', None, f'{W} {end}\n' + ''.join(f'{w} {area} 1 {pixel_words(a)}\n' for w, area, a, _ in part),
                h.areas(end, W, [(w, area, x['state'], x['resistance_class'], x['resilience_class']) for w, area, _, x in part]), end)
print(f'seed {seed}: {wrong} differ; {dict(sorted(done.items()))}'); sys.exit(wrong > 0)
