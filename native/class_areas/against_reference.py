"""Compares the program with reference/class_areas, which another author wrote from the rule alone.
usage: against_reference.py [SEED] [COUNT]
Each case goes in as a table of figures, and each case of an entry a second time under the number of the entry. Cases with a
fault, at a limit and large ones are those of reference/class_areas/made_up.py. Words other than all and any, and numbers
such as 8.0, cannot be written and are left out. This is a test, not a proof."""
import copy, json, pathlib, random, subprocess, sys, tempfile
from collections import Counter
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / 'reference/class_areas'))
import areas, made_up
RUN = here.parent / 'build/class_areas_proof/run'
seed, count = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((1, 1), (2, 2000)))
def selection(s):
    word, tests = s; out = [{'all': 1, 'any': 2}[word], len(tests)]
    for j, ranges in tests: out += [j, len(ranges), *(v for q in ranges for v in q)]
    return out
def table(c):
    out = [0, len(c['fill']), *c['fill'], len(c['figures'])]
    for terms, below in c['figures']:
        out.append(len(terms))
        for w, s in terms: out += [w, *selection(s)]
        out += [0] if below is None else [1, *selection(below)]
    return out
def entry(kind):
    """The header of the entry, for a kind such as `table crops {...}`."""
    _, name, args = kind.split(' ', 2); a = json.loads(args)
    flat = [v for q in a.get('classes', []) for v in (q if isinstance(q, list) else (q, q))]; n = len(flat) // 2
    return {'streams': [[31]], 'gain_of_forest': [[201]], 'edge_of_forest': [[208]], 'trees_among_shrubs': [[211]], 'soil_health': [[241]],
            'tree_classes': [[214, ['', 'density', 'height', 'change'].index(a.get('which', ''))]], 'any_classes': [[337, n, *flat]],
            'any_classes_any_year': [[338, a.get('years'), n, *flat]],
            'crops': [[118, a.get('last'), len(a.get('wanted', [])), *a.get('wanted', [])]] + ([] if a.get('wanted') else [[117, a.get('last')]])}[name]
seen, wrong, figures = Counter(), Counter(), 0
r = random.Random(seed)
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t)
    def case(kind, c):
        global figures
        try: a = areas.class_areas(**c)
        except areas.Refused: a = None
        want = ['refused'] if a is None else [' '.join(map(str, [k, whole, *(v for f in fs for v in f)])) for k, (whole, fs) in enumerate(a, 1)]
        (t / 'pixels').write_text('\n'.join(' '.join(map(str, row)) for m in [c['ids'], *c['maps']] for row in m) + '\n')
        for head in [table(c)] + (entry(kind) if kind.startswith('table') else []):
            what = ('any table' if head[0] == 0 else f'entry {head[0]}') + (', refused' if a is None else '')
            (t / 'header').write_text(' '.join(map(str, [*head, c['W'], c['rows'], c['columns'], len(c['maps']), *c['a']])) + '\n')
            p = subprocess.run([RUN, t / 'header', t / 'pixels'], capture_output=True, text=True, check=True)
            seen[what] += 1; figures += 0 if a is None else 4 * sum(len(fs) for whole, fs in a if whole != areas.M)
            if p.stdout.split('\n')[:-1] != want:
                wrong[what] += 1
                if wrong[what] <= 3: print('DIFFERS', what, kind, str(c)[:500], '\n  reference', str(want)[:300], '\n  program  ', p.stdout[:300])
    for _ in range(count): case(*made_up.small_case(r))
    for why, change in made_up.faults(r):
        if why == 'word': break
        c = copy.deepcopy(made_up.free_case(r)[1]); change(c); case('fault', c)
    for kind, c in made_up.limits(r): case(kind, c)
    if seed == 1:
        for kind, c in made_up.large(r): case(kind, c)
print(f'seed {seed}: {sum(wrong.values())} differ, {figures} numbers', dict(wrong), dict(sorted(seen.items()))); sys.exit(bool(wrong))
