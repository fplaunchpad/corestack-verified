"""Compares the program with reference/overlaps, which another author wrote from the rule alone.
usage: against_reference.py [SEED] [COUNT]    COUNT cases of each of the eleven kinds
Refusals are compared as refusals of a run or of a shape, not by their reason. This is a test, not a proof."""
import math, pathlib, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
here = pathlib.Path(__file__).resolve().parent; sys.path[:0] = [str(here.parents[1] / 'reference/overlaps')]
import made_up
seed, count = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((1, 1), (2, 100)))
yes = {True: 'yes', False: 'no'}
STAGE = {'Safe': 1, 'Critical': 2, 'Over Exploited': 3}

def whole(v): return v is None or isinstance(v, (int, Fraction)) and not isinstance(v, bool)
def text(kind, shapes, c):
    """The input of the program, or None where the format has no word for the input."""
    parts = [s for s in shapes]; layer = c.get('layer', []); polygons = c.get('polygons', []); lines = []
    maps = c['maps'] if 'maps' in c else [c['values']] if 'values' in c else []
    places = [v for s in parts + [p[0] for p in [*layer, *polygons]] for part in s for ring in part for p in ring for v in p] + list(c.get('grid', []))
    if not all(isinstance(v, (int, Fraction)) for v in places): return None
    if any(len(row) != len(m[0]) for m in maps for row in m): return None
    u = math.lcm(1, *(Fraction(v).denominator for v in places)); q = lambda v: str(int(Fraction(v) * 100 * u))
    def shape(s):
        for part in s:
            lines.append('part'); lines.extend('ring ' + ' '.join(q(v) for p in ring for v in p) for ring in part)
    part = lambda v: '{0.numerator} {0.denominator}'.format(Fraction(v))
    if any(k in c and not isinstance(c[k], (int, Fraction)) for k in ('enough', 'least', 'known')): return None
    name = {'shares': 'shares', 'villages': 'villages', 'zone of an area': 'largest 0 1', 'zones of a tehsil': 'list 1 1000'}.get(kind) or {
        'largest': lambda: 'largest ' + part(c['enough']), 'list': lambda: 'list ' + part(c['least']), 'yield': lambda: 'yield ' + part(c['known']), 'rocks': lambda: f"rocks {c['alluvium']} by-{c['by']}",
        'extraction': lambda: 'stage ' + part(c['enough']), 'mean': lambda: 'mean ' + part(c['enough']), 'intensity': lambda: f"intensity {part(c['enough'])} gap-{c['gap']}"}[kind]()
    lines.append(f"{name} {c['surface']} {u}")
    for s, k in layer: lines.append(f'polygon {k}'); shape(s)
    for p in polygons:
        n = (-1 if p[1] is None else p[1] if p[1] >= 0 else -2) if kind == 'yield' else STAGE.get(p[1], 0)
        if kind == 'yield' and p[1] == -1: return None
        lines.append(f'polygon {n}'); shape(p[0])
    for s in parts: lines.append('shape'); shape(s)
    for m in maps:
        per = math.lcm(1, *(Fraction(v).denominator for row in m for v in row if v is not None)) if kind == 'mean' else 1
        lines.append(f"map {' '.join(map(q, c['grid']))} {len(m)} {len(m[0]) if m else 0} {per}")
        lines += ['row ' + ' '.join(str(int(-1 if v is None else v * per)) for v in row) for row in m]
    return '\n'.join(lines) + '\n'
N = lambda w: None if w == '-' else int(w)
def told(kind, lines, a, c):
    """The lines that the answer of the reference has to give, for one shape."""
    d = '-'; g = lambda v: d if v is None else str(v)
    if 'refused' in a: return None
    key = lambda name, k: f"{name} {k['key']} {g(k['area'])} {g(k['share'])}"
    if kind == 'shares': return [f"area {g(a['area'])}"] + [key('key', k) for k in a['keys']] + [f"open {a['open']}", f"double {a['double']}"]
    if kind == 'villages': return None if a['area m2'] is None else [f"area {a['area m2']}"] + [f'village {k} {v}' for k, v in a['pairs m2']] + [f"double {a['double']}"]
    if kind in ('list', 'zones of a tehsil'): return [key('key', k) for k in a['list']]
    if kind in ('largest', 'zone of an area'):
        t = a['largest']; return ['none'] if t is None else [key('largest', t)] + ['tie ' + yes[t['tie']], 'enough ' + yes[t['enough']]]
    if kind == 'yield': return [f"whole {a['whole']}", f"known {a['known share']}", f"over-known {g(a['known part'])}", f"double {a['double']}"]
    if kind == 'rocks': return [key('rock', k) for k in a['rocks']] + [f"none {a['none']}", f"double {a['double']}"] + ['tie ' + yes[a['tie']]] * (a['dominant'] is not None) + ['class ' + {'No Data': 'no-data', 'Alluvium': 'alluvium', 'Hard-Rock': 'hard-rock'}[a['class']]]
    if kind == 'extraction': return [f"class {STAGE.get(a['class'], 0)}"] + (['tie ' + yes[a['tie']], f"polygon {a['polygon']} {g(a['area'])} {a['share']}"] if a['polygon'] else [])
    if kind == 'mean': return [f"known {a['known share']}", f"mean {g(a['mean'])}"]
    return [f"year {t} {y['known share']} {g(y['E share'])} {g(y['intensity'])}" for t, y in enumerate(a['years'], 1)]
def run(t):
    with tempfile.NamedTemporaryFile('w', suffix='.txt') as f: f.write(t); f.flush(); return subprocess.run([here.parent / 'build/overlaps_proof/run', f.name], capture_output=True, text=True, timeout=120).stdout.splitlines()
if __name__ == '__main__':
    seen, wrong = Counter(), []; cases = list(made_up.cases(seed, count, Counter())); texts = [text(k, s, c) for k, s, c, _ in cases]
    with ThreadPoolExecutor(2) as pool: got = list(pool.map(lambda t: None if t is None else run(t), texts))
    for (kind, shapes, c, answers), t, mine in zip(cases, texts, got):
        if t is None: seen['not in the format'] += 1; continue
        if isinstance(answers, dict): right = 'run refused'
        elif kind == 'villages' and c['surface'] == 'degrees': seen['villages in degrees'] += 1; continue
        else: right = [told(kind, None, a, c) for a in answers]
        if mine[:1] and mine[0].startswith('refused'): have = 'run refused'
        else:
            have = [[] for _ in shapes]
            for l in mine: n, rest = l.split(' ', 1); have[int(n) - 1].append(rest)
            have = [None if h[:1] and h[0].startswith('refused') else h for h in have]
            if kind in ('rocks', 'extraction', 'villages', 'list', 'zones of a tehsil', 'largest', 'zone of an area'):
                skip = {'rocks': ('area', 'dominant'), 'villages': ('open', 'none'), 'list': ('none',), 'zones of a tehsil': ('none',), 'extraction': ('none', 'enough')}.get(kind, ())
                have = [h and [' '.join(l.split()[:3]) if kind == 'villages' else l for l in h if l.split()[0] not in skip] for h in have]
        same = right == have if isinstance(right, str) or isinstance(have, str) else [r if r is None else sorted(r) for r in right] == [h if h is None else sorted(h) for h in have]
        seen[f'{kind}, ' + ('run refused' if isinstance(right, str) else 'answered')] += 1
        if not same: wrong.append((kind, right, have, mine[:3], t))
    print(f'seed {seed}: {len(wrong)} differ of {len(cases)};', dict(seen))
    shown = Counter()
    for w in wrong:
        shown[w[0]] += 1
        if shown[w[0]] <= 1: print(*(str(x)[:700] for x in w), sep='\n  ')
    sys.exit(bool(wrong))
