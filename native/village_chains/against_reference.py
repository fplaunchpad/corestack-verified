#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/report_chains).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up questions of each of the sections 5 to 8, with their answers, from that folder's made_up.py, which runs as a program. REFERENCE is another folder
with its files, such as a copy with a mistake in it. Every number, reason and refusal is compared. First questions of each kind are broken on purpose, and
this has to show: one with a number far below its range, and some with another number in the same place, of which one has to get other figures. An argument that is no
word of the rule is asked as the number 9. It ends with 1 when an answer differs, a broken question does not show, or a kind has fewer questions than asked for."""
import collections, copy, json, os, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model as m
seed, count = int(sys.argv[1]), int(sys.argv[2]); REFERENCE = pathlib.Path(sys.argv[3] if len(sys.argv) > 3 else root / 'reference/report_chains').resolve(); PROGRAM = root / 'native/build/village_chains/village_chains'
REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}

def option(v, *names): return names.index(v) if v in names else 9
def skip(v): return option(v, 'strict', 'skip')
def absent(v): return option(v, 'missing', 'zero')
def limits(l): return [*l[:2], option(l[2], 'in', 'out')]
def works(c):
    F = {len(v[3]) for v in c['villages']}; assert len(F) < 2
    return m.works(skip(c['gaps']), absent(c['absent']), limits(c['irrigation']), limits(c['works']), c['villages'], F.pop() if F else 1)
def services(c): return m.services(skip(c['far']), skip(c['near']), c['le'], c['lh'], c['villages'])
def settlements(c): return m.settlements(skip(c['gaps']), c['records'])
def villages(c):
    by = option(c['by'], 'villages', 'works'); data = c['data']
    if by != 1 and data is not None: data = [(k, v if isinstance(v, list) else [v]) for k, v in data]
    F = c.get('F', 1) if by else 1
    if data is not None: assert all(len(v) == F for _, v in data), c
    return m.villages(by, option(c['op'], None, '=', '≠', '>', '<', '≥', '≤'), c['limit'], skip(c['gaps']), option(c['unknown'], 'open', 'fails'), absent(c['absent']), c['W'], F, c['asked'], c['lists'], data)
KINDS = {'works': works, 'services': services, 'settlements': settlements, 'villages': villages}
def flat(cells): return [w for c in cells for w in c]
ANSWERS = {
    'works': lambda a: [w for score, c, s, d, t, total, k in a['villages'] for w in (*score, *c, s[0], *d, t[0], *total, k)],
    'services': lambda a: [w for ds, c, s, ks in a['villages'] for w in (*flat(ds), *c, s[0], *ks)],
    'settlements': lambda a: [w for first, n, total, k in a['groups'] for w in (first, n, *total, k)],
    'villages': lambda a: [*flat(a['marks']), *a['numbers'], a['without'], *(w for f, k, n in a['villages'] for w in (*f, k, n))]}
# The score has the reason of its class, which the answer of the proved program gives once.
def alike(kind, a): return all(v[2][1] == v[1][1] and v[4][1] == v[3][1] for v in a['villages']) if kind == 'works' else all(v[2][1] == v[1][1] for v in a['villages']) if kind == 'services' else True
def text(l): assert all(w is None or type(w) is int for w in l), l; return ' '.join(str(m.M if w is None else w) for w in l)

def answers(lines):
    with tempfile.TemporaryDirectory(prefix='chains-', dir=os.environ.get('TMPDIR')) as d:
        IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(q + '\n' for q in lines)); p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True)
        assert p.returncode == 0, (p.returncode, p.stderr[-300:]); got = OUT.read_text().split('\n')[:-1]
    assert len(got) == len(lines), (len(got), len(lines)); return got
def broken(kind, c, v):
    """The question with [v] in place of its first number, or None when it has none."""
    c = copy.deepcopy(c)
    if kind == 'works': c['villages'][0][3][0] = [v, 0]
    elif kind == 'services': c['villages'][0][0] = [v, 0]
    elif kind == 'settlements' and c['records']: c['records'][0][2] = [v, 0]
    elif kind == 'villages' and c['data']: k, l = c['data'][0]; c['data'][0] = [k, [v, *l[1:]] if isinstance(l, list) else v]
    else: return None
    return c
asked, done = [], collections.Counter()
for kind, words in KINDS.items():
    p = subprocess.run([sys.executable, '-B', REFERENCE / 'made_up.py', str(seed), str(count), kind, '--write'], capture_output=True, text=True, cwd=REFERENCE); assert p.returncode == 0, p.stderr[-400:]
    for c, a in map(json.loads, p.stdout.splitlines()):
        assert c['question'] == kind; assert list(a) in (['refused'], ['answer']) and ('refused' in a or alike(kind, a['answer'])), a
        want = [REASONS[a['refused']]] if 'refused' in a else [0, *ANSWERS[kind](a['answer'])]; asked.append((kind, c, text(words(c)), text(want))); done[kind, 'answered' if 'answer' in a else a['refused']] += 1
short = [k for k in KINDS if sum(n for (q, _), n in done.items() if q == k) < max(1, count) or not done[k, 'answered']]
if short: print('too few questions, or none that is answered:', *short); sys.exit(1)
for kind, words in KINDS.items():
    good = [(c, w) for k, c, _, w in asked if k == kind and w[:2] == '0 ']; low = next(q for c, _ in good if (q := broken(kind, c, -10 ** 15)))
    if answers([text(words(low))]) != ['13']: print('a number below its range does not show:', kind); sys.exit(1)
    more = [(text(words(q)), w) for c, w in good[:300] for v in (0, 7, 10 ** 6) if (q := broken(kind, c, v))]
    if not any(g[:2] == '0 ' and g != w for (_, w), g in zip(more, answers([q for q, _ in more]))): print('no figure shows a number that is another one:', kind); sys.exit(1)
wrong = [(len(q), k, c, w, g) for (k, c, q, w), g in zip(asked, answers([q for _, _, q, _ in asked]), strict=True) if w != g]
for _, kind, c, w, g in sorted(wrong, key=lambda x: x[0])[:4]: print(kind, '\n  asked    ', json.dumps(c)[:900], '\n  second   ', w[:300], '\n  proved   ', g[:300])
print(', '.join(f'{k} {v} {n}' for (k, v), n in sorted(done.items()))); print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
