#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/report_chains).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up questions of each of the sections 2 to 4, with their answers, from that folder's made_up.py, which runs as a program. REFERENCE is another folder
with its files, such as a copy with a mistake in it. Every number, reason and refusal is compared. First questions of each kind are broken on purpose, and
this has to show: one with an area below 0, and one that gets other figures when a known cell is one larger. An argument that is no word of the rule is asked as the number 9. It ends with 1 when an answer differs, a broken question does not show, or a
kind has fewer questions than asked for."""
import collections, json, os, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); REFERENCE = pathlib.Path(sys.argv[3] if len(sys.argv) > 3 else root / 'reference/report_chains').resolve(); PROGRAM = root / 'native/build/report_chains/report_chains'
REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}

def option(v, *names): return names.index(v) if v in names else 9
def flat(cells): return [w for c in cells for w in c]
def yearly(c): years = [y for _, y in c['watersheds']]; assert len({len(y) for y in years}) < 2; return len(c['watersheds']), len(years[0]) if years else 1
def in_years(c): return [w for area, years in c['watersheds'] for w in (*area, *(v for y in years for v in flat(y)))]
def land(c): return [2, 299, len(c['watersheds']), 0, option(c['gaps'], 'strict', 'skip'), option(c['absent'], 'missing', 'zero'), option(c['single'], 'both', 'kharif'), option(c['over'], 'parts', 'whole'), *(w for *three, shares in c['watersheds'] for w in (*flat(three), *flat(shares)))]
def drought(c):
    return [3, 317, *yearly(c), option(c['gaps'], 'strict', 'skip'), option(c['unknown'], 'open', 'fails'), c['weeks'], option(c['edge'], 'at_least', 'above'), option(c['later'], 'at_least', 'above'), c['often'], c['spell'], option(c['among'], 'all', 'one'), *in_years(c)]
def fish(c): return [4, 320, *yearly(c), option(c['gaps'], 'strict', 'skip'), option(c['unknown'], 'open', 'fails'), c['crit'], *c['limit'], option(c['dry'], 'out', 'zero'), *in_years(c)]
def spell(c): return [None, c[1], None, c[1]] if c[1] else [c[0][0], 0, c[0][1], 0]
ANSWERS = {
    'land': lambda a: [*flat(a['means']), *a['k'], *(w for f in a['farmland'] for w in flat(f))],
    'drought': lambda a: [*a['area'], *a['share'], *flat(a['years']), *a['k'], *(w for both, one, n, known, s in a['watersheds'] for w in (*both, *one, *n, known, *spell(s)))],
    'fish': lambda a: [*a['share'], *a['area'], *(w for s in a['watersheds'] for w in flat(s[:2])), a['k'], *(w for s in a['watersheds'] for w in flat(s[2:]))]}
KINDS = {'land': land, 'drought': drought, 'fish': fish}
def text(l): assert all(w is None or type(w) is int for w in l), l; return ' '.join('M' if w is None else str(w) for w in l)

def answers(lines):
    with tempfile.TemporaryDirectory(prefix='chains-', dir=os.environ.get('TMPDIR')) as d:
        IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(q + '\n' for q in lines)); p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True)
        assert p.returncode == 0, (p.returncode, p.stderr[-300:]); got = OUT.read_text().split('\n')[:-1]
    assert len(got) == len(lines), (len(got), len(lines)); return got
asked, done = [], collections.Counter()
for kind, words in KINDS.items():
    p = subprocess.run([sys.executable, '-B', REFERENCE / 'made_up.py', str(seed), str(count), kind, '--write'], capture_output=True, text=True, cwd=REFERENCE); assert p.returncode == 0, p.stderr[-400:]
    for c, a in map(json.loads, p.stdout.splitlines()):
        assert c['question'] == kind; want = [REASONS[a['refused']]] if 'refused' in a else [0, *ANSWERS[kind](a['answer'])]
        assert list(a) in (['refused'], ['answer']); asked.append((kind, c, text(words(c)), text(want))); done[kind, 'answered' if 'answer' in a else a['refused']] += 1
short = [k for k in KINDS if sum(n for (q, _), n in done.items() if q == k) < max(1, count) or not done[k, 'answered']]
if short: print('too few questions, or none that is answered:', *short); sys.exit(1)
# The first area of a question that is answered becomes -1, which no answer may hide.
for kind in KINDS:
    q, want = next((q, w) for k, _, q, w in asked if k == kind and w[:2] == '0 '); l = q.split(' '); first = {'land': 8, 'drought': 12, 'fish': 10}[kind]; l[first:first + 2] = '-1', '0'
    if answers([' '.join(l)]) == [want]: print('a question that is broken on purpose does not show:', kind); sys.exit(1)
    more = []
    for k, _, q, w in asked:
        l = q.split(' ')
        if k == kind and w[:2] == '0 ' and len(more) < 200: more += [(' '.join([*l[:i], str(int(l[i]) + 1), *l[i + 1:]]), w) for i in range(first, len(l), 2) if l[i] != 'M'][:4]
    if not any(g[:2] == '0 ' and g != w for (_, w), g in zip(more, answers([q for q, _ in more]))): print('no figure shows a cell that is one larger:', kind); sys.exit(1)
wrong = [(len(q), k, c, w, g) for (k, c, q, w), g in zip(asked, answers([q for _, _, q, _ in asked]), strict=True) if w != g]
for _, kind, c, w, g in sorted(wrong, key=lambda x: x[0])[:4]: print(kind, '\n  asked    ', json.dumps(c)[:900], '\n  second   ', w[:300], '\n  proved   ', g[:300])
print(', '.join(f'{k} {v} {n}' for (k, v), n in sorted(done.items()))); print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
