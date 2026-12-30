#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/pattern_engine).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up questions of each of the kinds patterns, published, refused and two faults with their answers, from that folder's made_up.py, which runs as a
program. REFERENCE is another folder with its files, such as a copy with a mistake in it. COUNT / 10 questions of a middle size, up to 60 watersheds, 60 figures
and 40 patterns, are made here and answered by its pattern_engine.py. Every state, reason and number is compared. First questions are broken on purpose, and
this has to show: one with crit below 0, and one that gets another answer when a word is one larger. An argument that is no word of the rule is asked as the
number 9. It ends with 1 when an answer differs, a broken question does not show, or there are fewer questions than asked for. A text of a name that has a
reason beside it has no words in the format, and such questions are counted and left out."""
import collections, json, os, pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); REFERENCE = pathlib.Path(sys.argv[3] if len(sys.argv) > 3 else root / 'reference/pattern_engine').resolve(); PROGRAM = root / 'native/build/pattern_engine/pattern_engine'
REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}; KINDS = ('mean', 'trend', 'part', 'total', 'years', 'there', 'name', 'village'); LIMIT = 600

def option(v, *names): return names.index(v) if v in names else 9
def layer(rows, one): return [0] if rows is None else [1, len(rows), *(w for r in rows for w in one(*r))]
def column(c): return [c['years'], *(w for r in c['rows'] for cell in r for w in cell)]
class Unsaid(Exception): pass  # the format has no way to write this
def name(s, why):
    if s is not None and why != 0: raise Unsaid
    return [0, why] if s is None else [1, len(s), *(ord(c) if isinstance(c, str) else c for c in s)]
def figure(f):
    kind = option(f['kind'], *KINDS) + 1; extra = f['limit'] if kind == 5 else option(f['table'], 'aquifer', 'groundwater') if kind == 7 else 0; return [kind, option(f['gaps'], 'strict', 'skip'), extra, len(f['columns']), *f['columns']]
def words(q):
    return [5, 315, q['W'], option(q['unknown'], 'open', 'fails'), option(q['unrated'], 'stressed', 'blank'), q['crit'], *(len(q[k]) for k in ('columns', 'names', 'values', 'figures', 'patterns')), *(w for c in q['columns'] for w in column(c)), *(w for c in q['names'] for s in c for w in name(*s)),
        *layer(q['lists'], lambda k, l: [k, None] if l is None else [k, len(l), *l]), *(w for v in q['values'] for w in layer(v, lambda k, a: [k, a])), *(w for f in q['figures'] for w in figure(f)),
        *(w for counted, l in q['patterns'] for w in [counted, len(l), *(w for f, sign, (up, down) in l for w in (f, option(sign, '', '=', '≠', '>', '<', '≥', '≤'), up, down))])]
def line(q):
    """A number of watersheds that is out of its range is looked at alone, so nothing else of such a question has to be there."""
    if not (type(q['W']) is int and 0 <= q['W'] <= 100_000): return [5, 315, q['W']]
    return words(q)
def answer(a): return [0, *(w for states, holds, *two in a['watersheds'] for w in (*(w for s, k in zip(states, holds, strict=True) for w in (*s, k)), *two)), *(w for p in a['patterns'] for w in p)]
def text(l): assert all(w is None or type(w) is int for w in l), l; return ' '.join('M' if w is None else str(w) for w in l)

def answers(lines):
    with tempfile.TemporaryDirectory(prefix='engine-', dir=os.environ.get('TMPDIR')) as d:
        IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(q + '\n' for q in lines)); p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True, timeout=LIMIT)
        assert p.returncode == 0, (p.returncode, p.stderr[-300:]); got = OUT.read_text().split('\n')[:-1]
    assert len(got) == len(lines), (len(got), len(lines)); return got
asked, done, unsaid = [], collections.Counter(), 0
for kind in ('patterns', 'published', 'refused', 'two faults'):
    p = subprocess.run([sys.executable, '-B', REFERENCE / 'made_up.py', str(seed), str(count), kind, '--write'], capture_output=True, text=True, cwd=REFERENCE, timeout=LIMIT); assert p.returncode == 0, p.stderr[-400:]; before = len(asked) + unsaid
    for c, a in map(json.loads, p.stdout.splitlines()):
        assert c['question'] == 'patterns' and list(a) in (['refused'], ['answer'])
        try: asked.append((c, text(line(c)), text([REASONS[a['refused']]] if 'refused' in a else answer(a['answer'])))); done['answered' if 'answer' in a else a['refused']] += 1
        except Unsaid: unsaid += 1
    if len(asked) + unsaid - before < max(1, count): print('too few questions of the kind', kind); sys.exit(1)
if not done['answered'] or 20 * unsaid > len(asked) or count >= 100 and any(not done[r] for r in REASONS): print('no question that is answered, none of a refusal, or too many left out'); sys.exit(1)
# Questions of a middle size, larger than those of made_up.py: they are made here, and the second program answers them.
def middle(r):
    pick = lambda *l: r.choice(l); W, years = r.randint(20, 60), pick(5, 12, 30); F = r.randint(20, 60); holes = pick(0, .05, .3); near = pick(5, 100, 10 ** 14)
    cell = lambda: [None, r.randint(1, 5)] if r.random() < holes else [near - r.randint(0, min(9, near)) if r.random() < .5 else r.randint(0, near), 0]
    columns = [{'years': y, 'rows': [[cell() for _ in range(y)] for _ in range(W)]} for y in [years] * 8 + [1] * 3]; seats = [[v, None if r.random() < holes else r.randint(0, 9)] for v in range(1, 200)]; figures = []
    for _ in range(F):
        k = pick(*KINDS); n = {'part': 2, 'total': r.randint(1, 11), 'years': r.randint(1, 8)}.get(k, 1); f = {'kind': k, 'gaps': pick('strict', 'skip', 'skip'), 'columns': r.sample(range(9, 12) if k == 'there' else [1, 2] if k in ('name', 'village') else range(1, 12 if k == 'total' else 9), n)}
        figures.append(f | ({'limit': n * near * pick(1, 2) // 2} if k == 'years' else {'table': pick('aquifer', 'groundwater')} if k == 'name' else {}))
    limit = lambda k: [pick(1, 9, 10), 10] if k == 'part' else [near * pick(1, 2, 3) // 2, 1] if k in ('mean', 'total') else [r.randint(-1, 6), 1]
    condition = lambda i: [i, pick('=', '≠', '>', '<', '≥', '≤', '>', '≥', '≤'), limit(figures[i - 1]['kind'])]
    return {'question': 'patterns', 'W': W, 'unknown': pick('open', 'open', 'fails'), 'unrated': pick('stressed', 'blank'), 'crit': pick(384_145_882, 0), 'columns': columns, 'names': [[[None, 4] if r.random() < holes else [pick('Safe', 'critical', 'Not Assessed', 'hard rock', 'Alluvium'), 0] for _ in range(W)] for _ in range(2)],
        'lists': [[w, r.sample(range(1, 200), r.randint(0, 40))] for w in range(1, W + 1) if r.random() > holes / 3], 'values': [seats, r.sample(seats, 150)], 'figures': figures, 'patterns': [[r.randint(0, 1), [condition(r.randint(1, F)) for _ in range(pick(1, 1, 2, 3, 5))]] for _ in range(r.randint(10, 40))]}
r = random.Random(seed); large = [middle(r) for _ in range(max(2, count // 10))]
p = subprocess.run([sys.executable, '-B', '-c', 'import json, sys, pattern_engine as p\nfor l in sys.stdin: print(json.dumps(p.answer(json.loads(l))))'], input='\n'.join(map(json.dumps, large)), capture_output=True, text=True, cwd=REFERENCE, timeout=LIMIT); assert p.returncode == 0, p.stderr[-400:]
for c, a in zip(large, map(json.loads, p.stdout.splitlines()), strict=True): asked.append((c, text(words(c)), text(answer(a['answer'])))); done['of middle size'] += 1
good = [(q, w) for _, q, w in asked if w[:2] == '0 ']; l = good[0][0].split(' '); l[5] = '-1'
if answers([' '.join(l)]) != ['11']: print('a question that is broken on purpose does not show'); sys.exit(1)
more = [(' '.join([*l[:i], str(int(l[i]) + 1), *l[i + 1:]]), w) for q, w in good[:100:2] for l in [q.split(' ')] for i in range(12, len(l), 7) if l[i] != 'M']
if not any(g[:2] == '0 ' and g != w for (_, w), g in zip(more, answers([q for q, _ in more]))): print('no answer shows a word that is one larger'); sys.exit(1)
wrong = [(len(q), c, w, g) for (c, q, w), g in zip(asked, answers([q for _, q, _ in asked]), strict=True) if w != g]
for _, c, w, g in sorted(wrong, key=lambda x: x[0])[:4]: print('  asked    ', json.dumps(c)[:900], '\n  second   ', w[:300], '\n  proved   ', g[:300])
print(', '.join(f'{k} {n}' for k, n in sorted(done.items()))); print(unsaid, 'left out,', len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
