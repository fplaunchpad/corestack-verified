#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/report_texts/rule_1.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the ten sections, from that folder's generator, and one run of the program for all. REFERENCE is another folder with its
files, such as a copy with a mistake in it. Every number, reason and refusal is compared. A case in which the second program has lowered its limits is asked
without them, and counted: the proved program has the limits of the rule only, so most lists that are too long are not compared here. A name that the rule
does not know is the number 9 or a word. Watersheds with the thirteen figures of the published table are asked a second time, with that table in place of
their own. A kind of a figure that the rule does not know says how a line goes on, so the
proved program has "no question" there, 2, where the second has *Argument* or a reason before it; these are counted too."""
import collections, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/report_texts')); import made_up_1
PROGRAM = root / 'native/build/watershed_texts/watershed_texts'; assert len(made_up_1.KINDS) == 10
ANSWER = {k[0]: k[2] for k in made_up_1.KINDS}; REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}; OPS = ('=', '≠', '>', '<', '≥', '≤')

def option(v, *names): return names.index(v) if v in names else 'x' if v == '' else 9
def op(v): return OPS.index(v) + 1 if v in OPS else 'x' if v == '' else 9
def flat(cells): return [w for c in cells for w in c]
def fraction(cell): return ['M', 'M', cell[1]] if cell[0] == 'M' else [*cell[0], cell[1]]
def absent(l): return [0, 0] if l == 'absent' else [1, len(l), *flat(l)]
def of_kind(v): return fraction(v) if isinstance(v, list) and len(v) == 2 and isinstance(v[1], int) else [0, v] if isinstance(v, int) else [1, len(v), *flat(map(fraction, v))]

def words(n, c):
    if n == 3: return [op(c['op']), c['limit'], *c['quorum'], option(c['edge'], 'at_least', 'above'), option(c['gaps'], 'strict', 'skip'), *absent(c['members'])]
    if n == 4: return [*c['perimeter'], *c['area']]
    if n == 5: return [option(c['axis'], 'centre', 'single'), *c['centre_longitude'], *c['centre_latitude'], *c['longitude'], *c['latitude']]
    if n == 6: return [c['least'], c['top'], *absent(c['areas'])]
    if n == 7: return [option(c['on'], 'distance', 'divergence'), c['limit'], len(c['watershed']), len(c['tehsil']), *flat(c['watershed'] + c['tehsil'])]
    if n == 8: return [op(c['op']), c['limit'], len(c['parts']), *c['whole'], *flat(c['parts'])]
    if n == 9: return [c['weeks'], option(c['edge'], 'at_least', 'above'), option(c['gaps'], 'strict', 'skip'), c['limit'], option(c['ratio'], 'sums', 'years'), option(c['on'], 'percent', 'amount'), len(c['lines']), *flat(map(flat, c['lines']))]
    if n == 10: return [option(c['zero'], 'plus', 'own'), option(c['flat'], 'falling', 'own'), *c['balance'], *c['trend'], *c['aquifer'], *c['stage']]
    if n == 11:
        t = c['cells']; F = len(t[0]) if t else 1; Y = len(t[0][0]) if t and F else 1
        return [c['w'], option(c['filled'], 'nonzero', 'known'), option(c['years'], 'own', 'common'), len(t), F, Y, len(c['sums']), *(w for f in range(F) for y in range(Y) for z in t for w in z[f][y]), *(w for s in c['sums'] for w in (len(s), *s))]
    return [option(c['unknown'], 'open', 'fails'), len(c['watersheds']), len(c['kinds']), len(c['table']), *(option(k, 'one', 'any') for k in c['kinds']),
        *(w for p in c['table'] for w in (p['counted'], len(p['conditions']), *(v for f, o, limit in p['conditions'] for v in (f, op(o), *limit)))),
        *(w for z in c['watersheds'] for v in z for w in of_kind(v))]

def expected(n, a):
    if isinstance(a, dict) and 'refused' in a: return [REASONS[a['refused']]]
    if n == 3: return [0, *(w for k in ('n', 'k', 'h', 'share', 'enough') for w in a[k])]
    if n in (4, 5): return [0, *a]
    if n == 6: return [0, *(w for k in ('features', 'large', 'missing', 'cut') for w in a[k]), *a['places']]
    if n == 7: return [0, *a['differ'], *(w for l in ('watershed', 'tehsil') for k in ('largest', 'second', 'equal') for w in a[l][k])]
    if n == 8: return [0, *(w for k in ('sum', 'alert', 'rest', 'over') for w in a[k]), *flat(a['shares']), *a['share_of_sum'], *a['share_of_rest']]
    if n == 9: return [0, a['apart'], *(w for g in ('drought', 'other') for w in (a[g]['years'], *(v for k in ('mean_a', 'sign', 'mean_b', 'part', 'drop') for v in a[g][k]))), *(w for k in ('less', 'strong', 'percent', 'harder') for w in a[k])]
    if n == 10: return [0, *a['state'], *a['extraction']]
    if n == 11: return [0, *(w for y, f in zip(a['years'], a['figures'], strict=True) for w in (y, *f)), *flat(a['sums'])]
    return [0, *(w for z in a for w in (*(v for f, h in zip(z['patterns'], z['holding'], strict=True) for v in (*f, h)), z['intensity'], z['unknown']))]

done, asked, wrong = collections.Counter(), [], []
for kind, c, a in made_up_1.cases(seed, count):
    n = int(kind.split(' ')[0])
    if any(k.startswith('most_') for k in c):
        c = {k: v for k, v in c.items() if not k.startswith('most_')}; done['asked without lowered limits'] += 1
        try: a = ANSWER[kind](**c)
        except made_up_1.one.Refused as e: a = {'refused': e.reason}
    want = expected(n, a)
    if n == 12 and not set(c['kinds']) <= {'one', 'any'}: assert want[0]; want = [2]; done['12 patterns: a kind that the rule does not know'] += 1
    asked.append((kind, c, ' '.join(map(str, [n, *words(n, c)])), ' '.join(map(str, want))))
    if n == 12 and c['kinds'] == made_up_1.one.PUBLISHED_KINDS:
        c = {**c, 'table': made_up_1.one.published_table()}; done['12 patterns: the published table'] += 1
        try: a = ANSWER[kind](**c)
        except made_up_1.one.Refused as e: a = {'refused': e.reason}
        q = [120, option(c['unknown'], 'open', 'fails'), len(c['watersheds']), *(w for z in c['watersheds'] for v in z for w in of_kind(v))]
        asked.append((kind, c, ' '.join(map(str, q)), ' '.join(map(str, expected(n, a)))))
with tempfile.TemporaryDirectory(prefix='watershed-texts-') as d:
    IN, OUT = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; IN.write_text(''.join(q + '\n' for _, _, q, _ in asked))
    p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
    got = OUT.read_text().split('\n')[:-1]
assert len(got) == len(asked) == 10 * count + done['12 patterns: the published table'], (len(got), len(asked))
for (kind, c, q, want), g in zip(asked, got):
    done[f'{kind}: ' + ('answered' if want.split(' ')[0] == '0' else 'refused')] += 1
    if want != g: wrong.append((kind, c, want, g))
for kind, c, w, g in wrong[:4]: print(kind, '\n  asked    ', str(c)[:700], '\n  second   ', w[:300], '\n  proved   ', g[:300])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(len(wrong), 'of', len(asked), 'differ'); sys.exit(bool(wrong))
