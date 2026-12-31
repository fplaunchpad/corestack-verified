"""table.py: changes.csv and the counts, from the result of each change (out/PROOF/NAME.json)."""
import collections, csv, glob, json, math, pathlib, sys
S = pathlib.Path(__file__).resolve().parent.parent; PROOFS = ['places', 'completions', 'spei', 'pattern_engine', 'farm_water']
def tail(k, n, p): return sum(math.comb(n, i) * p**i * (1 - p)**(n - i) for i in range(k, n + 1))
def solve(f):
    a, b = 0.0, 1.0
    for _ in range(100): m = (a + b) / 2; a, b = (m, b) if f(m) else (a, m)
    return a
def interval(k, n): return (0.0 if k == 0 else solve(lambda p: tail(k, n, p) < .025)), (1.0 if k == n else solve(lambda p: 1 - tail(k + 1, n, p) > .025))
def main():
    why = json.load(open(S / 'why.json')) if (S / 'why.json').exists() else {}; rows = []; one = lambda s, n=200: ' '.join(str(s).split())[:n]
    for p in PROOFS:
        want = [x['name'] for x in json.load(open(S / f'tree/native/code_only/picked/{p}.json'))['picked']]; have = {json.load(open(f))['name']: json.load(open(f)) for f in glob.glob(str(S / f'out/{p}/*.json'))}
        for n in want:
            if n not in have: print('missing', n); continue
            y = have[n]; w = why.get(n, {}); d = y.get('differs', 'not built'); test = y.get('test') or ''
            shown = {'fresh': 'fresh question', 'build': "the build's examples"}.get(d) or (test if test else 'by hand' if w.get('by hand') else 'no effect found' if d == 'no' else d)
            f = S / 'out' / p / 'questions'; q = next(iter(f.glob(n + '.*')), None); q = q.read_bytes() if q else b''; asked = q[:400].decode() if q.isascii() and min(q, default=9) >= 9 else 'file of whole numbers of 8 bytes: ' + ' '.join(str(int.from_bytes(q[k:k + 8], 'little', signed=True)) for k in range(0, min(len(q), 480), 8))
            r, g = y.get('right', ''), y.get('wrong', ''); i = next((i for i, (a, b) in enumerate(zip(r, g)) if a != b), min(len(r), len(g))); i = max(0, i - 20) if len(r) > 150 else 0
            rows.append(dict(name=n, proof=p, where=y['part'], change=y['kind'], position=y['position'], file=y['file'] + '.ml', line=y['line'], function=y['function'] if y['function'] != ')' else 'main', before=one(y['old'], 160), after=one(y['text'] if y['kind'] != 'raise' else 'raise Exit', 160), proof_says={'total': 'refused (total)'}.get(y['proof_says'], y['proof_says']), stopped_in=y['at'].strip().rstrip(':').replace('File ', '').replace('"', '') if y['said'] else '', message=one(y['said'], 200), again=y.get('again', ''), other_answer=shown, asked=y.get('asked', ''), question=w.get('by hand') or (one(asked, 400) or ('an empty line' if q else 'an empty file') if y.get('question_bytes') != '' and 'question_bytes' in y else '') or (('the test says: ' + one(y['test_says'], 300) if len(y['test_says']) < 300 or p == 'completions' else 'the test says: ... ' + one(y['test_says'][-300:], 300)) if test else ''), question_bytes=y.get('question_bytes', ''), unchanged=w.get('unchanged') or one(r[i:], 150), changed=w.get('changed') or one(g[i:], 150), why=w.get('why', ''), found_by_tests=test + (' (no end)' if test and y.get('test_code') is None else '')))
    with open(S / 'changes.csv', 'w', newline='') as f: c = csv.DictWriter(f, rows[0].keys()); c.writeheader(); c.writerows(rows)
    def count(l):
        o = [r for r in l if r['other_answer'] not in ('no effect found', 'by hand') and not r['other_answer'].startswith('not')]; a = [r for r in l if r['proof_says'] == 'accepted']; b = [r for r in o if r['proof_says'] == 'accepted']
        return dict(changes=len(l), refused=sum(r['proof_says'] == 'refused' for r in l), total=sum(r['proof_says'] == 'refused (total)' for r in l), gave_up=sum(r['proof_says'] == 'gave up' for r in l), accepted=len(a), other=len(o), accepted_other=len(b), by_hand=sum(r['other_answer'] == 'by hand' and r['proof_says'] == 'accepted' for r in l), no_effect=len(l) - len(o), found=sum(bool(r['found_by_tests']) for r in o), refused_not_found=sum(not r['found_by_tests'] and r['proof_says'].startswith('refused') for r in o), interval='%.1f%% to %.1f%%' % tuple(100 * x for x in interval(len(b), len(o))) if o else '')
    for part in ('code', 'outside'):
        for p in [*PROOFS, None]: print(part, p or 'together', count([r for r in rows if r['where'] == part and p in (None, r['proof'])]))
    print('with outside', count(rows)); once = {}
    for r in rows:
        if r['where'] == 'code': once.setdefault((r['file'], r['line'], r['before'], r['after']), r)
    print('each text once', count(list(once.values()))); print('by change', {k: tuple(count([r for r in rows if r['where'] == 'code' and r['change'] == k])[z] for z in ('changes', 'other', 'accepted_other')) for k in dict.fromkeys(r['change'] for r in rows)})
    for r in rows:
        if r['proof_says'] in ('accepted', 'gave up') or not r['other_answer'] or r['other_answer'].startswith('not'): print(r['name'], '|', r['file'], r['line'], r['before'][:50], '=>', r['after'][:50], '|', r['proof_says'], '|', r['other_answer'], '|', r['unchanged'][:50], '/', r['changed'][:50], '|', r['found_by_tests'])
if __name__ == '__main__': main()
