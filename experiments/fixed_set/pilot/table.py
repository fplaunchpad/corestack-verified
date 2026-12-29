#!/usr/bin/env python3
"""Makes results.csv and effects.csv, and prints the tables of the README.
    table.py FOLDER [FOLDER ...]    each FOLDER holds PROOF/KK_D.json, PROOF/effects_KK.json, PROOF/compare_KK.json and PROOF/base.json as run.py writes them
A result of a layer is: stopped, passed, types, gave up, or none (the proof has no such layer)."""
import csv, json, pathlib, re, sys
import plant
HERE = pathlib.Path(__file__).resolve().parent; PROOFS = 'villages village_texts gamma indices farm_crops'.split(); LAYERS = ('code', 'laws', 'words', 'examples', 'second program')
WITH_WORDS = ('village_texts', 'farm_crops')
# handover.ml of gamma holds the definition, the laws and the code: the function that is refused tells the layer
LAW_LINES = {'handover.ml': range(23, 97)}
def load(name):
    for d in sys.argv[1:]:
        f = pathlib.Path(d) / name
        if f.exists(): return json.loads(f.read_text())
    return None
def layer_of(s):
    if pathlib.Path(s['file']).name == 'handover.ml' and s['result'] != 'passed': return 'laws' if int(re.search(r'line (\d+)', s['message'])[1]) in LAW_LINES['handover.ml'] else 'code'
    return {'contract': 'words'}.get(s['layer'], s['layer'])
def told(m):
    a = re.search(r'File "([^"]+)", lines? (\d+)', m); e = re.search(r'(Error: .*|error: .*)', m); return (f'{a[1]}:{a[2]}: ' if a else '') + (e[1] if e else m.strip().splitlines()[0] if m.strip() else '')
def layers(r, second):
    steps = r['steps'] + r.get('lean', []); out = {}
    for y in ('code', 'laws', 'words'):
        mine = [s for s in steps if layer_of(s) == y]; bad = [s for s in mine if s['result'] != 'passed']; real = [s for s in bad if s['result'] == 'refused']; other = [s for s in bad if s['result'] != 'refused']
        res = 'stopped' if real else 'types' if any(s['result'] == 'types' for s in other) else 'gave up' if other else 'passed'
        if y == 'words' and r['proof'] not in WITH_WORDS: res = 'none'
        out[y] = (res, ' / '.join(pathlib.Path(s['file'].split()[-1]).name for s in real or other), told((real or other)[0]['message']) if bad else '', round(sum(s['seconds'] for s in mine), 1))
    bad = [t for t in r['tests'] if t['code']]; out['examples'] = ('stopped' if bad else 'passed', ' / '.join(t['name'] for t in bad), (bad[0]['first'] or bad[0]['last'] or [''])[0][:200] if bad else '', '')
    c = second; out['second program'] = ('stopped' if c['code'] else 'passed', '', (([x for b in c.get('both', [c]) for x in b.get('first') or []] or [x for b in c.get('both', [c]) if b.get('code') for x in b.get('last') or []] or [''])[0] if c['code'] else '')[:200], '')
    return out
def main():
    picks = {(r['proof'], int(r['kind'])): r for r in csv.DictReader(open(HERE / 'picks.csv'))}; rows, effects, table = [], [], {}
    for p in PROOFS:
        once = plant.load(p).ONCE
        for k in range(1, 13):
            pick = picks[p, k]
            if not int(pick['places']): continue
            e, c = load(f'{p}/effects_{k:02}.json'), load(f'{p}/compare_{k:02}.json'); effects.append((p, k, pick['name'], pick['mistake'], e['asked'], e['other'], *((str(e[n]) if e[n] is not None else '').strip() for n in ('smallest', 'right', 'wrong'))))
            for d in (1, 2, 3):
                r = load(f'{p}/{k:02}_{1 if d == 2 and k in once else d}.json'); L = layers(r, c); table[p, k, d] = (L, e['other'] > 0)
                for y in LAYERS: rows.append((p, k, pick['name'], d, 'yes' if d == 2 and k in once else '', 'yes' if e['other'] else 'none found', y, *L[y]))
    for name, head, body in (('results.csv', 'proof,kind,name,depth,same_as_depth_1,effect,layer,result,where,message,seconds', rows), ('effects.csv', 'proof,kind,name,mistake,asked,other,smallest,right,wrong', effects)):
        with open(HERE / name, 'w', newline='') as f: w = csv.writer(f, lineterminator='\n'); w.writerow(head.split(',')); w.writerows(body)
    short = dict(zip(LAYERS, 'CLWES')); print('one letter for each layer that stops it; ( ) no effect found; = planted once')
    for p in PROOFS:
        print(f'\n### {p}\n\n| Kind | Depth 1 | Depth 2 | Depth 3 |\n|---|---|---|---|')
        for k in range(1, 13):
            if (p, k, 1) not in table: print(f'| {k} | no place | no place | no place |'); continue
            cells = [''.join(short[y] if table[p, k, d][0][y][0] == 'stopped' else short[y].lower() + '?' if table[p, k, d][0][y][0] in ('types', 'gave up') else '' for y in LAYERS) or '-' for d in (1, 2, 3)]
            if k in plant.load(p).ONCE: cells[1] = '='
            print(f'| {k}{"" if table[p, k, 1][1] else " (no effect found)"} | ' + ' | '.join(cells) + ' |')
    # by layer: only mistakes with an effect, a mistake planted once is left out at depth 2 in the second count
    def counts(keep, title):
        print(f'\n{title}\n\n| Depth | Mistakes | ' + ' | '.join(LAYERS) + ' | nothing |\n|' + '---|' * (len(LAYERS) + 3))
        for d in (1, 2, 3):
            t = [(q, v[0]) for q, v in table.items() if q[2] == d and v[1] and keep(q)]; cell = []
            for y in LAYERS:
                s = [q for q, v in t if v[y][0] == 'stopped']; only = [q for q, v in t if v[y][0] == 'stopped' and all(v[z][0] != 'stopped' for z in LAYERS if z != y)]; have = sum(v[y][0] != 'none' for _, v in t); cell.append(f'{len(s)} of {have}, only {len(only)}')
            print(f'| {d} | {len(t)} | ' + ' | '.join(cell) + f' | {sum(all(v[y][0] != "stopped" for y in LAYERS) for _, v in t)} |')
    counts(lambda q: True, 'All with an effect'); counts(lambda q: q[1] not in plant.load(q[0]).ONCE, 'With an effect, code and definition apart'); counts(lambda q: q[1] in plant.load(q[0]).ONCE, 'With an effect, planted once')
    for p in PROOFS: counts(lambda q, p=p: q[0] == p, p)
    print('\nNo layer stops:', [q for q, v in table.items() if v[1] and all(v[0][y][0] != 'stopped' for y in LAYERS)])
    print('Only one layer:', [(q, y) for q, v in table.items() if v[1] for y in LAYERS if v[0][y][0] == 'stopped' and sum(v[0][z][0] == 'stopped' for z in LAYERS) == 1])
if __name__ == '__main__': main()
