"""Compares the figures of the proved joins with those of ../web/chain.js, which check_chain.py
confirms with an independent program. Usage: compare.py INPUTS CHAIN.json OUT.json"""
import json, pathlib, sys
inputs, chain, out = map(pathlib.Path, sys.argv[1:])
uids = json.loads((inputs / 'manifest.json').read_text())['watersheds']; old, new = json.loads(chain.read_text()), json.loads(out.read_text())
assert len(new) == len(uids) == len(old); cells = bad = 0
def same(what, a, b):
    global cells, bad
    assert len(a) == len(b), (what, len(a), len(b)); d = sum(x != y for x, y in zip(a, b)); cells += len(a); bad += d
    if d: print(what, d, 'of', len(a), 'differ')
names = ['first', 'days', 'rain', 'runoff', 'et', 'known', 'change', 'storageKnown', 'storage']; figures = ['sown', 'kharif', 'cropped', 'intensity', 'ofLargest', 'perLargest']
for u, n in zip(uids, new):
    o = old[u]; assert len(n['drought']) == 9 and all(n['ok']) and all(d['ok'] for d in n['drought']), (u, 'refused')
    for k in 0, 1:
        same(f'{u} runoff {k}', n['daily'][k], o['daily'][k]); same(f'{u} balance {k}', sum(n[('on', 'off')[k]], []), [int(p[x]) for p in o[('on', 'off')[k]] for x in names])
    same(f'{u} crops', sum(n['crops'], []), [c[x] for c in o['crops'] for x in figures])
    for j in range(9): same(f'{u} drought {j}', n['drought'][j]['labels'] + n['drought'][j]['windows'] + [n['drought'][j]['onset'], n['drought'][j]['spell']], o['drought'][j]['labels'] + o['drought'][j]['windows'] + [o['drought'][j]['onset'], o['drought'][j]['drySpell']])
print(f'{len(uids)} watersheds, {cells} figures, {bad} differ'); sys.exit(bool(bad))
