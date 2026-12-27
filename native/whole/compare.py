"""Compares the figures worked out from pixels with those of the page.
Usage: compare.py INPUTS CHAIN.json OUT.json"""
import json, pathlib, sys
inputs, chain, out = map(pathlib.Path, sys.argv[1:])
uids = json.loads((inputs / 'manifest.json').read_text())['watersheds']; old, new = json.loads(chain.read_text()), json.loads(out.read_text())
assert list(new) == uids and set(old) == set(uids), 'other watersheds'
cells = {}; bad = {}
def same(what, kind, a, b):
    assert len(a) == len(b), (what, kind, len(a), len(b)); d = sum(x != y for x, y in zip(a, b))
    cells[kind] = cells.get(kind, 0) + len(a); bad[kind] = bad.get(kind, 0) + d
    if d: print(what, kind, d, 'of', len(a), 'differ')
figures = ['sown', 'kharif', 'cropped', 'intensity', 'ofLargest', 'perLargest']
names = ['first', 'days', 'rain', 'runoff', 'et', 'known', 'change', 'storageKnown', 'storage']
for u in uids:
    n, o = new[u], old[u]; assert n['ok'] and len(n['drought']) == 9, (u, 'refused')
    same(u, 'crops', sum(n['crops'], []), [c[x] for c in o['crops'] for x in figures])
    for a, b in zip(n['drought'], o['drought'], strict=True):
        same(u, 'drought', a['labels'] + a['windows'] + [a['onset'], a['spell']], b['labels'] + b['windows'] + [b['onset'], b['drySpell']])
    for k, name in enumerate(['on', 'off']):
        if 'on' in n or 'off' in n:
            assert n[name]['ok'], (u, name, 'refused')
            same(u, 'runoff', n[name]['daily'], o['daily'][k])
            same(u, 'balance', sum(n[name]['balance'], []), [int(p[x]) for p in o[name] for x in names])
for k in cells: print(f'{k}: {len(uids)} watersheds, {cells[k]} figures, {bad[k]} differ')
sys.exit(any(bad.values()))
