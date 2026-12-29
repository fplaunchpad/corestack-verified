#!/usr/bin/env python3
"""Picks one place for each kind of each proof that has a list below places/, in the order of the draw, with the generator that drew the proofs.
    picks.py [ROOT]     with ROOT, a copy of the commit, each place is looked up: its text has to stand at its line."""
import csv, pathlib, sys
from draw import drawn, HERE
NAMES = ['', 'limit takes in', 'off by one', 'missing as 0', 'missing passed over', 'first or last', 'one place off', 'exchanged', 'rounding', 'unit', 'tie', 'wrong whole', 'twice or once']
def places(proof):
    f = HERE / 'places' / (proof + '.txt'); return [dict(zip(('kind', 'file', 'line', 'text', 'mistake'), l.split('|', 4))) for l in f.read_text().splitlines() if l and l[0] != '#']
def picked():
    g, five, _ = drawn()
    for proof in five:
        if not (HERE / 'places' / (proof + '.txt')).exists(): return
        order = (HERE / 'places' / (proof + '.txt')).read_text().split('order: ')[1].split('\n')[0].split()
        for kind in range(1, 13):
            l = sorted((p for p in places(proof) if int(p['kind']) == kind), key=lambda p: (order.index(p['file']), int(p['line'])))      # stable: places of one line stay as listed
            yield proof, kind, len(l), g.choice(range(len(l))) if l else None, l
if __name__ == '__main__':
    root = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else None
    w = csv.writer(sys.stdout, lineterminator='\n'); w.writerow(['proof', 'kind', 'name', 'places', 'picked', 'file', 'line', 'text', 'mistake'])
    for proof, kind, n, k, l in picked():
        for p in l:
            assert root is None or p['text'] in (root / 'native' / proof / p['file']).read_text().splitlines()[int(p['line']) - 1], p
        p = l[k] if l else dict(file='', line='', text='', mistake='no place'); w.writerow([proof, kind, NAMES[kind], n, '' if k is None else k + 1, p['file'], p['line'], p['text'], p['mistake']])
