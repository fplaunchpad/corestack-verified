#!/usr/bin/env python3
"""draw.py TREE   Draws five proofs by lot. A folder is in the list when it is a direct child of native, its build.sh writes a file *contract.ml, and
experiments/coverage/reviews holds a folder of a first and of a second review for it. Left out: the five of the pilot of the fixed set, and the folders that finished.csv
of that pilot names as no proof of a calculation (joins and helpers)."""
import csv, pathlib, random, re, sys
SEED = 20261231; T = pathlib.Path(sys.argv[1]); P = T / 'experiments/fixed_set/pilot'
PILOT = {'villages', 'village_texts', 'gamma', 'indices', 'farm_crops'}
row = {r[0]: r for r in csv.reader(open(P / 'finished.csv'))}
folders = []
for d in sorted((T / 'native').iterdir()):
    b = d / 'build.sh'
    if not b.is_file(): continue
    if not re.search(r'>\s*\S*contract\.ml', b.read_text()): continue
    rs = {p.name for p in (T / 'experiments/coverage/reviews').glob(d.name + '_*')}
    second = {d.name + s for s in ('_2', '_2nd', '_2_2')}
    helper = d.name in row and row[d.name][1] == 'no' and 'review' not in ' '.join(row[d.name][2:])
    why = 'pilot' if d.name in PILOT else 'join or helper' if helper else 'no second review' if not rs & second else ''
    print(('out: ' + why) if why else 'in ', d.name)
    if not why: folders.append(d.name)
print(len(folders), 'in the list; seed', SEED); print('drawn, in this order:', *random.Random(SEED).sample(folders, 5))
