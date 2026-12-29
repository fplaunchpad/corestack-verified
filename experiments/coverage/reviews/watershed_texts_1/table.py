"""The published table of pattern_spec.ml against block_patterns.json, number by number: table.py. The order of the figures is that of the conditions."""
import os
import json, re, pathlib
O = pathlib.Path(__file__).resolve().parent; C = pathlib.Path(os.environ['REPO']+'/.tools/core-stack-backend/dpr')
j = json.load(open(C/'utils/block_patterns.json')); HA = 10**8; want = []; fig = 0; kinds = []
OP = {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6}   # equal, not equal, above, below, at least, at most, as in the comments of the code
for cat, ps in j.items():
    for p in ps:
        c = [1 if cat != 'Socio-economic' else 0, len(p['values'])]
        for v in p['values']:
            fig += 1; t = v['type']; kinds.append(1 if t == 7 else 0)
            if t == 3: x = (1, v['trend'], 1)
            elif t == 4: x = (OP[v['comp_type']], int(v['percentage']), 100)
            elif t == 6: x = (5, 1, 1)                       # a line for the watershed
            elif v['comparison'] == 'Safe': x = (OP[v['comp_type']], 0, 1)
            else: x = (OP[v['comp_type']], v['comparison']*(HA if 'area_in_ha' in str(v['column']) else 1), 1)
            c += [fig, *x]
        want += c
text = (O/'base/native/watershed_texts/pattern_spec.ml').read_text(); body = re.sub(r'\(\*.*?\*\)', '', text[text.index('published (u'):text.index('let[@def] rec in_front')], flags=re.S)
got = [int(x.replace('_', '')) for x in re.findall(r'(-?[\d_]+)Z', body)]
print(len(got), 'numbers; equal:', got == [fig, sum(map(len, j.values()))] + kinds + want)
