"""Looks at the monthly greenness of the surveyed crops, and at CoRE Stack's classes by crop. Prints tables only."""
import pathlib, numpy as np
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'
CROP = {1: 'wheat', 2: 'mustard', 3: 'lentil', 4: 'fallow', 5: 'green pea', 6: 'sugarcane', 8: 'garlic', 9: 'maize', 13: 'gram', 14: 'coriander', 15: 'potato', 16: 'berseem', 36: 'rice'}
NAME = ['Odisha', 'Bihar', 'Rajasthan', 'Uttar Pradesh']
r = np.load(D / 'regions.npz'); f = np.load(D / 'fields.npz'); crop = dict(zip(f['field'].tolist(), f['crop'].tolist())); region = dict(zip(r['field'].tolist(), r['region'].tolist()))
m = np.load(D / 'earth_maps.npz'); u, first = np.unique(m['field'], return_index=True)
for j, v in enumerate(('v3', 'v4')):
    c = m['values'][:, j].astype(int); group = np.add.reduceat(np.stack([np.isin(c, [9, 10, 11]), c == 8, ~np.isin(c, [8, 9, 10, 11])], 1).astype(int), first)
    kind = group.argmax(1); print(f'\nCoRE Stack {v}, 2021-22: share of fields whose most frequent group is  second season (9, 10, 11) | single kharif (8) | not cropland')
    for k in range(4):
        for a, name in ((1, 'cropped'), (0, 'fallow')):
            s = np.array([region[i] == k and (crop[i] != 4) == bool(a) for i in u.tolist()]); print(f'  {NAME[k]:14}{name:8}{s.sum():5}  ' + ' '.join(f'{(kind[s] == q).mean():6.1%}' for q in range(3)))
p = D / 'earth_s2.npz'
if p.exists():
    e = np.load(p); n = e['names'].tolist(); red, nir = [e['values'][:, [n.index(q) for q in n if q.startswith(b + '_')]] for b in ('B4', 'B8')]; v = (nir - red) / (nir + red)
    months = [q[3:] for q in n if q.startswith('B4_')]; print('\nmedian greenness (NDVI) by month\n' + ' ' * 26 + ' '.join(q[2:].replace('_', '-') for q in months))
    for k in range(4):
        for c in sorted(set(crop.values()), key=lambda c: -list(crop.values()).count(c)):
            s = np.array([region[i] == k and crop[i] == c for i in e['field'].tolist()])
            if len(set(e['field'][s])) >= 20: print(f'  {NAME[k]:14}{CROP[c]:10}' + ' '.join(f'{np.nanmedian(v[s][:, t]):5.2f}' for t in range(12)))
