"""Which of the 41 curves takes the missed winter crops, on which dates the choice falls, and how well simple measures of the winter part mustard from fallow. Reads the files of mustard.py. Prints tables."""
import json, numpy as np, mustard as m
from scipy.stats import rankdata
q = [x for x in json.load(open(m.D / 'clusters.json')) if x['class'] != 12]; V = np.array([[x[f'{k}_gapfilled_NDVI_lsc'] for k in range(23)] for x in q]); C = np.array([x['class'] for x in q]); one = np.flatnonzero(C == 8); two = np.flatnonzero(C != 8)
maps = np.load(m.D / 'earth_maps.npz'); lab = dict(zip(maps['pixel'].tolist(), np.isin(maps['values'].astype(int), [8, 9, 10, 11]).all(1))); day = [str(np.datetime64(m.START) + np.timedelta64(16 * k, 'D'))[5:] for k in range(23)]
def auc(a, b): r = rankdata(np.concatenate([a, b])); return (r[:len(a)].sum() - len(a) * (len(a) + 1) / 2) / len(a) / len(b)
for n in ('qa60', 'both'):
    s = np.load(m.D / f'mustard_{n}.npz'); keep = np.array([lab[i] for i in s['pixel'].tolist()]); v = s['values'][keep].astype(float); c = np.array([m.crop[k] for k in s['field'][keep].tolist()]); e = (v[:, None] - V[None]) ** 2; d = e.sum(2); near1, near2 = one[d[:, one].argmin(1)], two[d[:, two].argmin(1)]; margin = d[:, one].min(1) - d[:, two].min(1); miss = margin < 0
    print(f'\n== {n}: curves of the missed mustard fields (class 8), numbered as in clusters.json:', dict(zip(*[a.tolist() for a in np.unique(near1[miss & (c == 2)], return_counts=True)])), '; nearest curve with a winter crop for them:', dict(zip(*[a.tolist() for a in np.unique(near2[miss & (c == 2)], return_counts=True)])))
    i = np.arange(len(v)); push = e[i, near1] - e[i, near2]; w = miss & (c == 2); print('   date       ' + ' '.join(day)); print('   pull to 8  ' + ' '.join(f'{-x:5.2f}' for x in push[w].mean(0)) + '   (positive: this date speaks for no winter crop, mean over the missed mustard fields)')
    print('   the field  ' + ' '.join(f'{x:5.2f}' for x in np.median(v[w], 0))); print('   its curve 8' + ' '.join(f'{x:5.2f}' for x in V[near1[w]].mean(0))); print('   winter one ' + ' '.join(f'{x:5.2f}' for x in V[near2[w]].mean(0)))
    peak = v[:, 14:17].max(1); low = v[:, 8:11].min(1); part = np.arange(8, 19); dw = e[:, :, part].sum(2); mw = dw[:, one].min(1) - dw[:, two].min(1); part2 = [k for k in part if k not in (12, 13)]; dx = e[:, :, part2].sum(2); mx = dx[:, one].min(1) - dx[:, two].min(1)
    print(f'   {"measure":44}wheat/fallow AUC  mustard/fallow AUC | called no winter crop: wheat mustard fallow')
    for name, x, t in (('its rule: all 23 dates', margin, 0), ('its rule: November to April only', mw, 0), ('  and without January', mx, 0), ('peak of February and March', peak, .4), ('peak less the low of November', peak - low, .25)):
        print(f'   {name:44}{auc(x[c == 1], x[c == 4]):10.2f}{auc(x[c == 2], x[c == 4]):18.2f}{"":30}' + ''.join(f'{(x[c == k] < t).mean():8.0%}' for k in (1, 2, 4)))
