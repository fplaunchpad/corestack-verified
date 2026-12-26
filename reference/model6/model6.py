"""Runoff of Chintamani with model 6 of Mishra et al. 2005 in place of model 2.

Usage: model6.py PAPER.pdf [INPUTS CHAIN.json LIST]   (needs numpy and pdftotext)
Rain, land, slope and evapotranspiration are the same in every run."""
import datetime as dt, json, pathlib, re, subprocess, sys
import numpy as np
here = pathlib.Path(__file__).resolve().parent/'../../native/build'
inputs, chain, listed = map(pathlib.Path, sys.argv[2:5]) if len(sys.argv) > 2 else (here/'inputs', here/'chain.json', here/'retention.txt')
man = json.loads((inputs/'manifest.json').read_text())
A = {n: np.fromfile(inputs/e['file'], '<i4' if e['type'] == 'int32' else '<i8').reshape(e['shape']) for n, e in man['arrays'].items()}
got = json.loads(chain.read_text()); uids = man['watersheds']

# Fitted curve numbers of table II: model 2 and model 6, for the same 234 watersheds.
rows = []
for l in subprocess.run(['pdftotext', '-layout', sys.argv[1], '-'], capture_output=True, text=True).stdout.replace('Ð', '.').split('\n'):
    m = re.match(r'\s*(\d{1,3})\s+(\d{1,2} \d{3}|\d{4,5})\s+(.*)', l); v = re.findall(r'\d+(?:\.\d+)?', m[3]) if m else []
    if len(v) == 12: rows.append([float(v[5]), float(v[10])])
cn2, cn6 = np.array(rows).T; assert len(rows) == 234
S = lambda c: 25400/c - 254
x, y = np.log(S(cn2)), np.log(S(cn6)); b, a = np.polyfit(x, y, 1); res = y - a - b*x
convert = lambda s: np.where(s > 0, np.exp(a + b*np.log(np.maximum(s, 1e-9))), 0)
print(f'table II: model 2 CN {cn2.min()} to {cn2.max()}, median {np.median(cn2)}; model 6 CN {cn6.min()} to {cn6.max()}, median {np.median(cn6)}')
print(f'fit: S6 = {np.exp(a):.2f} * S2^{b:.3f}, r2 {1-res.var()/y.var():.2f}; half of the watersheds within a factor {np.exp(np.percentile(res,25)):.2f} to {np.exp(np.percentile(res,75)):.2f}')

DW = {0: 'water', 1: 'trees', 4: 'crops', 5: 'shrub', 6: 'built', 7: 'bare'}; OURS = ['trees', 'grass', 'shrub', 'bare', 'crops', 'built', 'flooded', 'water']
GROUP = {0: 'D', 1: 'A', 2: 'B', 3: 'C', 4: 'D', 11: 'A', 12: 'B', 13: 'C', 14: 'D'}
T = {}
for l in listed.read_text().splitlines():
    w, k, g, n, *v = l.split()
    if w == 'true': T[OURS[int(k)], 'ABCD'[int(g)], int(n)] = [int(q)/1000 for q in v]
dates = [dt.date(2017, 6, 26) + dt.timedelta(days=i) for i in range(A['rain_day'].shape[1])]
season = np.array([0 if d.month in (7, 8, 9, 10) else 1 if d.month in (11, 12, 1, 2) else 2 for d in dates])
year = np.array([d.year - (d.month < 7) - 2017 for d in dates]); first = 5; days = 14*A['et_fortnight'].shape[1]

def model2(P, P5, s):
    r = np.where(P5 <= 35, s[0], np.where(P5 <= 52.5, s[1], s[2])); e = P - 0.2*r
    return np.where(e > 0, e*e/np.maximum(e + r, 1e-9), 0)
def model6(P, P5, s):
    M = 0.5*(-s + np.sqrt(s*s + 4*P5*s)); return np.where(P > 0, P*(P + M)/np.maximum(P + M + s, 1e-9), 0)

# Every watershed as (rain, days with a figure, rain of five days, land shares by retention).
W, cover_area = [], {}
for i in range(len(uids)):
    rain = A['rain_day'][i]/1000; n = len(rain)
    P5 = np.array([rain[max(d-5, 0):d].sum() for d in range(n)]); ok = np.array([d >= 5 and (rain[d-5:d+1] >= 0).all() for d in range(n)])
    u = slice(A['unit_start'][i], A['unit_start'][i+1]); land = {}
    for (c, s, k), ar in zip(A['unit_kind'][u], A['unit_area'][u]):
        for q in range(3):
            if A['cover'][c, q] < 0: continue
            key = tuple(T[DW[A['cover'][c, q]], GROUP[s], min(int(round(A['slope_bin'][k, 0]/100))//50, 100)])
            land.setdefault(key, np.zeros((3, 9)))[q] += ar
            if q == 0: cover_area[key[1]] = cover_area.get(key[1], 0) + ar.mean()
    W.append((rain, ok, P5, land))
def run(f):
    out = []
    for rain, ok, P5, land in W:
        top = np.zeros(len(rain)); whole = np.zeros(len(rain))
        for s, w in land.items():
            share = w[season, np.minimum(year, 8)]; top += f(rain, P5, s)*share; whole += share
        out.append(np.where(ok, top/np.maximum(whole, 1), np.nan)[first:first+days])
    return np.array(out)
total = np.array([A['unit_area'][A['unit_start'][i]:A['unit_start'][i+1]].mean(1).sum() for i in range(len(uids))]); wt = total/total.sum()
R = {'model 2': run(model2)}
check = np.array([got[u]['daily'][0] for u in uids])/1000
print('largest difference of model 2 from the proved program: %.4f mm a day' % np.nanmax(np.abs(R['model 2'] - np.where(check < 0, np.nan, check))))
R['model 6, same CN'] = run(lambda P, P5, s: model6(P, P5, s[1]))
R['model 6, converted CN'] = run(lambda P, P5, s: model6(P, P5, convert(np.float64(s[1]))))
for q, name in ((25, 'low S'), (75, 'high S')):
    k = np.exp(np.percentile(res, q)); R[f'converted, {name}'] = run(lambda P, P5, s: model6(P, P5, k*convert(np.float64(s[1]))))
mean = lambda r: float(wt @ np.nansum(r, 1)); lo, hi = 0.1, 100
for _ in range(18):
    k = (lo*hi)**0.5
    if mean(run(lambda P, P5, s: model6(P, P5, k*s[1]))) > mean(R['model 2']): lo = k
    else: hi = k
R['model 6, same total'] = run(lambda P, P5, s: model6(P, P5, k*s[1])); print(f'retention times {k:.2f} gives model 6 the total of model 2')
P = np.array([w[0][first:first+days] for w in W]); P = np.where(np.isnan(R['model 2']), np.nan, P); E = np.repeat(A['et_fortnight']/14000, 14, 1)
Y = year[first:first+days]; months = np.array([d.month for d in dates])[first:first+days]; per = np.arange(days)//14
areas = np.array(sorted(cover_area.items())); cnav = 25400/(areas[:, 0] + 254)
print('share of the land with an average CN in the range of table II: %.0f%%' % (100*areas[(cnav >= cn2.min()) & (cnav <= cn2.max()), 1].sum()/areas[:, 1].sum()))
print(f'\nmean over the area, mm. Rain {wt @ np.nansum(P, 1):.0f} in nine years, ET {wt @ E.sum(1):.0f}')
print(f'{"":24}{"runoff":>8}{"% rain":>8}{"storage":>9}  by year')
full = ~np.array([np.isnan(R['model 2'][:, per == p]).any() for p in range(days//14)])[per]
for n, r in R.items():
    y = [wt @ np.nansum(r[:, Y == j], 1) for j in range(9)]
    st = wt @ (P - r - E)[:, full].sum(1)
    print(f'{n:24}{mean(r):8.0f}{100*mean(r)/(wt @ np.nansum(P, 1)):8.1f}{st:9.0f}  ' + ' '.join(f'{v:5.0f}' for v in y))
print('rain by year' + ' '*31 + ' '.join(f'{wt @ np.nansum(P[:, Y == j], 1):5.0f}' for j in range(9)))
print('\nshare of runoff: from days with under 10 mm, 10 to 50, over 50 | June-Sept | days with over 0.1 mm a year | watershed rank correlation, largest 9-year change')
base = np.nansum(R['model 2'], 1); rank = lambda v: v.argsort().argsort()
for n, r in R.items():
    t = np.nansum(wt[:, None]*r); g = [np.nansum((wt[:, None]*r)[m])/t for m in (P < 10, (P >= 10) & (P < 50), P >= 50)]; v = np.nansum(r, 1)
    print(f'{n:24}' + ' '.join(f'{100*q:4.0f}%' for q in g) + f' | {100*np.nansum((wt[:, None]*r)[:, np.isin(months, (6, 7, 8, 9))])/t:3.0f}% | {wt @ (r > 0.1).sum(1)/9:4.0f} | {np.corrcoef(rank(base), rank(v))[0, 1]:.2f} {np.abs(v - base).max():6.0f}')
