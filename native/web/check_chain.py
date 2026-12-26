"""Works out the whole chain again, without the code of the page, and compares.

Usage: check_chain.py INPUTS PIXELS.json PIXELS.bin LIST CHAIN.json
LIST is the output of `retention list` in ../../spec. Needs numpy."""
import datetime as dt, json, pathlib, sys
import numpy as np
inputs, px, pixels, listed, chain = map(pathlib.Path, sys.argv[1:])
man = json.loads((inputs/'manifest.json').read_text()); A = {}
for name, e in man['arrays'].items(): A[name] = np.fromfile(inputs/e['file'], '<i4' if e['type'] == 'int32' else '<i8').reshape(e['shape'])
got = json.loads(chain.read_text()); uids = man['watersheds']; bad = []
def same(what, a, b):
    a, b = np.asarray(a), np.asarray(b); n = int((a != b).sum()) if a.shape == b.shape else -1
    if n: bad.append(f'{what}: {n if n > 0 else (a.shape, b.shape)}')
    return a.size

# Retentions by the names that the Dynamic World and HYSOGs documents give.
DW = {0: 'water', 1: 'trees', 4: 'crops', 5: 'shrub', 6: 'built', 7: 'bare'}; OURS = ['trees', 'grass', 'shrub', 'bare', 'crops', 'built', 'flooded', 'water']
GROUP = {0: 'D', 1: 'A', 2: 'B', 3: 'C', 4: 'D', 11: 'A', 12: 'B', 13: 'C', 14: 'D'}
T = {}
for l in listed.read_text().splitlines():
    w, k, g, b, *v = l.split(); T[w == 'true', OURS[int(k)], 'ABCD'[int(g)], int(b)] = [int(x) for x in v]
day = lambda *d: (dt.date(*d) - dt.date(2017, 6, 26)).days
dates = [dt.date(2017, 6, 26) + dt.timedelta(days=i) for i in range(A['rain_day'].shape[1])]
season = np.array([0 if d.month in (7, 8, 9, 10) else 1 if d.month in (11, 12, 1, 2) else 2 for d in dates])
year = np.array([d.year - (d.month < 7) - 2017 for d in dates]); first, days = day(2017, 7, 1), 14*A['et_fortnight'].shape[1]
def runoff(i, water):
    rain = A['rain_day'][i].astype(np.int64); u = slice(A['unit_start'][i], A['unit_start'][i+1])
    kind, area = A['unit_kind'][u], A['unit_area'][u]
    before = np.array([rain[max(d-5, 0):d].sum() for d in range(len(rain))])
    missing = np.array([d < 5 or (rain[d-5:d+1] < 0).any() for d in range(len(rain))])
    wet = (before > 35000).astype(int) + (before > 52500)
    top, whole = np.zeros(len(rain), np.int64), np.zeros(len(rain), np.int64)
    for (c, s, b), a in zip(kind, area):
        for q in range(3):
            if A['cover'][c, q] < 0: continue
            at = np.flatnonzero(season == q); w = a[year[at]]; at, w = at[w > 0], w[w > 0]
            S = np.array(T[water, DW[A['cover'][c, q]], GROUP[s], min(int(round(A['slope_bin'][b, 0]/100))//50, 100)])[wet[at]]
            over = 5*rain[at] - S
            r = np.where(over > 0, over*over//np.maximum(5*(5*rain[at] + 4*S), 1), 0)
            top[at] += r*w; whole[at] += w
    q = np.where(missing, -1, top//np.maximum(whole, 1)); return rain[first:first+days], q[first:first+days]
def balance(p, q, e):
    out, now, ok = [], 0, True
    for k in range(len(e)):
        a, b = p[14*k:14*k+14], q[14*k:14*k+14]; miss = (a < 0).any(), (b < 0).any(), e[k] < 0
        known = not any(miss); change = int(a.sum() - b.sum() - e[k]) if known else 0
        ok = ok and known; now += change
        out.append([14*k, 14, -1 if miss[0] else int(a.sum()), -1 if miss[1] else int(b.sum()), int(e[k]), known, change, ok, now if ok else 0])
    return out
def level(x, severe, mild): return 0 if x is None else 2 if severe(x) else 1 if mild(x) else 0
def drought(i, j, sown):
    P, N = A['week_rain'][j, 18:43, i].tolist(), A['week_normal'][j, 18:43, i].tolist(); o = int(A['onset_week'][j, i])
    dry = [p >= 0 and n >= 0 and 2*p < n for p, n in zip(P, N)]; win = []
    sown_level = level(sown, lambda x: 100*x[0] <= 75*x[1], lambda x: 100*x[0] < 85*x[1])
    for w in range(22):
        p, n = P[w:w+4], N[w:w+4]; whole = min(p+n) >= 0 and sum(n) > 0
        starts = all(dry[w:w+4]) or whole and 10*sum(p) <= 4*sum(n) or bool(A['spi_known'][j, w, i]) and int(A['spi'][j, w, i]) < -15000
        v, m = (int(A[x][j, w, i]) for x in ('vci', 'mai'))
        L = [level(None if v < 0 else v, lambda x: x < 4000, lambda x: x < 6000), level(None if m < 0 else m, lambda x: x <= 5000, lambda x: x <= 7500), sown_level]
        some, hard = sum(x > 0 for x in L), sum(x == 2 for x in L)
        win.append(0 if o < 0 or 19+w < o or not starts else 3 if hard >= 2 and some == 3 else 2 if some >= 2 else 1)
    return [max(win[s] for s in range(max(w-3, 0), min(w, 21)+1)) for w in range(25)], win

names = ['first', 'days', 'rain', 'runoff', 'et', 'known', 'change', 'storageKnown', 'storage']; cells = 0
raw = np.memmap(pixels, np.uint8, 'r')
for w in json.loads(px.read_text())['windows']:
    u = w['uid']; i = uids.index(u); g = got[u]; ground = np.array(w['ground']); n = len(ground)*w['width']; area = []
    for j in range(9):
        v = raw[w['at']+j*n:w['at']+(j+1)*n].reshape(len(ground), -1)
        area.append([int(((v == c).sum(1)*ground).sum()) for c in range(1, 14)] + [int((((v == 0) | ((v > 13) & (v != 254))).sum(1)*ground).sum())])
    cells += same(f'{u} areas', g['areas'], area); area = np.array(area)
    s1, s2, s3, s4 = area[:, 7], area[:, 8], area[:, 9], area[:, 10]; sown = s1+s2+s3+s4
    cells += same(f'{u} intensity', [c['intensity'] for c in g['crops']], (s1+s2+2*s3+3*s4)*10000//np.maximum(sown, 1))
    cells += same(f'{u} sown land over the largest', [c['ofLargest'] for c in g['crops']], sown*10000//max(sown.max(), 1))
    # The land units and the map have to hold the same land.
    un = slice(A['unit_start'][i], A['unit_start'][i+1])
    cells += same(f'{u} land units', [[int(A['unit_area'][un][A['unit_kind'][un][:, 0] == c, j].sum()) for c in range(1, 14)] for j in range(9)], area[:, :13])
    for water, key, k in ((True, 'on', 0), (False, 'off', 1)):
        p, q = runoff(i, water); cells += same(f'{u} daily runoff {key}', g['daily'][k], q)
        cells += same(f'{u} balance {key}', [[int(x[m]) for m in names] for x in g[key]], [[int(x) for x in r] for r in balance(p, q, A['et_fortnight'][i])])
    kharif = s1+s3+s4
    for j in range(9):
        lab, win = drought(i, j, (8*int(kharif[j]), int(kharif[:8].sum())))
        cells += same(f'{u} drought {2017+j}', g['drought'][j]['labels'] + g['drought'][j]['windows'], lab + win)
        week = int(A['onset_week'][j, i]); onset = -1 if week < 0 or week > 43 else max(week - 19, 0); run = spell = 0
        for w in range(25 if onset >= 0 else 0):
            p, n = int(A['week_rain'][j, 18+w, i]), int(A['week_normal'][j, 18+w, i])
            run = run + 1 if w >= onset and p >= 0 and n >= 0 and 2*p < n else 0; spell = max(spell, run)
        cells += same(f'{u} onset and dry spell {2017+j}', [g['drought'][j]['onset'], g['drought'][j]['drySpell']], [onset, spell if spell >= 4 else 0])
print(f'{len(uids)} watersheds, {cells} figures compared, {len(bad)} groups differ'); print('\n'.join(bad[:12]))
sys.exit(bool(bad))
