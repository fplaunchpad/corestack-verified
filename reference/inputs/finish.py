"""Puts the daily rain together, writes manifest.json and compares the inputs with the published layers."""
import datetime as dt, hashlib
import numpy as np
from common import *
from rain import FIRST, DAYS, STEP
def load(name):
    e = json.loads((OUT / 'arrays.json').read_text())[name]
    return np.fromfile(OUT / e['file'], '<i4' if e['type'] == 'int32' else '<i8').reshape(e['shape'])
hours, rows = [], {u: [] for u in UIDS}; holes = 0
for lo in range(0, DAYS, STEP):
    got = json.loads((RAW / f'rain-{lo:04d}.json').read_text()); hours += got['hours']
    assert sorted(r[0] for r in got['rows']) == UIDS and all(len(r) == len(got['hours']) + 1 for r in got['rows'])
    for r in got['rows']: rows[r[0]] += r[1:]
assert len(hours) == DAYS
mm = np.array([rows[u] for u in UIDS], float); full = np.array(hours) == 24
um = np.where(full, np.round(mm * 1000), -1)
save('rain_day', um, 'um', ['watershed', 'day'], f'day 0 is {FIRST}, the last is {FIRST + dt.timedelta(days=DAYS - 1)}. UTC days. GSMaP. -1: fewer than 24 hourly images')
print('days with fewer than 24 images', [(str(FIRST + dt.timedelta(days=i)), h) for i, h in enumerate(hours) if h != 24])

print('\nRain against the published layers, mm, mean over watersheds')
at = lambda d: (d - FIRST).days
year = load('published_year')
for j in range(year.shape[1]):
    a = at(dt.date(2017 + j, 7, 1))
    for n, what in ((364, '364 days'), (at(dt.date(2018 + j, 7, 1)) - a, 'whole year')):
        s = mm[:, a:a + n].sum(1); p = year[:, j, 0] / 1000
        print(f'  {2017 + j}-{18 + j} {what:10} here {s.mean():7.1f} published {p.mean():7.1f} largest gap of a watershed {np.abs(s - p).max():7.2f}')
f = load('published_fortnight'); start = at(dt.date(2017, 7, 1)); gaps = []
for k in range(f.shape[1]):
    a = start + 14 * k
    if a + 14 <= DAYS: gaps.append(np.abs(mm[:, a:a + 14].sum(1) - f[:, k, 0] / 1000).max())
gaps = np.array(gaps); print(f'  fortnights: {len(gaps)}, gap over 0.01 mm in {(gaps > .01).sum()}, first at {np.flatnonzero(gaps > .01)[:5].tolist()}, largest {gaps.max():.2f}')
print('  published balance: largest |rain - runoff - ET - change| in um', np.abs(f[..., 0] - f[..., 1] - f[..., 2] - f[..., 3]).max())
run = np.abs(np.cumsum(f[..., 3], 1) - f[..., 4]); print('  published running total against its sum: largest gap um', run.max())
print('  ET repeated in every watershed in', int((np.ptp(f[..., 2], 0) == 0).sum()), 'fortnights; distinct ET values in the first', len(set(f[:, 0, 2])))
print('  negative published ET', int((f[..., 2] < 0).sum()), 'negative runoff', int((f[..., 1] < 0).sum()), 'zero ET', int((f[..., 2] == 0).sum()))

print('\nDrought inputs')
for s in range(9):
    o, p = load('onset_day')[s], load('published_onset')[s]; q, r = load('sown')[s] / 100, load('published_sown')[s] / 100
    v, m = load('vci')[s], load('mai')[s]
    print(f'  {2017 + s} onset day {o.min()}-{o.max()} published {p.min()}-{p.max()}; sown {q.mean():.0f}% published {r.mean():.0f}%; vci {v[v >= 0].mean() / 100:.0f}% '
          f'mai {m[m >= 0].mean() / 100:.0f}% missing vci {(v < 0).sum()} mai {(m < 0).sum()} of {v.size}; weeks 19-43 rain {load("week_rain")[s, 18:43].sum(0).mean() / 1000:.0f} mm normal {load("week_normal")[s, 18:43].sum(0).mean() / 1000:.0f}')

# The published layer comes from the same method, so its classes can be worked out from the inputs.
rain, usual, vci, mai, sown = (load(n).astype(float) for n in ('week_rain', 'week_normal', 'vci', 'mai', 'sown'))
spi, week0, label, share = load('spi') / 1e4, load('onset_week'), load('published_labels'), load('published_window_rain')
total = lambda a: np.stack([a[:, s - 1:s + 3].sum(1) for s in range(19, 41)], 1)
R, U = total(rain), total(usual); ratio = R / U * 1e4; have = share >= 0
print('  window rain over normal: largest gap from the published', round(np.abs(ratio - share)[have].max() / 100, 3), 'points in', int(have.sum()), 'windows')
dry = rain < usual / 2; spell = np.stack([dry[:, s - 1:s + 3].all(1) for s in range(19, 41)], 1)
starts = np.arange(19, 41)[None, :, None]
fired = (spell | (ratio <= 4000) | (spi < -1.5)) & (starts >= week0[:, None])
cut = lambda v, a, b, closed: np.where(v < 0, 0, np.where(v < a, 2, np.where(v < b, 1, 0)) if not closed else np.where(v <= a, 2, np.where(v <= b, 1, 0)))
one, two = cut(vci, 4000, 6000, False), cut(mai, 5000, 7500, True)
three = np.where(sown < 0, 0, np.where(sown <= 7500, 2, np.where(sown < 8500, 1, 0)))[:, None] + np.zeros_like(one)
bad = np.stack([one, two, three]); severe, hit = (bad == 2).sum(0), (bad >= 1).sum(0)
window = np.where(~fired, 0, np.where((severe >= 2) & (hit == 3), 3, np.where(hit >= 2, 2, 1)))
same = n = drought = mine_drought = 0; off = []
for s in range(9):
    for i in range(len(UIDS)):
        weeks = range(max(week0[s, i], 19), 44)
        mine = [max([window[s, a - 19, i] for a in range(max(w - 3, 19), min(w, 40) + 1)]) for w in weeks]
        theirs = [int(v) for v in label[s, i] if v >= 0]; assert len(mine) == len(theirs), (s, i, len(mine), len(theirs))
        same += sum(a == b for a, b in zip(mine, theirs)); n += len(mine); drought += sum(b > 0 for b in theirs); mine_drought += sum(b > 0 for b in mine)
        off += [(2017 + s, a, b) for a, b in zip(mine, theirs) if a != b]
print(f'  weekly class: {same} of {n} as published; weeks above 0 published {drought}, here {mine_drought}')
import collections; print('  differences by (season, here, published)', collections.Counter(off).most_common(8))

arrays = json.loads((OUT / 'arrays.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for e in arrays.values(): e['sha256'] = sha(OUT / e['file'])
(OUT / 'manifest.json').write_text(json.dumps({'watersheds': UIDS, 'order': 'row-major, little-endian', 'missing': '-1 unless the note says that the values can be negative', 'arrays': arrays}, indent=1))
(HERE / 'inputs.sha256').write_text(''.join(f"{e['sha256']}  {e['file']}\n" for e in arrays.values()))
total = {}
for line in open(RAW / 'cost.csv'):
    k, v = line.rsplit(',', 1); total[k.split()[0]] = total.get(k.split()[0], 0) + float(v)
print('\nEECU-seconds', {k: round(v) for k, v in total.items()}, 'in all', round(sum(total.values()) / 3600, 2), 'EECU-hours')
