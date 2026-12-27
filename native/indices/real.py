"""The program on the real inputs of Chintamani: 114 watersheds, seasons 2017 to 2025.

Needs native/build/inputs with raw/, and the Python of reference/inputs/README.md. It asks no server. Writes
build/indices/{real,weekly,clear}.{bin,npz}. The bounds of the gamma distribution
come from the shape and scale, worked out here in floating point, and from scipy. They are not proved. A window
gets the bounds 0 and 1, so that it is not decided, when there is no shape or one over 10,000: then the past
totals are almost alike, and the rounding of the logarithms counts.

Daily rain is only there for 7 May to 31 August. Other weeks have the total of the week on their first day.
With the argument `weekly` all weeks do. With `clear` cloudy years do not count for the range of VCI."""
import sys, time, pathlib, datetime as dt, numpy as np
here = pathlib.Path(__file__).resolve().parent; sys.path[:0] = [str(here), str(here.parent.parent / 'reference/inputs')]
import drought as D, weeks as W
from data import *
from scipy.special import gammainc
weekly = 'weekly' in sys.argv; name = 'weekly' if weekly else 'clear' if 'clear' in sys.argv else 'real'
size = D.w * D.h; full = [str(k) for k in range(15, 38)]
def series(kind, years, letters):
    out = {q: [] for q in letters}
    for y in years:
        r = D.raw(f'{kind}-{y}'); have = set(r['starts'])
        for k in range(15, 38):
            c = dt.date(y, 1, 1) + 8 * k * W.DAY
            for q in letters: out[q].append(np.array(r['data'][f'{q}{c:%m%d}']).ravel() if c.isoformat() in have else [])
    return out
g = series('mod09a1', range(2000, 2026), 'vwc'); m = series('mod16a2gf', range(2017, 2026), 'ep')
n_cells = D.kw * D.qh; rain = []
for y in range(1981, 2026):
    r = D.onset_raw[y]; day = np.zeros((366, n_cells), int); first = (dt.date(y, 5, 7) - dt.date(y, 1, 1)).days
    names = sorted(r['daily']); margin = 10
    for w in range(1, 53):
        a, b = ((W.start(y, v) - dt.date(y, 1, 1)).days for v in (w, w + 1))
        if not weekly and first <= a and b <= first + len(names):
            for d in range(a, b): day[d] = np.array(r['daily'][names[d - first]])[margin:-margin, margin:-margin].ravel()
        else: day[a] = np.array(r['weekly'][f'w{w:02d}']).ravel()
    rain += list(day)
record = dict(first_green=2000, green_pixels=size, ndvi=g['v'], ndwi=g['w'], clear=g['c'], first_water=2017, water_pixels=size,
    et=m['e'], pet=m['p'], first_rain=1981, rain_cells=n_cells, rain=rain)
R = np.array(rain).reshape(45, 366, n_cells); cells = [D.cell.ravel()[o] for o in D.OF]
def total(i):                                            # of each window and year, over the pixels of watershed i
    w = np.bincount(cells[i], minlength=n_cells)
    return np.array([[R[y - 1981, (W.start(y, s) - dt.date(y, 1, 1)).days:(W.start(y, s + 4) - dt.date(y, 1, 1)).days].sum(0) @ w for y in range(1981, 2026)] for s in W.STARTS])
def gamma(x, past):                                      # nan when it is not known well enough
    wet = past[past > 0]
    if len(wet) < 3 or wet.min() == wet.max(): return np.nan
    a = np.log(wet.mean()) - np.log(wet).mean(); k = (1 + np.sqrt(1 + 4 * a / 3)) / (4 * a)
    return gammainc(k, x * k / wet.mean()) if 0 < k <= 10_000 else np.nan
def bounds(g):                                           # in billionths, with 10 more on each side
    ok = np.isfinite(g); g = np.where(ok, g, 0)
    return np.where(ok, np.clip(np.floor(g * 1e9) - 10, 0, None), 0).astype(int), np.where(ok, np.clip(np.ceil(g * 1e9) + 10, None, 10**9), 10**9).astype(int)
assert np.isnan(gamma(5, np.array([5, 5, 5]))) and np.isnan(gamma(5, np.array([0, 0, 0]))) and np.isnan(gamma(9999, np.array([10000, 10001, 9999, 10000])))
assert [int(b[0]) for b in bounds(np.array([np.nan]))] == [0, 10**9]
tasks = []; G = np.zeros((9, 114, 22)); free = np.zeros((9, 114, 22), bool)      # free: decided without G
for i in range(114):
    T = total(i)
    for j, s in enumerate(D.SEASONS): G[j, i] = [gamma(T[v, s - 1981], T[v, :s - 1981]) for v in range(22)]; free[j, i] = [np.mean(T[v, :s - 1981] == 0) >= .066807202 or T[v, s - 1981] == 0 for v in range(22)]
onset = np.clip(np.array(D.onset_week) - 19, 0, None)
for j, s in enumerate(D.SEASONS):
    for i in range(114):
        lo, hi = bounds(G[j, i])
        sown = D.sown[j, i]
        tasks.append(dict(year=s, crop=D.CROP[i], cells=cells[i], g_low=lo, g_high=hi, cloudy_years=int(name != 'clear'), least=1, onset=int(onset[j, i]) if onset[j, i] <= 24 else -1,
            sown=-1 if np.isnan(sown) else round(sown * 1e6), usual=10**8))
with open(OUT / f'{name}.bin', 'wb') as f:
    write_record(f, record)
    for t in tasks: write_task(f, t, 1)
t0 = time.time(); got = answers(OUT / f'{name}.bin'); print(f'{len(tasks)} seasons of watersheds in {time.time() - t0:.1f} s, with reading {(OUT / f"{name}.bin").stat().st_size / 1e6:.0f} MB')
assert len(got) == len(tasks) and None not in got, 'a season was refused'
get = lambda k: np.array([a[k] for a in got]).reshape(9, 114, -1)
np.savez(OUT / f'{name}.npz', G=G, free=free, **{k: get(k) for k, _ in PARTS})
