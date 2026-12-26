"""Inputs of the drought stage for each watershed, from raw/, after the method of computing/drought/local.

Rain is CHIRPS there, not the GSMaP rain of the water balance. The code is written from the description
of the method. Values are not rounded before the mean over a watershed, where the project rounds SPI to
0.01, and VCI, onset and MAI to whole numbers, for each cell or pixel."""
import datetime as dt
import numpy as np
from scipy.special import gammainc, ndtri
from common import *
import weeks as W
from fetch_drought import cells, pixels, YEARS
SOUTH_PENINSULA = dict(rain=0.5, speed=0.5, margin=5)   # mm a day, degrees a day, days
N = len(UIDS)
def raw(name): return json.loads((RAW / f'{name}.json').read_text())

# {1 Pixels of 500 m and their rain cells}
c0, r0, w, h = pixels(); _, x, y, d, _ = MODIS; k0, q0, kw, qh = cells()
centre_x, centre_y = np.meshgrid(x + (np.arange(w) + c0 + .5) * d, y - (np.arange(h) + r0 + .5) * d)
lat = np.degrees(centre_y / EARTH); lon = np.degrees(centre_x / EARTH / np.cos(np.radians(lat)))
import shapely
flat = [shapely.transform(s, lambda p: np.stack(sinusoidal(p[:, 0], p[:, 1]), 1)) for s in shapes()]
OF = []
for s in flat:
    shapely.prepare(s); inside = np.flatnonzero(shapely.contains_xy(s, centre_x, centre_y))
    if not len(inside):
        boxes = shapely.box(centre_x - d / 2, centre_y - d / 2, centre_x + d / 2, centre_y + d / 2)
        inside = np.flatnonzero(shapely.intersects(s, boxes))
    OF.append(inside)
print('pixels a watershed: least', min(map(len, OF)), 'median', np.median([len(o) for o in OF]))
cell = (np.floor((50 - lat) / .05).astype(int) - q0) * kw + np.floor((lon + 180) / .05).astype(int) - k0
WEIGHT = np.stack([np.bincount(cell.ravel()[o], minlength=kw * qh) for o in OF]).astype(float)
def on_cells(values):                                    # mean over a watershed's pixels of a value of the rain cells
    v = np.asarray(values, float).reshape(-1, kw * qh); ok = ~np.isnan(v)
    with np.errstate(invalid='ignore'): return (np.where(ok, v, 0) @ WEIGHT.T) / (ok @ WEIGHT.T)

# {1 Rain, its normal, and SPI}
rain = {}; onset_raw = {}
for year in YEARS:
    r = raw(f'chirps-{year}'); full = [(W.start(year, i + 1) - W.start(year, i)).days for i in range(1, 53)]
    assert r['counts'] == full, (year, 'days missing')
    rain[year] = np.array([r['weekly'][f'w{i:02d}'] for i in range(1, 53)], float); assert rain[year].min() >= 0
    onset_raw[year] = r
four = lambda a: np.stack([a[s - 1:s + 3].sum(0) for s in W.STARTS])
def spi(total, past):
    """Gamma distribution fitted to the wet years of `past` by Thom's estimate, with the share of dry years."""
    wet = past > 0; n = wet.sum(0); dry = 1 - n / len(past)
    with np.errstate(all='ignore'):
        mean = np.where(wet, past, 0).sum(0) / n; a = np.log(mean) - np.where(wet, np.log(np.where(wet, past, 1)), 0).sum(0) / n
        shape = (1 + np.sqrt(1 + 4 * a / 3)) / (4 * a)
        p = np.where(total > 0, dry + (1 - dry) * gammainc(shape, total * shape / mean), dry)
    return np.where((n >= 3) & (a > 0), ndtri(np.clip(p, 1e-6, 1 - 1e-6)), np.nan)
week, normal, index = [], [], []
for s in SEASONS:
    past = np.stack([rain[p] for p in range(1981, s)])
    week.append(on_cells(rain[s])); normal.append(on_cells(past.mean(0)))
    index.append(on_cells(spi(four(rain[s]), np.stack([four(p) for p in past]))))

# {1 Onset}
box = 21; rows_lat = 50 - (np.arange(qh) + q0 + .5) * .05
def year_onset(year, usual=None):
    r = onset_raw[year]; first = dt.date(year, 5, 7).timetuple().tm_yday
    names = sorted(r['daily']); day = np.array([r['daily'][n] for n in names], float) / 1000
    station = np.array([q[1:] for q in sorted(r['kerala'])], float).T / 1000; assert station.shape[1] == 12
    good = (station >= 15).sum(1) >= 6; may22 = dt.date(year, 5, 22).timetuple().tm_yday
    kerala = next(first + i for i in range(1, len(good)) if first + i >= may22 and good[i] and good[i - 1])
    total = np.pad(day.cumsum(1).cumsum(2), ((0, 0), (1, 0), (1, 0)))
    area = (total[:, box:, box:] - total[:, :-box, box:] - total[:, box:, :-box] + total[:, :-box, :-box]) / box**2
    assert area.shape[1:] == (qh, kw)
    early = kerala + np.maximum(0, rows_lat - 10)[:, None] / SOUTH_PENINSULA['speed'] + np.zeros(kw)
    if usual is not None: early = np.maximum(early, np.maximum(kerala + usual - SOUTH_PENINSULA['margin'], kerala))
    at = np.clip(np.ceil(early).astype(int) - first, 1, len(day) - 1)
    wet = area >= SOUTH_PENINSULA['rain']; pair = np.zeros_like(wet); pair[1:] = wet[1:] & wet[:-1]
    pair &= np.arange(len(day))[:, None, None] >= at
    return np.where(pair.any(0), pair.argmax(0), at) + first, kerala
lag = {}
for year in range(1981, SEASONS[-1]): o, k = year_onset(year); lag[year] = o - k
onset_day, onset_week = [], []
for s in SEASONS:
    o, k = year_onset(s, np.median(np.stack([lag[p] for p in range(1981, s)]), 0)); o = o.ravel(); row = []
    for i in range(N):                                   # the lowest day with half of the pixels at or before it
        order = np.argsort(o); row.append(int(o[order][np.searchsorted(WEIGHT[i][order].cumsum(), WEIGHT[i].sum() / 2)]))
    onset_day.append(row); onset_week.append([W.week_of(dt.date(s, 1, 1) + (q - 1) * W.DAY) for q in row])
    print(s, 'Kerala', dt.date(s, 1, 1) + (k - 1) * W.DAY, 'onset weeks', sorted(set(onset_week[-1])))

# {1 Cropland and area sown, from the published maps}
lc, (mx, my, mdx, mdy) = land_cover(2017); H, Wd = lc.shape
mlat = my - (np.arange(H) + .5) * mdy; mlon = mx + (np.arange(Wd) + .5) * mdx
px = EARTH * np.radians(mlon)[None] * np.cos(np.radians(mlat))[:, None]; pc = np.floor((px - x) / d).astype(int) - c0
pr = np.floor((y - EARTH * np.radians(mlat)) / d).astype(int)[:, None] - r0 + np.zeros_like(pc)
ok = (pc >= 0) & (pc < w) & (pr >= 0) & (pr < h); key = np.where(ok, pr * w + pc, w * h)
count = {}
for s in SEASONS:
    m = land_cover(s)[0].astype(int); m[m == 13] = 6                          # plantation counts as trees
    count[s] = np.bincount((key * 13 + m).ravel(), minlength=(w * h + 1) * 13).reshape(-1, 13)[:-1]
KHARIF = [8, 10, 11]; REST = [k for k in range(1, 13) if k not in KHARIF]
valid = {s: count[s][:, 1:].sum(1) for s in SEASONS}
share = np.stack([count[s] / np.maximum(valid[s], 1)[:, None] for s in range(2017, 2025)]); there = np.stack([valid[s] > 0 for s in range(2017, 2025)])
usual = share.sum(0) / np.maximum(there.sum(0), 1)[:, None]; k = usual[:, KHARIF].sum(1)
crop = (k > 0) & (k >= usual[:, REST].max(1)); known = there.any(0)
sown = np.full((len(SEASONS), N), np.nan)
for j, s in enumerate(SEASONS):
    for i, o in enumerate(OF):
        o = o[(valid[s][o] > 0) & known[o]]; base = (k[o] * valid[s][o]).sum()
        if base > 0: sown[j, i] = count[s][o][:, KHARIF].sum() / base * 100
print('cropland pixels a watershed: least', min(crop[o].sum() for o in OF), 'watersheds without', sum(crop[o].sum() == 0 for o in OF))
CROP = [o[crop[o]] for o in OF]

# {1 Vegetation: the highest clear value of a window, placed between the lowest and highest since 2000}
best = {}; used_cloudy = {}
for year in range(2000, 2026):
    r = raw(f'mod09a1-{year}'); st = [dt.date.fromisoformat(q) for q in r['starts']]; end = dict(W.composites(year))
    get = lambda p, c: np.array(r['data'][f'{p}{c:%m%d}'], float).ravel()
    out = np.full((2, 22, w * h), np.nan); cloudy = np.zeros((22, w * h), bool)
    for i, s in enumerate(W.STARTS):
        use = [c for c in st if W.overlap((c, end[c]), W.window(year, s)) >= 4]
        if not use: continue
        clear = np.stack([get('c', c) == 1 for c in use])
        for b, p in enumerate('vw'):
            v = np.stack([get(p, c) for c in use]); v[v == -32768] = -np.inf
            top = np.where(clear, v, -np.inf).max(0); top = np.where(np.isinf(top), v.max(0), top); out[b, i] = np.where(np.isinf(top), np.nan, top)
        cloudy[i] = ~clear.any(0)
    best[year] = out; used_cloudy[year] = cloudy
def over(groups, v):                                     # mean of the values present, NaN when there are none
    v = v.reshape(-1, w * h); out = np.full((len(v), N), np.nan)
    for i, o in enumerate(groups):
        a = v[:, o]; n = (~np.isnan(a)).sum(1)
        with np.errstate(invalid='ignore'): out[:, i] = np.where(n > 0, np.nansum(a, 1) / n, np.nan)
    return out
vci, cloud_share = [], []
for s in SEASONS:
    past = np.stack([best[p] for p in range(2000, s + 1)])
    low, high = np.fmin.reduce(past, 0), np.fmax.reduce(past, 0)
    with np.errstate(all='ignore'): v = np.where(high > low, (best[s] - low) / (high - low) * 100, np.nan)
    vci.append(over(CROP, np.fmin(v[0], v[1]))); cloud_share.append(over(CROP, used_cloudy[s].astype(float)))

# {1 Moisture: actual over potential evapotranspiration}
et, pet = [], []
for s in SEASONS:
    r = raw(f'mod16a2gf-{s}'); st = {dt.date.fromisoformat(q) for q in r['starts']}
    e_out, p_out = np.full((2, 22, w * h), np.nan)
    for i, b in enumerate(W.STARTS):
        parts = [(c, W.overlap(c, W.window(s, b)) / (c[1] - c[0]).days) for c in W.composites(s) if W.overlap(c, W.window(s, b))]
        if any(c[0] not in st for c, _ in parts): continue
        E, P = (np.stack([np.array(r['data'][f'{q}{c[0]:%m%d}'], float).ravel() for c, _ in parts]) for q in 'ep')
        a = np.array([q for _, q in parts])[:, None]; good = ((E >= 0) & (P >= 0)).all(0) & ((a * P).sum(0) > 0)
        e_out[i], p_out[i] = np.where(good, (a * E).sum(0) * 100, np.nan), np.where(good, (a * P).sum(0) * 100, np.nan)
    et.append(over(CROP, e_out)); pet.append(over(CROP, p_out))
et, pet = np.array(et), np.array(pet)

def whole(v, scale=1): v = np.array(v, float) * scale; return np.where(np.isnan(v), -1, np.round(np.nan_to_num(v)))
if __name__ == '__main__':
    S = 'season 2017 to 2025'; starts = 'window of four weeks from week 19 to 40'
    save('week_rain', whole(week), 'um', [S, 'standard week 1 to 52', 'watershed'], 'CHIRPS')
    save('week_normal', whole(normal), 'um', [S, 'standard week 1 to 52', 'watershed'], 'mean of 1981 to the year before the season, CHIRPS')
    spi_known = ~np.isnan(np.array(index))
    save('spi', np.round(np.nan_to_num(np.array(index)) * 10000), 'ten thousandths', [S, starts, 'watershed'], 'can be negative; 0 where spi_known is 0')
    save('spi_known', spi_known.astype(int), '0 or 1', [S, starts, 'watershed'])
    save('onset_week', onset_week, 'standard week', [S, 'watershed']); save('onset_day', onset_day, 'day of the year', [S, 'watershed'])
    save('vci', whole(vci, 100), 'hundredths of a percent', [S, starts, 'watershed'], 'mean over cropland pixels, history from 2000 to the season')
    save('vci_cloudy', whole(cloud_share, 10000), 'hundredths of a percent', [S, starts, 'watershed'], 'share of the cropland pixels without a clear image in the window')
    with np.errstate(invalid='ignore'): save('mai', whole(et / pet, 10000), 'hundredths of a percent', [S, starts, 'watershed'], 'total ET over total potential ET, over cropland pixels with both')
    save('window_et', np.stack([whole(et), whole(pet)], 1), 'um', [S, 'actual, potential', starts, 'watershed'], 'mean over the same pixels')
    save('sown', whole(sown, 100), 'hundredths of a percent', [S, 'watershed'], 'kharif crop share over its mean of 2017 to 2024')
