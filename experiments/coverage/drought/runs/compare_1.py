"""rule_1.py beside CoRE Stack's own functions on made-up input: python compare_1.py
Needs numpy and scipy, and runs the regions only where rasterio and shapely are there (then without scipy)."""
import calendar, datetime as dt, importlib.util, random, sys
import numpy as np
from fractions import Fraction as F
import project, rule_1 as R
rng = np.random.default_rng(5); real = random.Random(5)
has = lambda n: getattr(sys.modules.get(n), '__file__', None) is not None


def regions():
    from rasterio.transform import Affine
    from shapely.geometry import Polygon, mapping
    O = project.local('onset'); names = {1: ' Goa ', 2: 'BIHAR', 3: 'delhi', 4: 'Kerala', 5: 'ASSAM', 6: 'JAMMU AND KASHMIR', 7: 'LADAKH', 0: 'DISPUTED (NOWHERE)'}
    cells = other = inside = 0
    for _ in range(150):
        row, col, down, across = part = (int(rng.integers(300, 800)), int(rng.integers(4950, 5500)), int(rng.integers(3, 25)), int(rng.integers(3, 25)))
        shapes = []
        for _ in range(int(rng.integers(1, 7))):
            cx, cy = rng.integers(0, across * 500) , rng.integers(0, down * 500); n = int(rng.integers(3, 9)); a = np.sort(rng.random(n)) * 2 * np.pi; s = rng.integers(300, 5000)
            ring = [(F(int(round(cx + s * np.cos(t))), 10_000) + F(col, 20) - 180, 50 - F(row, 20) - F(int(round(cy + s * np.sin(t))), 10_000)) for t in a]
            shapes.append((int(rng.integers(0, 8)), [[ring]]))
        main = [o for k, o in shapes if rng.random() < .7]; land = (rng.random(down * across) < .85)
        feature = lambda k, o: dict(properties=dict(STATE=names[k]), geometry=mapping(Polygon([(float(x), float(y)) for x, y in o[0][0]])))
        t = Affine(.05, 0, col * .05 - 180, 0, -.05, 50 - row * .05)
        try: mine = R.regions(part, shapes, main, list(land))
        except R.Refused: continue
        if not main: continue
        got, ind = O.build_regions([feature(*s) for s in shapes], [feature(0, o) for o in main], t, (down, across), land.reshape(down, across))
        cells += down * across; other += (got.ravel() != mine[0]).sum(); inside += (ind.ravel() != np.array(mine[1])).sum()
    print(f'regions, with the nearest cell of our own: {cells} cells, {other} with another region, {inside} with another flag')


def nearest():
    from scipy.ndimage import distance_transform_edt
    cells = ties = other = tied_other = 0
    for _ in range(400):
        h, w = rng.integers(3, 30, 2); a = np.where(rng.random((h, w)) < rng.uniform(.02, .3), rng.integers(1, 8, (h, w)), 0)
        if not a.any(): continue
        _, (r, c) = distance_transform_edt(a == 0, return_indices=True); got = a[r, c]
        known = [(i, j, a[i, j]) for i, j in np.argwhere(a)]
        for i in range(h):
            for j in range(w):
                d = sorted(((i - p) ** 2 + (j - q) ** 2, p, q, k) for p, q, k in known); tie = len({k for e, p, q, k in d if e == d[0][0]}) > 1
                cells += 1; ties += tie
                if got[i, j] != d[0][3]:
                    if tie: tied_other += 1
                    else: other += 1
    print(f'nearest region: {cells} cells, {ties} with two regions equally near; another region in {other} without a tie and {tied_other} with one')


def onset():
    O = project.local('onset'); tally = {}
    for run in range(12):
        row, col, down, across = part = (int(rng.integers(300, 760)), 5000, 26, 25); years = int(rng.integers(1, 5)); n = down * across
        region = [int(k) for k in rng.integers(0, 8, n)]; inside = [bool(x) and k > 0 for x, k in zip(rng.random(n) < .8, region)]
        wet = rng.random((years, 117)) < np.linspace(.15, .6, 117); rain = (rng.integers(0, 9_000, (years, 117, n)) * wet[..., None] * (rng.random((years, 117, 1)) < .8)).astype(int)
        rain[rng.random(rain.shape) < .02] = -1
        st = rng.integers(0, 22_000, (years, 117, 12)); st[:, 40:42] = 20_000
        A = R.Onset(part, region, inside, rain.tolist(), st.tolist())
        reg = np.array(region, np.uint8).reshape(down, across); ind = np.array(inside).reshape(down, across); th, sp, ma = O.region_settings(reg)
        lat = np.repeat(50 - (np.arange(down) + row + .5)[:, None] * .05, across, 1); lags = []
        for y in range(years):
            days = O.onset_days(R.FIRST + y); first = days[0].timetuple().tm_yday; nan = lambda a: np.where(a < 0, np.nan, a / 1000).astype(np.float32)
            k = O.kerala_date(nan(st[y]), days); assert k - first == A.kerala[y]
            area = O.area_rain(nan(rain[y]).reshape(117, down, across), ind); limit = O.latitude_limit(k, lat, sp)
            usual = np.median(np.stack(lags), 0) if lags else 0
            e = np.ceil(np.maximum(limit, np.maximum(k + usual - ma, k))); day, source = O.first_pair(area, first, th, e); lags.append(O.first_pair(area, first, th, limit)[0] - k)
            for q in range(n):
                m = A.onset(y, q)
                if m is None: continue
                g = divmod(q, across); key = ('late' if m['earliest'] > 116 else 'mark %d' % m['mark'], bool(day[g] - first == m['day'] and e[g] - first == m['earliest']), bool(source[g] == m['mark']))
                tally[key] = tally.get(key, 0) + 1
    print('onset of a cell (kind, same day, same mark):', {k: tally[k] for k in sorted(tally)})


def rain():
    Q = project.local('rainfall'); W = project.local('mws'); (table,) = project.inner(['rf_dev_table'], ee=project.stand_in())
    worst, n, classes, old, gone = 0, 0, 0, 0, 0
    for _ in range(20_000):
        cells = int(rng.integers(1, 5)); years = int(rng.integers(1, 6)); w = rng.integers(1, 30, cells); s = rng.choice([20, 2_000, 60_000])
        now = rng.integers(0, s, (cells, 28)) * (rng.random((cells, 28)) < .5); past = rng.integers(0, s, (years, cells, 28)) * (rng.random((years, cells, 28)) < .5)
        if rng.random() < .1: past[:, :, :] = 0
        for a in (now, past):
            if rng.random() < .1: a[tuple(rng.integers(0, k) for k in a.shape)] = -1
        q = R.deviation(now.tolist(), past.tolist(), w.tolist())
        week = lambda a: np.where(a < 0, np.nan, a / 1000).reshape(*a.shape[:-1], 4, 7).sum(-1)
        a, b = week(now).T, week(past).mean(0).T                       # weeks, cells
        over = lambda t: (np.nansum(t * w, 1) / np.where(np.isnan(t), 0, w).sum(1)) if not np.isnan(t).all(1).any() else np.full(4, np.nan)
        got = Q.deviation_pct(over(a).sum(), over(b).sum()); n += 1
        if q is None: assert np.isnan(got); gone += 1; continue
        worst = max(worst, abs(float(got) - float(q)) / max(1, abs(float(q))))
        edge = min(abs(q - k) for k in (-19, -59, -60)) < F(1, 10**6)
        if not edge:
            classes += 1; c = W.rfdev_class(np.array([float(got)]))[0]; assert c == ('Normal rf', 'Deficit rf', 'Scanty rf')[R.rain_class(q)], (q, c)
            old += 1; assert table(float(q)) == ('Normal rf', 'Deficit rf', 'Scanty rf')[R.rain_class(q, 'old')]
    print(f'deviation: {n} cases, {gone} missing in both, largest relative difference {worst:.1e}; class: {classes} local and {old} Earth Engine, 0 different')
    print('at the limits, local:', list(W.rfdev_class(np.array([-19., -60., np.nextafter(-60, 0)]))), ' Earth Engine:', [table(x) for x in (-19, -59, -60)])


def zones():
    import shapely
    n = days = 0; tally = {}
    for run in range(240):
        season = 1981 + int(rng.integers(0, 6)); rank = ('line', 'step')[run % 2]; scale = (3, 1000)[run % 4 // 2]
        x, y = rng.uniform(68, 98), rng.uniform(8, 36); w, h = rng.uniform(.1, 9, 2); x0, y0, x1, y1 = (F(round(k * 10**6), 10**6) for k in (x, y, x + w, y + h))
        rainy = np.clip(np.sin((np.arange(366) - 120) / 180 * np.pi), 0, 1)
        r = [(rng.integers(0, scale, 366) * (rng.random(366) < .1 + .8 * rainy)).astype(int)[:365 + calendar.isleap(k)].tolist() for k in range(1981, season + 1)]
        parts = [[[(x0, y0), (x1, y0), (x1, y1), (x0, y1)]]]
        try: i, _ = R.zone(parts)
        except R.Refused: continue
        chirps = project.Days([project.Day(q, dt.date(1981 + k, 1, 1) + dt.timedelta(days=d)) for k, l in enumerate(r) for d, q in enumerate(l)])
        (f,) = project.inner(['get_monsoon_on_set_date'], ee=project.stand_in(rank), chirps=chirps)
        got = f(season, project.Feature(shapely.box(*map(float, (x0, y0, x1, y1))))).d
        m = R.zone_onset(r, R.BOXES[i][4], rank=rank); mine = dt.date(season, 1, 1) + dt.timedelta(days=m['day'] - 1)
        n += 1; days += got != mine; tally[i] = tally.get(i, 0) + 1
    print(f'onset of a zone: {n} cases in zones {dict(sorted(tally.items()))}, {days} with another day')


if __name__ == '__main__':
    if has('rasterio'): regions()
    if has('scipy'): nearest(); onset(); rain(); zones()
