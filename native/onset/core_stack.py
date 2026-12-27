"""Runs CoRE Stack's own functions for the onset on the rain of Chintamani and on made-up rain: core_stack.py.
The file is read from .tools/core-stack-backend. What it needs for maps and storage is left out, because no function used here calls it."""
import importlib.util, types
from data import *
from second import exact_cells
def load():
    for n in 'rasterio', 'rasterio.features', 'computing', 'computing.drought', 'computing.drought.local', 'computing.drought.local.store', 'computing.config_loader': sys.modules[n] = types.ModuleType(n)
    sys.modules['rasterio.features'].geometry_mask = sys.modules['rasterio.features'].rasterize = None
    for n in 'raster_profile', 'read_bands', 'read_tags', 'write_stack': setattr(sys.modules['computing.drought.local.store'], n, None)
    for n in 'DATA_DIR', 'LULC_BASE_DIR', 'LULC_VERSION': setattr(sys.modules['computing.config_loader'], n, '.')
    for n in 'config', 'weeks', 'onset':
        s = importlib.util.spec_from_file_location(f'computing.drought.local.{n}', root / f'.tools/core-stack-backend/computing/drought/local/{n}.py')
        m = sys.modules[s.name] = importlib.util.module_from_spec(s); s.loader.exec_module(m)
    return m
if __name__ == '__main__':
    O = load(); r, cells, D = chintamani(); q0, k0, qh, kw = r['part']; H, W = qh + 20, kw + 20
    rain = np.array(r['rain']).reshape(45, 117, H, W); st = np.array(r['stations']).reshape(45, 117, 12); india = np.ones((H, W), bool)
    lat = (50 - (np.arange(q0 - 10, q0 + qh + 10) + .5) * .05)[:, None].repeat(W, 1); th, sp, ma = O.region_settings(np.full((H, W), 4, np.uint8))
    lag, same, both_days, dry, total, moved = [], 0, 0, 0, 0, 0
    exact = exact_cells(r)
    for j in range(45):
        y = 1981 + j; days = O.onset_days(y); k = O.kerala_date(st[j] / 1000, days); area = O.area_rain(rain[j] / 1000, india); f = days[0].timetuple().tm_yday
        limit = O.latitude_limit(k, lat, sp); day, _ = O.first_pair(area, f, th, limit); lag.append(day - k)
        if y >= 2017:
            e = np.ceil(np.maximum(limit, np.maximum(k + np.median(lag[:j], 0) - ma, k))); day, source = O.first_pair(area, f, th, e); inner = np.s_[10:-10, 10:-10]
            wet = area >= .5; whole = [next((i for i in range(int(e[a, b]) - f + 1, 117) if wet[i, a, b] and wet[i - 1, a, b]), None) for a in range(10, H - 10) for b in range(10, W - 10)]
            mine = exact[j]; same += (day[inner].astype(int).ravel() == [d + f for d, _ in mine]).sum(); dry += (source[inner] == 3).sum()
            both_days += sum(x is None or x + f != d for x, d in zip(whole, day[inner].astype(int).ravel())); total += qh * kw
            late = np.array([116 if x is None else x for x in whole]); half = lambda v, c: np.sort(v[c])[(len(c) + 1) // 2 - 1]
            moved += sum(half(late, c) + f != d for c, d in zip(cells, D.onset_day[y - 2017]))
    print(f'cells and seasons: {total}, {same} with the day of this folder, {dry} without rain'); print(f'{both_days} would have a later day if both days had to be from the earliest day on, and {moved} of {9 * len(cells)} seasons of watersheds')
    # An earliest day after 31 August.
    day, source = O.first_pair(np.zeros((117, 1, 1), np.float32), 127, np.full((1, 1), .5), np.full((1, 1), 250.)); print('earliest day 250 without rain: the description says 250, the code', int(day[0, 0]), 'source', int(source[0, 0]))
    wet = np.zeros((117, 1, 1), np.float32); wet[115:] = 9; day, source = O.first_pair(wet, 127, np.full((1, 1), .5), np.full((1, 1), 250.))
    print('earliest day 250, rain on 30 and 31 August: the code', int(day[0, 0]), 'source', int(source[0, 0]), 'where this folder has a fallback on 243')
    # A mean of exactly 0.5 mm: 441 whole micrometres that add up to 220,500.
    rng = np.random.default_rng(1); n = 2000; x = rng.multinomial(220_500, np.ones(441) / 441, n).reshape(n, 21, 21); big = rng.integers(0, 60_000, (n, 41, 41)); big[:, 10:31, 10:31] = x
    got = O.area_rain(big / 1000, np.ones((41, 41), bool))[:, 20, 20]; print(f'a mean of exactly 0.5 mm: {(got >= .5).sum()} of {n} boxes with other rain around them reach it, the lowest is {got.min():.9f}')
    got = O.area_rain(np.full((1, 41, 41), .5), np.ones((41, 41), bool))[0, 10:31, 10:31]; print(f'0.5 mm in every cell: {(got >= .5).sum()} of {got.size} cells reach it, the lowest is {got.min():.9f}')
    # Rain that is missing.
    gap = np.full((1, 41, 41), .6); gap[0, 10:15] = np.nan; a = O.area_rain(gap, np.ones((41, 41), bool))[0, 20, 20]; print(f'0.6 mm in each cell with a value, 105 of 441 cells without one: mean {a:.3f}')
    s = np.full((117, 12), 20.); s[:, :7] = np.nan; days = O.onset_days(2020)
    try: print('kerala', O.kerala_date(s, days))
    except ValueError as e: print('5 stations with rain and 7 without a value:', e)
