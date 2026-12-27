"""The results of real.py against the inputs that the pipelines take, against CoRE Stack's own local
functions on the same images, and against the published drought classes. Stops with 1 when a figure is
not the one of README.md. Run real.py, real.py weekly and real.py clear first.

The functions run from the checkout in .tools, unchanged, with stand-ins for the modules that read files."""
import sys, types, pathlib, subprocess, datetime as dt, numpy as np
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent; sys.path[:0] = [str(here), str(root / 'reference/inputs')]
class Any(types.ModuleType):
    def __getattr__(self, k):
        if k.startswith('__'): raise AttributeError(k)
        return type(k, (), {})
for m in ('rasterio', 'rasterio.windows', 'rasterio.features', 'rasterio.transform', 'rasterio.warp', 'fiona', 'pyproj'):
    try: __import__(m)
    except ImportError: sys.modules[m] = Any(m)
c = types.ModuleType('computing.config_loader'); c.DATA_DIR = c.LULC_BASE_DIR = pathlib.Path('/nowhere'); c.LULC_VERSION = 'v4'
sys.path.insert(0, str(root / '.tools/core-stack-backend')); sys.dont_write_bytecode = True
for name, folder in (('computing', 'computing'), ('computing.drought', 'computing/drought')):    # without their own start-up code
    p = types.ModuleType(name); p.__path__ = [str(root / '.tools/core-stack-backend' / folder)]; sys.modules[name] = p
sys.modules['computing.config_loader'] = c
from computing.drought.local import vegetation as V, moisture as M, rainfall as R, weeks as CW, rules as CR
from computing.drought.local.store import to_int16
import drought as D, weeks as W
from data import OUT
import second as S
wrong = 0
def figure(name, got, want):
    global wrong
    got = float(got); ok = abs(got - want) < 5e-5; wrong += not ok
    print(f'{name}: {got:.4g}' if got % 1 else f'{name}: {got:.0f}', '' if ok else f'  WRONG, expected {want}')
X, Y, Z = (dict(np.load(OUT / f'{n}.npz')) for n in ('real', 'weekly', 'clear'))
def have(name, *shape): return np.fromfile(root / f'native/build/inputs/{name}.bin', '<i4').reshape(shape)
swap = lambda a: a.transpose(0, 2, 1)                     # to season, watershed, window
f = lambda a: a[:, :, :22] + a[:, :, 1:23] + a[:, :, 2:24] + a[:, :, 3:25]
level = lambda v: np.where(v < 0, 0, np.where(v < 4000, 2, np.where(v < 6000, 1, 0)))
wet = lambda v: np.where(v < 0, 0, np.where(v <= 5000, 2, np.where(v <= 7500, 1, 0)))
low = X['spi'] == -1501
figure('windows', X['vci'].size, 22572); figure('SPI not decided', (X['spi'] == -2 * 10**6).sum(), 0); figure('SPI missing', (X['spi'] == -10**6).sum(), 0)

print('\n== The inputs of the pipelines (nearest numbers, floating point) ==')
v0, m0 = swap(have('vci', 9, 22, 114)), swap(have('mai', 9, 22, 114)); rest = np.arange(114) != 40
figure('VCI, but for watershed 40: most above', (X['vci'] - v0)[:, rest].max(), 0); figure('  most below', (X['vci'] - v0)[:, rest].min(), -1)
figure('  watershed 40: largest difference', abs(X['vci'] - v0)[:, 40].max(), 204); figure('  levels that differ there', (level(X['vci']) != level(v0))[:, 40].sum(), 0)
figure('  levels that differ elsewhere, all 39.99 to 40.00 or 59.99 to 60.00', (level(X['vci']) != level(v0))[:, rest].sum(), 5)
figure('MAI: most above', (X['mai'] - m0).max(), 1); figure('  most below', (X['mai'] - m0).min(), 0)
figure('missing in one and not the other', ((X['vci'] == -1) != (v0 == -1)).sum() + ((X['mai'] == -1) != (m0 == -1)).sum(), 0)
for k, name, days in (('rain', 'week_rain', 3), ('normal', 'week_normal', 1)):
    b = swap(have(name, 9, 52, 114))[:, :, 18:43]
    figure(f'{k} in um: largest difference from weekly totals', abs(Y[k] - b).max(), 1); figure('  with days', abs(X[k] - b).max(), days)
figure('weeks where rounding could decide that they are dry', (abs(2 * X['rain'] - X['normal']) <= 1).sum(), 0)
figure('windows where it could decide that rain is scanty', (abs(5 * f(X['rain']) - 2 * f(X['normal'])) <= 14).sum(), 0)

print('\n== Without cloudy years in the range ==')
a, b = level(Z['vci']), level(X['vci']); d, e = Z['labels'], X['labels']
figure('VCI that change', (Z['vci'] != X['vci']).sum(), 20706); figure('  VCI is lower', (Z['vci'] < X['vci']).sum(), 2094)
figure('levels that change', (a != b).sum(), 5962); figure('  more severe', (a > b).sum(), 187); figure('  less severe', (a < b).sum(), 5775)
figure('classes that change', (d != e).sum(), 408); figure('  more severe', (d > e).sum(), 4); figure('  less severe', (d < e).sum(), 404)

print("\n== CoRE Stack's functions, and why cloudy years count so much ==")
years = range(2000, 2026); best = {}; cloudy = {}
for y in years:
    r = D.raw(f'mod09a1-{y}'); out = []; dark = []
    for s in W.STARTS:
        use = [q for q in CW.vci_composites(*CW.window_dates(y, s)) if q.isoformat() in r['starts']]
        get = lambda p: [np.where((v := np.array(r['data'][f'{p}{q:%m%d}'], np.float32)) == -32768, np.nan, v / 10000).astype(np.float32) for q in use]
        clear = [np.array(r['data'][f'c{q:%m%d}']) == 1 for q in use]
        m = [V.window_max(get(p), clear) for p in 'vw']; out.append([to_int16(a, 10000).astype(np.float32) for a, _ in m]); dark.append([b for _, b in m])
    b = np.array(out); b[b == -32768] = np.nan; best[y] = b; cloudy[y] = np.array(dark).astype(bool)
core = np.zeros((9, 114, 22)); exact = np.zeros((9, 114, 22))
for j, s in enumerate(D.SEASONS):
    past = np.array([best[y] for y in range(2000, s + 1)])
    for w in range(22):
        v = np.fmin(*(V.vci(past[-1, w, i], past[:, w, i]) for i in (0, 1))).ravel(); q = to_int16(v).astype(float); q[q == -32768] = np.nan
        for i in range(114): core[j, i, w] = np.nanmean(q[D.CROP[i]]); exact[j, i, w] = np.nanmean(v[D.CROP[i]])
# why: each index of each cropland pixel, window and season, with and without the cloudy years
up = np.zeros((2, 2), int); less = np.zeros(2, int); land = np.unique(np.concatenate(D.CROP))
for s in D.SEASONS:
    a = np.array([best[y].reshape(22, 2, -1)[..., land] for y in range(2000, s + 1)]); k = np.array([cloudy[y].reshape(22, 2, -1)[..., land] for y in range(2000, s + 1)])
    lo, hi = np.fmin.reduce(a), np.fmax.reduce(a); b = np.where(k, np.nan, a); lo2, hi2 = np.fmin.reduce(b), np.fmax.reduce(b)
    up += [[(lo2[:, i] > lo[:, i]).sum(), (hi2[:, i] < hi[:, i]).sum()] for i in (0, 1)]; x = (a[-1] - lo) / (hi - lo); less += [(x[:, 1] < x[:, 0]).sum(), x[:, 0].size]
figure('NDVI: per cent of cases where cloudy years lower the minimum', round(100 * up[0, 0] / less[1]), 47); figure('  raise the maximum', round(100 * up[0, 1] / less[1]), 18)
figure('NDWI: per cent of cases where cloudy years lower the minimum', round(100 * up[1, 0] / less[1]), 4); figure('  raise the maximum', round(100 * up[1, 1] / less[1]), 65)
figure('per cent of cases where NDWI is the lower of the two', round(100 * less[0] / less[1]), 72)
figure('VCI, but for watershed 40: over 0.0101 points apart before they round pixels', (abs(exact - X['vci'] / 100)[:, rest] > .0101).sum(), 0)
figure('  largest difference in points with it', abs(core - X['vci'] / 100)[:, rest].max(), .34); figure('  the same in watershed 40', abs(core - X['vci'] / 100)[:, 40].max(), 2.0570)
figure('  levels that differ', (CR.vci_class(core) != level(X['vci'])).sum(), 32); figure('  of them in watershed 40', (CR.vci_class(core) != level(X['vci']))[:, 40].sum(), 0)
mai = np.zeros((9, 114, 22)); whole = np.zeros((9, 114, 22))
for j, s in enumerate(D.SEASONS):
    r = D.raw(f'mod16a2gf-{s}')
    for w, b in enumerate(W.STARTS):
        k = CW.mai_weights(*CW.window_dates(s, b)); a = [[np.array(r['data'][f'{q}{c:%m%d}'], float).ravel() for c in k] for q in 'ep']
        e, p = M.window_sums(*a, list(k.values())); er, pr = (np.where(np.isnan(v), np.nan, to_int16(v, 10).astype(float)) for v in (e, p))
        for i in range(114): o = D.CROP[i]; mai[j, i, w] = np.nansum(er[o]) / np.nansum(pr[o]) * 100; whole[j, i, w] = np.nansum(e[o]) / np.nansum(p[o]) * 100
figure('MAI: over 0.0101 points apart before they round pixels', (abs(whole - X['mai'] / 100) > .0101).sum(), 0)
figure('  largest difference in points with it', abs(mai - X['mai'] / 100).max(), .0352); figure('  levels that differ', (CR.mai_class(mai) != wet(X['mai'])).sum(), 5)
index, one = np.zeros((9, 114, 22)), np.zeros((9, 114, 22)); four = {y: R.window_totals(D.rain[y] / 1000) for y in D.rain}
for j, s in enumerate(D.SEASONS):
    past = np.array([four[y] for y in range(1981, s)])
    index[j] = D.on_cells(np.round(R.spi(four[s], *R.gamma_fit(past)), 2)).T
    a = D.on_cells(past.reshape(-1, D.kw * D.qh)).reshape(len(past), 22, 114); one[j] = R.spi(D.on_cells(four[s]), *R.gamma_fit(a)).T
figure('SPI under -1.5', low.sum(), 423); figure('  differs from their function on the mean rain', ((one < -1.5) != low).sum(), 0)
figure('  mean of the cells as in CoRE Stack', (index < -1.5).sum(), 418); figure('  differs in', ((index < -1.5) != low).sum(), 5)
figure('  windows decided without a bound of G', X['free'].sum(), 0)
q = np.array([[[np.mean(a[:, w, i] == 0) for w in range(22)] for i in range(114)] for a in [D.on_cells(np.array([four[y] for y in range(1981, s)]).reshape(-1, D.kw * D.qh)).reshape(-1, 22, 114) for s in D.SEASONS]])
H = q + (1 - q) * X['G']; figure('  closest that H comes to N(-1.5), in millionths', round(abs(H - .0668072012688).min() * 1e6), 88); figure('  windows with dry past years', (q > 0).sum(), 54)

print('\n== The published classes, from the published onset on ==')
P = have('published_labels', 9, 114, 22); start = np.array(D.onset_week); same = tot = 0
for j in range(9):
    for i in range(114):
        o = start[j, i]; l = [v for v in P[j, i] if v >= 0]; m = list(X['labels'][j, i][o - 19:]); tot += len(l); same += sum(a == b for a, b in zip(l, m)); assert len(l) == len(m), (len(l), len(m))
figure('weeks', tot, 21619); figure('with the published class', same, 21595)
def classes(vci, mai, low):                              # with CoRE Stack's rules for classes
    r = X['rain']; n = X['normal']; dry = np.stack([(2 * r < n)[:, :, i:i + 4].all(2) for i in range(22)], 2)
    c = CR.window_class(dry | (5 * f(r) <= 2 * f(n)) | low, CR.vci_class(vci), CR.mai_class(mai), CR.sown_class(np.array(D.sown)[:, :, None] * np.ones(22))); same = 0
    for j in range(9):
        for i in range(114):
            o = start[j, i] - 19; l = CR.weekly_labels(np.where(np.arange(22) < o, 0, c[j, i]))[o:]
            same += sum(a == b for a, b in zip(l, [v for v in P[j, i] if v >= 0]))
    return same
v, m = X['vci'] / 100, X['mai'] / 100
figure('  with their rules for classes', classes(v, m, low), 21595); figure('  and their VCI, in whole percent for each pixel', classes(core, m, low), 21599)
figure('  or the mean SPI of the cells', classes(v, m, index < -1.5), 21615); figure('  or both, and their MAI', classes(core, mai, index < -1.5), 21619)

print('\n== Calendar and small functions ==')
figure('week starts that differ', sum(CW.week_start(y, w) != dt.date(y, 1, 1) + dt.timedelta(days=S.day(y, w) - 1) for y in range(1981, 2101) for w in range(1, 53)), 0)
lines = [list(map(int, l.split())) for l in subprocess.run([OUT / 'edges', 'table'], capture_output=True, text=True, check=True).stdout.splitlines()]
T = np.array([l for l in lines if len(l) == 3]); C = np.array([l for l in lines if len(l) == 2])
figure('state words', len(C), 65536); figure('  clear state differs from CoRE Stack', (V.clear_mask(C[:, 0]) != (C[:, 1] == 1)).sum(), 0)
figure('  and from second.py', sum(S.clear_state(q) != (b == 1) for q, b in C.tolist()), 0)
theirs = V.normalized_difference(T[:, 0].astype(np.float32), T[:, 1].astype(np.float32)); inside = ((T[:, :2] >= 0) & (T[:, :2] <= 16000)).all(1) & (T[:, :2].sum(1) > 0)
figure('pairs of bands', len(T), 16900); figure('  index differs from second.py', sum((S.index(n, b) if S.index(n, b) is not None else -10**6) != q for n, b, q in T.tolist()), 0)
figure('  over half a step from CoRE Stack', (abs(theirs[inside] * 10000 - T[inside, 2]) > .501).sum(), 0)
figure('  reflectance under 0 or over 16,000: missing here', (T[~inside, 2] == -10**6).sum(), 1528); figure('  a number in CoRE Stack', np.isfinite(theirs[~inside]).sum(), 1528)
print('\nfigures that are wrong:', wrong); sys.exit(wrong > 0)
