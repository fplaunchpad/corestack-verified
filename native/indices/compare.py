"""The results of real.py against the inputs that the pipelines take, against CoRE Stack's own local
functions on the same images, and against the published drought classes.

The functions run from the checkout in .tools, unchanged, with stand-ins for the modules that read files."""
import sys, types, pathlib, datetime as dt, numpy as np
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
X = dict(np.load(OUT / 'real.npz')); Y = dict(np.load(OUT / 'weekly.npz'))
IN = root / 'native/build/inputs'
def have(name, *shape): return np.fromfile(IN / f'{name}.bin', '<i4').reshape(shape)
swap = lambda a: a.transpose(0, 2, 1)                     # to season, watershed, window
print('open: VCI', X['vci_open'].sum(), ' SPI', X['open'].sum(), 'of', X['open'].size)

print('\n== The inputs of the pipelines (nearest numbers, floating point) ==')
for name, k, up in (('vci', 'vci', 0), ('mai', 'mai', 1)):
    a, b = X[k], swap(have(name, 9, 22, 114)); d = a - b
    print(name, 'less than one step apart' if (d.min() >= up - 1) and d.max() <= up else 'DIFFERS', d.min(), d.max(), ' missing in both alike', ((a == -1) == (b == -1)).all(), ' values', (b >= 0).sum())
for k, name in (('rain', 'week_rain'), ('normal', 'week_normal')):
    b = swap(have(name, 9, 52, 114))[:, :, 18:43]
    print(name, 'difference in um: from weekly totals', abs(Y[k] - b).max(), ' with days', abs(X[k] - b).max())
close = lambda r, n: (abs(2 * r - n) <= 1)
print('weeks where rounding could decide that they are dry:', close(X['rain'], X['normal']).sum(), 'of', X['rain'].size)
f = lambda a: a[:, :, :22] + a[:, :, 1:23] + a[:, :, 2:24] + a[:, :, 3:25]
print('windows where it could decide that rain is scanty:', (abs(5 * f(X['rain']) - 2 * f(X['normal'])) <= 14).sum(), 'of', f(X['rain']).size)
level = lambda v: np.where(v < 0, 0, np.where(v < 4000, 2, np.where(v < 6000, 1, 0))); wet = lambda v: np.where(v < 0, 0, np.where(v <= 5000, 2, np.where(v <= 7500, 1, 0)))
over = swap(have('vci', 9, 22, 114)); print('watersheds where VCI differs by more than the rounding:', sorted(set(np.argwhere((X['vci'] > over) | (X['vci'] < over - 1))[:, 1].tolist())))
print('levels that differ: VCI', (level(X['vci']) != level(swap(have('vci', 9, 22, 114)))).sum(), ' MAI', (wet(X['mai']) != wet(swap(have('mai', 9, 22, 114)))).sum())

Z = np.load(OUT / 'clear.npz'); print('without cloudy years in the range: VCI changes in', (Z['vci'] != X['vci']).sum(), ' level in', (level(Z['vci']) != level(X['vci'])).sum(), 'of', X['vci'].size, ' class in', (Z['labels'] != X['labels']).sum())
print('\n== CoRE Stack\'s functions ==')
years = range(2000, 2026); best = {}
for y in years:
    r = D.raw(f'mod09a1-{y}'); out = []
    for s in W.STARTS:
        use = [q for q in CW.vci_composites(*CW.window_dates(y, s)) if q.isoformat() in r['starts']]
        get = lambda p: [np.where((v := np.array(r['data'][f'{p}{q:%m%d}'], np.float32)) == -32768, np.nan, v / 10000).astype(np.float32) for q in use]
        clear = [np.array(r['data'][f'c{q:%m%d}']) == 1 for q in use]
        out.append([to_int16(V.window_max(get(p), clear)[0], 10000).astype(np.float32) for p in 'vw'])
    b = np.array(out); b[b == -32768] = np.nan; best[y] = b
core = np.zeros((9, 114, 22)); exact = np.zeros((9, 114, 22))
for j, s in enumerate(D.SEASONS):
    past = np.array([best[y] for y in range(2000, s + 1)])
    for w in range(22):
        v = np.fmin(*(V.vci(past[-1, w, i], past[:, w, i]) for i in (0, 1))).ravel(); q = to_int16(v).astype(float); q[q == -32768] = np.nan
        for i in range(114): core[j, i, w] = np.nanmean(q[D.CROP[i]]); exact[j, i, w] = np.nanmean(v[D.CROP[i]])
print('VCI: largest difference before their rounding %.4f, with it %.4f percentage points' % (abs(exact - X['vci'] / 100).max(), abs(core - X['vci'] / 100).max()), ' levels that differ', (CR.vci_class(core) != level(X['vci'])).sum())
mai = np.zeros((9, 114, 22))
for j, s in enumerate(D.SEASONS):
    r = D.raw(f'mod16a2gf-{s}')
    for w, b in enumerate(W.STARTS):
        k = CW.mai_weights(*CW.window_dates(s, b)); a = [[np.array(r['data'][f'{q}{c:%m%d}'], float).ravel() for c in k] for q in 'ep']
        e, p = M.window_sums(*a, list(k.values())); e, p = (np.where(np.isnan(v), np.nan, to_int16(v, 10).astype(float)) for v in (e, p))
        for i in range(114): o = D.CROP[i]; mai[j, i, w] = np.nansum(e[o]) / np.nansum(p[o]) * 100
print('MAI: largest difference %.4f percentage points' % abs(mai - X['mai'] / 100).max(), ' levels that differ', (CR.mai_class(mai) != wet(X['mai'])).sum())
index, one = np.zeros((9, 114, 22)), np.zeros((9, 114, 22)); four = {y: R.window_totals(D.rain[y] / 1000) for y in D.rain}
G = np.zeros((9, 114, 22))
for j, s in enumerate(D.SEASONS):
    past = np.array([four[y] for y in range(1981, s)])
    index[j] = D.on_cells(np.round(R.spi(four[s], *R.gamma_fit(past)), 2)).T
    a = D.on_cells(past.reshape(-1, D.kw * D.qh)).reshape(len(past), 22, 114); one[j] = R.spi(D.on_cells(four[s]), *R.gamma_fit(a)).T
low = X['spi'] == -1501; print('SPI under -1.5: here', low.sum(), ' CoRE Stack\'s functions on the mean rain', (one < -1.5).sum(), 'differ in', ((one < -1.5) != low).sum(),
    '\n               mean of the cells as in CoRE Stack', (index < -1.5).sum(), 'differ in', ((index < -1.5) != low).sum(), ' windows decided without a bound of G', X['free'].sum())
q = np.array([[[np.mean(a[:, w, i] == 0) for w in range(22)] for i in range(114)] for a in [D.on_cells(np.array([four[y] for y in range(1981, s)]).reshape(-1, D.kw * D.qh)).reshape(-1, 22, 114) for s in D.SEASONS]])
H = q + (1 - q) * X['G']; print('closest that H comes to N(-1.5): %.6f' % abs(H - .0668072012688).min(), ' windows with dry past years', (q > 0).sum())
fired = lambda spi: CR.rain_trigger(False, (f(X['rain']) - f(X['normal'])) / f(X['normal']) * 100, spi)
print('rain triggers that hang on this choice (scanty rain apart):', (fired(index) != fired(np.where(low, -9., 0))).sum())

print('\n== The published classes, from the published onset on ==')
P = have('published_labels', 9, 114, 22); start = np.array(D.onset_week); same = tot = 0
for j in range(9):
    for i in range(114):
        o = start[j, i]; l = [v for v in P[j, i] if v >= 0]; m = list(X['labels'][j, i][o - 19:]); tot += len(l); same += sum(a == b for a, b in zip(l, m)); assert len(l) == len(m), (len(l), len(m))
print(same, 'of', tot, 'weeks have the published class')
def classes(vci, mai, low):                              # with CoRE Stack's rules for classes
    r = X['rain']; n = X['normal']; dry = np.stack([(2 * r < n)[:, :, i:i + 4].all(2) for i in range(22)], 2)
    c = CR.window_class(dry | (5 * f(r) <= 2 * f(n)) | low, CR.vci_class(vci), CR.mai_class(mai), CR.sown_class(np.array(D.sown)[:, :, None] * np.ones(22))); same = 0
    for j in range(9):
        for i in range(114):
            o = start[j, i] - 19; l = CR.weekly_labels(np.where(np.arange(22) < o, 0, c[j, i]))[o:]
            same += sum(a == b for a, b in zip(l, [v for v in P[j, i] if v >= 0]))
    return same
v, m = X['vci'] / 100, X['mai'] / 100
print('  the same with their classes:', classes(v, m, low), ' with VCI of whole percent for each pixel:', classes(core, m, low), ' with the mean SPI of the cells:', classes(v, m, index < -1.5), ' with both and their MAI:', classes(core, mai, index < -1.5))

print('\n== Calendar and small functions ==')
import subprocess
bad = sum(CW.week_start(y, w) != dt.date(y, 1, 1) + dt.timedelta(days=S.day(y, w) - 1) for y in range(1981, 2101) for w in range(1, 53))
states = [q for q in range(65536)]; bad2 = (V.clear_mask(np.array(states)) != np.array([S.clear_state(q) for q in states])).sum()
print('week starts that differ', bad, ' cloud states that differ', bad2)
lines = [list(map(int, l.split())) for l in subprocess.run([OUT / 'edges', 'table'], capture_output=True, text=True, check=True).stdout.splitlines()]
T = np.array([l for l in lines if len(l) == 3]); C = np.array([l for l in lines if len(l) == 2])
print('proved clear state: differs from CoRE Stack in', (V.clear_mask(C[:, 0]) != (C[:, 1] == 1)).sum(), 'of', len(C))
theirs = V.normalized_difference(T[:, 0].astype(np.float32), T[:, 1].astype(np.float32)); inside = ((T[:, :2] >= 0) & (T[:, :2] <= 16000)).all(1) & (T[:, :2].sum(1) > 0)
print('proved index: differs from second.py in', sum((S.index(n, b) if S.index(n, b) is not None else -10**6) != q for n, b, q in T.tolist()), 'of', len(T),
    '; from CoRE Stack by at most %.3f steps' % abs(theirs[inside] * 10000 - T[inside, 2]).max(), 'in range; out of range here and with a value there', (np.isfinite(theirs[~inside]) & (T[~inside, 2] == -10**6)).sum(), 'of', (~inside).sum())
