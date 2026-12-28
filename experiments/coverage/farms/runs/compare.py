"""The rule beside the project's functions, on made-up input and on the watersheds of Chintamani. P is a Python with rasterio, geopandas and shapely."""
import pathlib, random, sys, datetime
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import numpy as np, pandas as pd, geopandas as gpd, shapely
from fractions import Fraction as F
from shapely.geometry import Polygon, Point, box
import rule
from project import et, convert, tehsil, windows, root
R = random.Random(11)
def same(a, b): return (a is None and pd.isna(b)) or (a is not None and not pd.isna(b) and a == b)

# gaps -------------------------------------------------------------------------------------------
t = 1e-5; code = lambda g: g.buffer(t, join_style='mitre', mitre_limit=2.0).buffer(-t, join_style='mitre', mitre_limit=2.0)
def grow(g, r):
    e = []
    for p in getattr(g, 'geoms', [g]):
        for ring in [p.exterior, *p.interiors]:
            c = np.array(ring.coords); q = np.concatenate([c[:-1] + r*np.array(d) for d in ((-1,-1),(-1,1),(1,-1),(1,1))] + [c[1:] + r*np.array(d) for d in ((-1,-1),(-1,1),(1,-1),(1,1))]).reshape(8, -1, 2).transpose(1, 0, 2)
            e.append(shapely.convex_hull(shapely.multipoints(q)))
    return shapely.union_all([g, *np.concatenate(e)])
def square(g):
    x0, y0, x1, y1 = g.bounds; world = box(x0-1e-3, y0-1e-3, x1+1e-3, y1+1e-3)
    return world.difference(grow(world.difference(grow(g, t)), t))
g = gpd.read_file(root / 'native/build/india/watersheds.json').dissolve().geometry.iloc[0]
a, b = code(g), square(g); m = lambda s: s.area*108.26e3*110.63e3
print(f'Chintamani, m2: watersheds {m(g):.0f}; added by the code {m(a.difference(g)):.1f}, by the rule {m(b.difference(g)):.1f}; only code {m(a.difference(b)):.2f}, only rule {m(b.difference(a)):.2f}; lost by the code {m(g.difference(a)):.2f}')
n = bad = 0
for _ in range(60):                                                   # the exact test of a point beside the same set in Shapely
    u = 10**6; sh = []
    for _ in range(3):
        x, y = R.randint(0, 6), R.randint(0, 6); sh.append([[[((x+R.randint(-2, 2))*u//2 + R.randint(-9, 9)*10**4, (y+R.randint(-2, 2))*u//2) for _ in range(3)]]])
    if any(Polygon(s[0][0]).area == 0 for s in sh): continue
    s0 = shapely.union_all([Polygon(s[0][0]) for s in sh]); r = u//4; q = box(-9*u, -9*u, 15*u, 15*u).difference(grow(box(-9*u, -9*u, 15*u, 15*u).difference(grow(s0, r)), r))
    for _ in range(40):
        p = (R.randint(-u, 4*u), R.randint(-u, 4*u))
        if q.boundary.distance(Point(p)) < 1: continue
        n += 1; k = (rule.closed(p, sh, r) > 0) != q.contains(Point(p)); bad += k
        if k and '-v' in sys.argv: print(p, sh, rule.closed(p, sh, r), q.boundary.distance(Point(p)), s0.distance(Point(p)))
print('points in the closed outline, own test beside Shapely:', n, 'different', bad)

# records ----------------------------------------------------------------------------------------
n = bad = 0
for _ in range(1500):
    r = [(R.randint(0, 3), 1, R.choice([None, 1, 2]), R.choice([None, 5, 6]), R.choice([None, 7, 8])) for _ in range(R.randint(1, 9))]
    d = pd.DataFrame([dict(farm_id='' if x[0] == 0 else str(x[0]), capture_date=x[2], class_confidence=x[3], area_m2=x[4], i=i) for i, x in enumerate(r)])
    d[['capture_date', 'class_confidence', 'area_m2']] = d[['capture_date', 'class_confidence', 'area_m2']].astype('float64')
    k = set(convert._drop_duplicate_farm_ids(d).i); n += 1; bad += [int(i in k) for i in range(len(r))] != rule.records(r)[0]
print('records, lists:', n, 'different', bad)

# years and crops --------------------------------------------------------------------------------
n = bad = 0; J = [rule.day(y, 7, 1)*86400 for y in range(2015, 2027)]
for _ in range(1500):
    ps = []
    for _ in range(R.randint(1, 7)):
        s = R.choice(J) + R.choice([0, R.randint(-3*10**7, 3*10**7), 86400*R.randint(-200, 200)]); e = s + R.choice([0, -5, 86400*R.randint(1, 1200), R.randint(1, 10**8), 2*(R.choice(J)-s)])
        ps.append((R.randint(1, 2), s, e, [R.randint(0, 3), R.randint(0, 3), 0], [R.choice([None, .25, .5]), None, .125]))
    rows = [dict(farm_id=str(f), monitoring_prediction=[dict(start_timestamp_sec=s, end_timestamp_sec=e, i=0, **{f'crop_{j+1}': f'C{c[j]}' if c[j] else ' ' for j in range(3)}, **{f'conf_{j+1}': q[j] for j in range(3)}) for ff, s, e, c, q in ps if ff == f]) for f in (1, 2)]
    k = et._build_crop_year_table(pd.DataFrame(rows)); mine = rule.crops(ps); n += len(mine)
    txt = lambda d: (rule.EPOCH + datetime.timedelta(d)).strftime('%d/%m/%Y')
    if len(k) != len(mine): bad += 1; continue
    for x, y in zip(mine, k.itertuples()):
        bad += not (str(x[0]) == y.farm_id and x[1] == y.year and all((f'C{c}' if c else None) == (None if pd.isna(z) else z) for c, z in zip(x[3], (y.crop1, y.crop2, y.crop3))) and all(same(c, z) for c, z in zip(x[4], (y.conf1, y.conf2, y.conf3))) and txt(x[5]) == y.crop_start_date and txt(x[6]) == y.crop_end_date)
print('crop of a farm and year:', n, 'different', bad)
bad = 0
for _ in range(300):
    a = datetime.datetime(R.randint(1990, 2030), R.randint(1, 12), R.randint(1, 28)); b = a + datetime.timedelta(R.randint(-10, 4000)); w, last = windows(a, b)
    mine = rule.series((a.date()-rule.EPOCH).days, (b.date()-rule.EPOCH).days); bad += ([((x-rule.EPOCH).days, (y-rule.EPOCH).days, x.year) for x, y in w] != mine[0]) or bool(w and last != str(rule.EPOCH+datetime.timedelta(mine[1])))
print('windows of NDVI: 300 different', bad)

# water and drought ------------------------------------------------------------------------------
def run(aet, pet, ay, py, x, y):
    """arrays of farms by 12 months in mm a day, through the project's functions; each farm is one pixel"""
    n = len(x); old = et._extract_all_farms
    et._extract_all_farms = lambda gdf, data, tr, label: data.T
    try: return et._run_zonal_stats(pd.DataFrame({'farm_id': np.arange(n)}), np.hstack([aet, ay]).T, None, np.hstack([pet, py]).T, None, crop_intensity=x, year=y)
    finally: et._extract_all_farms = old
N = 4000; rng = np.random.default_rng(3); frames = []; mine = {i: [] for i in range(N)}; dif = dict(corrected=0, annual=0, mai=0, mai_annual=0, kharif=0); big = dict.fromkeys(dif, 0.); tot = dict.fromkeys(dif, 0); cls = months = 0
exact = {i: [] for i in range(N)}; only = {i: [] for i in range(N)}
for y in range(2017, 2026):
    pet = rng.integers(20000, 80000, (N, 12)); aet = (pet*rng.beta(2, 3, (N, 12))).astype(int); x = rng.integers(0, 15000, N)
    py, ay = pet.sum(1, keepdims=True)*30, aet.sum(1, keepdims=True)*30
    ho = lambda a, q: np.where(rng.random(a.shape) < q, np.nan, a)
    A, P, X = ho(aet.astype(float), .06), ho(pet.astype(float), .04), ho(x.astype(float), .1)
    g = run(A/1e4, P/1e4, ay/1e4, py/1e4, X/1e4, y); iv = lambda v: None if np.isnan(v) else int(v)
    names = ['jul','aug','sep','oct','nov','dec','jan','feb','mar','apr','may','jun']
    C, M = g[[f'aet_corrected_{m}' for m in names]].to_numpy(), g[[f'mai_{m}' for m in names]].to_numpy(); fr = g[['farm_id']].copy()
    ca, ma, kh = g.aet_annual_corrected.to_numpy(), g.mai_annual.to_numpy(), g.kharif_mai.to_numpy()
    for i in range(N):
        a, p = [iv(v) for v in A[i]], [iv(v) for v in P[i]]; c, cy, _ = rule.correct(y, a, iv(X[i])); r = rule.mai(a, p, c, int(ay[i, 0]), int(py[i, 0]), cy)
        for name, u, v in [('corrected', rule.out4(q), w) for q, w in zip(c, C[i])] + [('annual', rule.out4(cy), ca[i])] + [('mai', q, w) for q, w in zip(r[0], M[i])] + [('mai_annual', r[2], ma[i]), ('kharif', r[3], kh[i])]:
            tot[name] += 1
            if (u is None) != np.isnan(v): dif[name] += 1; big[name] = 9e9
            elif u is not None and u != round(v*1e4): dif[name] += 1; big[name] = max(big[name], abs(u - v*1e4))
        mine[i].append((r[0][:4], r[1][:4])); e = rule.mai(a, p, c, None, None, None, decide='exact'); exact[i].append((e[0][:4], e[1][:4])); months += sum(v is not None for v in r[1][:4]); cls += r[1][:4] != e[1][:4]
    for j in range(4): frames.append(pd.DataFrame(dict(farm_id=np.arange(N), year=y, date=pd.Timestamp(y, 7+j, 1), mai=M[:, j])))
    frames.append(pd.DataFrame(dict(farm_id=np.arange(N), year=y, kharif_mai=kh)))
print('water, figures', tot, 'different', dif, 'largest, in 10^-4', {k: round(float(v), 2) for k, v in big.items()})
print('class of a year changed by rounding first:', cls, 'farm-years, of', months, 'months')
monthly = pd.concat([f for f in frames if 'mai' in f]); annual = pd.concat([f for f in frames if 'kharif_mai' in f]); static = pd.DataFrame({'farm_id': np.arange(N)}); store = {}
et.os.path.exists = lambda p: True; et.pd.read_parquet = lambda p, columns=None: (monthly if 'sub_annual' in p else annual)[columns].copy()
et.gpd.read_parquet = lambda p: static; pd.DataFrame.to_parquet = lambda self, p, index=False: store.update(x=self.copy())
et._update_static_drought_indicators('a', 'b', 'c'); s = store['x']; bad = [0]*6; most = [0]*6; moved = 0
for i in range(N):
    r = rule.drought(mine[i]); moved += r != rule.drought(exact[i])
    for j, tag in enumerate(('', '_mod', '_sev')):
        w = r[j]; f, q = s['frequency'+tag][i], s['intensity'+tag][i]
        u = None if w[0] == 'no data' else 0 if w[0] == 'none' else w[3]
        for z, (uu, v, k) in enumerate(((u, f, 100), (w[4], q, 1e4))):
            if not (uu is None and np.isnan(v)) and (uu is None or np.isnan(v) or uu != round(v*k)): bad[2*j+z] += 1; most[2*j+z] = max(most[2*j+z], 9e9 if uu is None or np.isnan(v) else abs(uu - v*k))
print('drought of', N, 'farms: different, period and intensity for all, moderate, severe', bad, 'largest', [round(float(v), 2) for v in most], '; farms with other figures when rounded last', moved)
