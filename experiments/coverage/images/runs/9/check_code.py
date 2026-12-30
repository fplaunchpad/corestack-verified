"""Two chains against the project's own functions, run on made-up numbers. usage: check_code.py ROOT, a copy of CoRE Stack at 800ff992.
57: gamma_fit, spi, to_int16 and cell_mean of the local drought code, against section 9. 155: the windows and the class maps of _generate_data and _generate_ndvi, with stand-ins for Earth Engine, against section 6."""
import ast, datetime, contextlib, io, pathlib, random, sys, warnings
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
import numpy as np
from scipy.special import gammainc, ndtri
import rule as r
from rule import M
root = pathlib.Path(sys.argv[1]); w = {'np': np, 'warnings': warnings, 'gammainc': gammainc, 'ndtri': ndtri, 'INT16_NODATA': -32768}
def take(path, names, where):
    for n in ast.walk(ast.parse((root / path).read_text())):
        if isinstance(n, ast.FunctionDef) and n.name in names: n.decorator_list = []; exec(compile(ast.Module([n], []), path, 'exec'), where)
for p, n in (('rainfall', ['gamma_fit', 'spi']), ('store', ['to_int16']), ('mws', ['cell_mean'])): take(f'computing/drought/local/{p}.py', n, w)
rng = random.Random(9); far = 0; none = differ = other = 0; N = 400
for _ in range(N):
    n, cells = rng.choice([3, 5, 20, 40]), rng.choice([1, 2, 4]); weights = [rng.randint(1, 150) for _ in range(cells)]; m = [rng.uniform(2e4, 3e5) for _ in range(cells)]; g = rng.choice([1.5, 3, 10])
    rain = [[M if rng.random() < .01 else 0 if rng.random() < .06 else round(rng.gammavariate(g, x / g)) for x in m] for _ in range(n + 1)]
    t = np.array([[np.nan if v is M else v for v in row] for row in rain], np.float32) / np.float32(1000)
    stored = w['to_int16'](w['spi'](t[0], *w['gamma_fit'](t[1:])), 100).astype(float); stored[stored == -32768] = np.nan; code = w['cell_mean'](np.array([weights], float), (stored / 100)[None, None, :])[0][0]
    (a, why, K), score = r.spi_mean(list(enumerate(rain)), weights, (0, 1), [(i, i + 1) for i in range(1, n + 1)], fine=100, a=1000, b=1)
    differ += sum((s[0] if s[0] is not M else None) != (None if np.isnan(c) else int(c)) for s, c in zip(score, stored)); none += a is M
    if (a is M) != bool(np.isnan(code)): other += 1
    elif a is not M: far = max(far, abs(a / 1000 - code))
print(f'57: {N} made-up watersheds; cells whose hundredths differ {differ}; mean there in one and not in the other {other}; without a mean {none}; largest distance of the means {far:.6f}, where 0.0005 is the rounding to thousandths')
# 155
class Any:
    def __getattr__(self, k): return self
    def __call__(self, *a, **k): return self
maps = {}; made = []
class Ee(Any):
    def Image(self, x): maps[made[-1]] = x; raise StopIteration
v = {'ee': Ee(), 'datetime': datetime, 'GEEAccount': Any(), 'build_gee_helper_paths': Any(), 'is_gee_asset_exists': lambda a: False, 'get_gee_dir_path': lambda *a, **k: '', 'check_task_status': Any(), 'PAN_INDIA_LULC_V4_DATASET': 'map_'}
class Roi(Any):
    def getInfo(self): return 1
def ndvi(asset, folders, app, suffix, start, a, b, roi, desc, stop):
    made.append((a, b))
    try: v['inner'](asset, folders, app, suffix, start, a, b, roi, desc, stop)
    except StopIteration: pass
    return None, b
take('computing/misc/ndvi_time_series.py', ['_generate_data', '_generate_ndvi'], v); v['inner'] = v['_generate_ndvi']; v['_generate_ndvi'] = ndvi
with contextlib.redirect_stdout(io.StringIO()): v['_generate_data']('MWS', [], 'x', '', '', datetime.datetime(2017, 7, 1), datetime.datetime(2026, 6, 30), Roi(), 1, 150, 100)
day = lambda s: (datetime.date.fromisoformat(s) - datetime.date(1970, 1, 1)).days; A = day('2017-07-01'); same = total = 0
for k, (a, b) in enumerate(made):
    dates = range(day(a) + (14 if k else 0), day(b) + 1, 14); y = int(maps[a, b].split('_')[1]); got = r.by_date(A, 364, [1], {x: [8] for x in range(2010, 2030)}, [[8]], [(d, [0]) for d in dates]); total += len(got); same += sum(g[0] == y for g in got)
print('155: windows', [f'{a} to {b}, {maps[a, b]}' for a, b in made]); print(f'     dates with the same class map as the code, when the date of an end belongs to the window before: {same} of {total}')
