"""Entry 6: the project's own _fill_raster_band with the GDAL of the installed rasterio, against rule 8.
usage: check_fill.py FILE, a copy of computing/hydrology_gpu/et_download.py at 800ff992. Only its two functions are taken out and run."""
import ast, collections, math, pathlib, random, sys, warnings
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent)); warnings.simplefilter('ignore')
from fractions import Fraction as F
import numpy as np, rasterio
from rasterio.fill import fillnodata
import rule as r
print('rasterio', rasterio.__version__, 'GDAL', rasterio.__gdal_version__)
tree = ast.parse(pathlib.Path(sys.argv[1]).read_text()); w = {'np': np, 'fillnodata': fillnodata}
exec(compile(ast.Module([n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in ('_invalid_pixel_mask', '_fill_raster_band')], []), 'et_download.py', 'exec'), w)
M = None
def code(rows, reach=None, smooth=0):
    v = np.array([[-9999.0 if x is M else x for x in q] for q in rows], 'float32')
    return w['_fill_raster_band'](v, -9999.0, max_search_distance=float(max(v.shape) if reach is None else reach), smoothing_iterations=smooth)[0]
def last_column(rows, j, reach):
    """GDAL looks to the right up to the last column. In the last column itself this is the own column, so its nearest cell above and below count twice."""
    x = len(rows[0]) - 1; ok = [(p, y) for y, q in enumerate(rows) for p, v in enumerate(q) if v is not M and v >= 0]; near = [(n, rows[who[0][1]][who[0][0]]) for n, who in r.quarters(rows, ok, x, j, x + 1, len(rows)) if n and n <= reach**2]
    for step in (-1, 1):
        for y in range(j + step, len(rows) if step > 0 else -1, step):
            if (x, y) in ok:
                if abs(y - j) <= reach: near.append(((y - j)**2, rows[y][x]))
                break
    return sum(v / math.sqrt(n) for n, v in near) / sum(1 / math.sqrt(n) for n, v in near)
def tied(rows, i, j, reach):
    ok = [(x, y) for y, q in enumerate(rows) for x, v in enumerate(q) if v is not M and v >= 0]
    return [n for n, who in r.quarters(rows, ok, i, j, len(rows[0]), len(rows)) if n and n <= reach**2 and len({rows[y][x] for x, y in who}) > 1]
# which of two equally near cells GDAL takes: its test is n < (√n as a double)²
later = lambda n: math.sqrt(n) * math.sqrt(n) > n
rng = random.Random(6); seen = collections.Counter(); worst = 0.0
for trial in range(900):
    W, H = rng.randint(1, 14), rng.randint(1, 14); share = rng.choice([.03, .1, .4, .8]); rows = [[rng.randint(0, 9000) if rng.random() < share else rng.choice([M, M, -5]) for _ in range(W)] for _ in range(H)]
    if not any(v is not M and v >= 0 for q in rows for v in q): seen['no value: raises'] += 1; continue
    reach = rng.choice([None, None, 2, 5]); g = code(rows, reach); R = max(W, H) if reach is None else reach
    col, why = r.fill(rows, 0, R, 'column', 1000); row, _ = r.fill(rows, 0, R, 'row', 1000)
    for y in range(H):
        for x in range(W):
            if why[y][x] == 0: seen['valid, kept'] += g[y, x] == rows[y][x]; seen['valid, changed'] += g[y, x] != rows[y][x]; continue
            if why[y][x] == 2: seen['no cell in reach, code 0' if g[y, x] == 0 else 'no cell in reach, other'] += 1; continue
            t = tied(rows, x, y, R); kind = {later(n) for n in t}
            if len(kind) > 1: seen['ties of both kinds, not compared'] += 1; continue
            if x == W - 1 and not t: seen['last column, equal to the rule with the own column twice' if abs(float(g[y, x]) - last_column(rows, y, R)) < .001 else 'last column, not explained'] += 1; continue
            if x == W - 1: seen['last column with a tie, not compared'] += 1; continue
            want = (row if kind == {True} else col)[y][x]; d = abs(float(g[y, x]) * 1000 - want); worst = max(worst, d); seen[('no tie' if not t else 'tie, row taken' if kind == {True} else 'tie, column taken') + (', equal' if d <= 1 else ', DIFFERENT')] += 1
print(dict(seen)); print(f'largest distance {worst:.3f} thousandths of a unit, values up to 9,000 in 32 bits')
sums = [n for n in range(1, 90001) if len({(a, math.isqrt(n - a * a)) for a in range(math.isqrt(n) + 1) if math.isqrt(n - a * a)**2 == n - a * a}) > 1]
print(f'squared distances up to 300 cells that two cells can share: {len(sums)}; the row is taken for {sum(map(later, sums))}, the column for the others. The first:', [(n, 'row' if later(n) else 'column') for n in sums[:8]])
print('faults'); c = np.array2string
print(' 5 by 5, one value 7 in a corner:\n', code([[7] + [M] * 4] + [[M] * 5] * 4)); print(' a row 0 M 9:', code([[0, M, 9]]), ' 5 -1 7:', code([[5, -1, 7]]))
a = [[M] * 3 for _ in range(3)]; a[0][1], a[0][0], a[2][2] = 10, 40, 70; b = [q[::-1] for q in a]; print(' the same raster and its mirror image, middle cell:', code(a)[1, 1], code(b)[1, 1], ' rule', r.fill(a)[0][1][1], r.fill(b)[0][1][1])
print(' last column, 0 above and 90 to the lower left:', code([[M, 0], [M, M], [90, M]])[1, 1], ' rule', r.fill([[M, 0], [M, M], [90, M]], a=1000)[0][1][1] / 1000, ' mirrored:', code([[0, M], [M, M], [M, 90]])[1, 0]); print(' reach 0, one row 7 M M M:', code([[7, M, M, M]], 0))
print(' far values: a row 5 and then 6 gaps and 9, reach 3:', code([[5] + [M] * 6 + [9]], 3))
print('longest whole number in a comparison of roots:', r.digits[0], 'digits')
r.digits[0] = 0
for _ in range(2000):
    n = [rng.randint(1, 2 * 4000**2) for _ in range(4)]; v = [rng.randint(0, 10**15) for _ in n]; k = rng.randint(0, 10**15); m = math.lcm(*n); r.four([((2 * q * 10**9 - (2 * k - 1)) * (m // p) * s, p) for q, p, s in zip(v, n, (1, 1, -1, -1))])
print('with the largest inputs:', r.digits[0], 'digits')
near = 1.0
for _ in range(20000):
    n = [rng.randint(1, 5000) for _ in range(4)]; v = [rng.randint(0, 10**9) for _ in n]; q = [r.dec(F(1)) / r.D(p).sqrt() for p in n]; x = sum(a * b for a, b in zip(q, map(r.D, v))) / sum(q); near = min(near, float(abs(x + r.D('.5') - (x + r.D('.5')).to_integral_value())))
print(f'20,000 cells with four neighbours: closest to a half {near:.1e}')
