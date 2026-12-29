"""The finished programs that answer a part of these entries, the local code of entry 61, how close a tanh comes to a half, and what the fifth decimal of the line does. No Earth Engine."""
import ast, pathlib, random, subprocess, tempfile
import numpy as np
import rule as r
from rule import F, M, NIR, RED
ROOT = pathlib.Path(__file__).resolve().parents[5]; rng = random.Random(9)
pairs = [(rng.randint(-50, 16000), rng.randint(-50, 16000)) for _ in range(2000)] + [(0, 0), (M, 1), (1, M), (0, 7)]
with tempfile.TemporaryDirectory() as d:
    a, b = pathlib.Path(d, 'in'), pathlib.Path(d, 'out'); word = lambda v: 'M' if v is M else str(v); a.write_text(''.join(f'6 {z} {word(p)} {word(q)}\n' for z in (0, 1) for p, q in pairs))
    subprocess.run([ROOT / 'native/build/images/images', a, b], check=True, capture_output=True); got = b.read_text().split('\n')
want = [f"0 {word(r.index('difference', [], (p,), (q,), zero=z)[0])}" for z in ('none', 'zero') for p, q in pairs]
print('native/images, question 6:', len(want), 'pairs, different', sum(g != w for g, w in zip(got, want)))
table = subprocess.run([ROOT / 'native/build/indices/edges', 'table'], capture_output=True, text=True, check=True).stdout.split('\n'); flags = [tuple(map(int, l.split())) for l in table if len(l.split()) == 2]; idx = [tuple(map(int, l.split())) for l in table if len(l.split()) == 3]
mine = {q: int(r.clear([(q, 1031, [0, 3])])[0] == 0) for q in range(65536)}
print('native/indices, is_clear:', len(flags), 'quality numbers, different', sum(mine[q] != c for q, c in flags))
lim = (0, 16000, 1); print('native/indices, index_of:', len(idx), 'pairs, different', sum((r.index('difference', [], (n, (), lim), (b, (), lim), zero='none', a=10**4)[0] or 0, r.index('difference', [], (n, (), lim), (b, (), lim), zero='none', a=10**4)[1] > 0) != ((0, True) if v == -10**6 else (v, False)) for n, b, v in idx))
tree = ast.parse((ROOT / '.tools/core-stack-backend/computing/drought/local/vegetation.py').read_text()); where = {'np': np, 'STATE_NODATA': 65535, 'REFLECTANCE_NODATA': -28672}
exec(compile(ast.Module([n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in ('clear_mask', 'normalized_difference')], []), 'vegetation.py', 'exec'), where)
print('local code of 61, clear flag: different', int((where['clear_mask'](np.arange(65536)) != np.array([mine[q] == 1 for q in range(65536)])).sum()), 'of 65536')
real = [(p, q) for p, q in pairs if None not in (p, q)] + [(300, -80), (5, -5)]; g = where['normalized_difference'](*zip(*real)); w = [r.index('difference', [], (p,), (q,), below='use', zero='none')[0] for p, q in real]
print('local code of 61, index:', len(real), 'pairs, different', sum((v is M) != bool(np.isnan(x)) or (v is not M and abs(float(x) * 1e6 - v) > 1) for x, v in zip(g, w)))
near = 1.0; line = [r.forth(*r.SR)]
for _ in range(200_000):
    p, q = rng.randint(7300, 43000), rng.randint(7300, 43000); x, y = 275 * p - 2_000_000, 275 * q - 2_000_000; v = r.tanh(F(x - y, x + y)**2, 20) * 10**6 + F(1, 2); near = min(near, float(abs(v - round(v))))
print(f'closest that millionths of a tanh came to a half, 200,000 pairs: {near:.1e}')
short = {k: ([m - m % 10 for m in r.SLOPE[k]], [c - c % 10 for c in r.OFFSET[k]]) for k in r.SLOPE}; ends = [abs(v) % 10 for k in r.SLOPE for v in r.SLOPE[k] + r.OFFSET[k]]
print('last digits of the 24 numbers in units of 0.00001:', {e: ends.count(e) for e in sorted(set(ends))})
worst = 0
for sensor in ('OLI', 'MSI'):
    for _ in range(5000):
        p, q = rng.randint(100, 6000), rng.randint(100, 6000); ten = [r.forth(1, 0, 10**4)]; full = lambda j: ten + [r.to_etm(sensor, j)]; cut = lambda j: ten + [('back', short[sensor][0][j], short[sensor][1][j], 10**5)]
        worst = max(worst, abs(r.index('difference', [], (p, full(NIR)), (q, full(RED)))[0] - r.index('difference', [], (p, cut(NIR)), (q, cut(RED)))[0]))
print('largest change of an NDVI without that digit, millionths:', worst)
