"""Which formula gives the slopes kept by slope_9a.py and slope_9c.py, and does the exact test of rule_10.md, section 4, decide as Earth Engine does? No request is made."""
import json, math, pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
import numpy as np
from rule import steep, nearest, F, M
f = json.loads(pathlib.Path(__file__).with_name('slope.json').read_text()); GONE = -99999; P = 0.000833333333333; R = 6371007.1809; DEGREE = 111_195_052
squares = {k: {q: np.array(v) for q, v in r.items()} for k, r in f.items() if 'h' in r and not k.startswith('output')}
def angle(x, y, la, r=R): d = 2 * math.radians(P) * r; return math.degrees(math.atan(math.hypot(x / (d * math.cos(math.radians(la))), y / d)))
row = lambda la: round((60 - la) / P - .5); centre = lambda la: nearest((60 - F(2 * row(la) + 1, 2400)) * 10**9)
cells, gaps, eight = [], {}, []
for k, r in squares.items():
    h, s = r['h'], r['s']
    for i in range(1, h.shape[0] - 1):
        for j in range(1, h.shape[1] - 1):
            four = [h[i, j-1], h[i, j+1], h[i+1, j], h[i-1, j]]; lost = GONE in four; key = 'centre missing' if h[i, j] == GONE else 'a neighbour of the four missing' if lost else 'only a corner missing' if (h[i-1:i+2, j-1:j+2] == GONE).any() else 'all there'
            g = gaps.setdefault(key, [0, 0]); g[0] += 1; g[1] += s[i, j] == GONE
            if s[i, j] != GONE: cells.append((*map(int, four), r['latitude'][i, j], s[i, j]))
            if key == 'all there': w = h[i-1:i+2, j-1:j+2]; o = np.array([1, 2, 1]); eight.append(abs(angle((w[:, 2] @ o - w[:, 0] @ o) / 4, (w[0] @ o - w[2] @ o) / 4, r['latitude'][i, j]) - s[i, j]))
print(len(cells), 'cells with a slope, latitudes', sorted({round(c[4], 1) for c in cells}))
for name, r in (('6,371,007.1809 m', R), ('6,371,008.8 m', 6371008.8), ('6,378,137 m', 6378137)): print(f'  sphere of {name}: largest difference {max(abs(angle(c[1]-c[0], c[3]-c[2], c[4], r) - c[5]) for c in cells):.1e} degrees')
print(f'  the formula of Horn, eight neighbours: {max(eight):.1f} degrees'); print('  cells, and those without a slope:', {k: tuple(map(int, v)) for k, v in gaps.items()})
near = [(*(p[f'elevation_{q}'] for q in ('-1_0', '1_0', '0_1', '0_-1')), p['latitude'], p['s']) for k in f if k.startswith('close') for q in f[k]['features'] for p in [q['properties']]]
print(len(near), 'cells within 0.05 degrees of 30; largest difference', f'{max(abs(angle(c[1]-c[0], c[3]-c[2], c[4]) - c[5]) for c in near):.1e}', '; nearest to 30:', f'{min(abs(c[5] - 30) for c in near):.1e}')
test = lambda deg: [(steep(*map(int, c[:4]), centre(c[4]), 1200, deg), int(c[5] >= 30)) for c in cells + near]
for deg in (DEGREE, 111_319_491): t = test(deg); print(f'  exact test with a degree of {deg} mm: {sum(a == b for a, b in t)} of {len(t)} as Earth Engine, {sum(b for _, b in t)} of them steep')
own = {(row(la), round((lo + 180) / P - .5)): s for r in squares.values() for la, lo, s in zip(r['latitude'].flat, r['longitude'].flat, r['s'].flat)}
place = lambda r: [own.get((math.floor((60 - la) / P), math.floor((lo + 180) / P))) for la, lo in zip(r['latitude'].flat, r['longitude'].flat)]
for k in f:
    r = {q: np.array(v) for q, v in f[k].items()} if k.startswith(('output', 'label')) else None
    if r is None: continue
    n = place(r)
    if 's' in r: d = [(a, b) for a, b in zip(r['s'].flat, n) if b is not None]; print(f'{k}: {len(d)} pixels, all with the slope of the own cell of the model in 32 bits: {all(float(np.float32(b)) == a for a, b in d)}')
    else: d = [(a == 6, b >= 30) for a, b in zip(r['l'].flat, n) if b is not None]; print(f'{k}: {len(d)} pixels, {sum(a == b for a, b in d)} as the slope of the own cell, {sum(a for a, _ in d)} changed to 6')
# how close can a slope of whole heights come to 30 degrees, for all rows from 6 to 38 degrees north
best = (9,); inside = 0; total = 0; tan2 = math.tan(math.radians(30))**2; s = 2 * math.radians(P) * R; LOW = 30 - 2**-20
for k in range(22 * 1200, 54 * 1200):
    la = 60 - (k + .5) / 1200; c = math.cos(math.radians(la)); x = np.arange(0, int(s * c * .578) + 2); y = np.sqrt(np.maximum(tan2 * s * s - (x / c)**2, 0))
    for yy in (np.floor(y), np.ceil(y)):
        t = np.degrees(np.arctan(np.hypot(x / (s * c), yy / s))); e = abs(t - 30); i = e.argmin(); total += len(t); inside += int(((t >= LOW) & (t < 30)).sum()); best = min(best, (float(e[i]), k, int(x[i]), int(yy[i])))
print(f'all rows from 6 to 38 N, for each step x the two steps y about the limit, {total} cases: the nearest to 30 is {best[0]:.1e} degrees away (row {best[1]}, x {best[2]}, y {best[3]}); {inside} lie below 30 by less than 2^-20 and become 30 in 32 bits')
