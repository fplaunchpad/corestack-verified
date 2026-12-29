"""Items 8, 9 and 11, and sections 10 to 12. Fires are MADE UP (no fire data here); watersheds, slopes and the function of CoRE Stack are real."""
from common13 import *
import importlib.util, io, contextlib, numpy as np, rasterio, random
from rasterio.features import rasterize
sp = importlib.util.spec_from_file_location('process_profile', ROOT / '.tools/core-stack-backend/computing/plantation/utils/process_profile.py'); P = importlib.util.module_from_spec(sp); sp.loader.exec_module(P)
def code(s):
    with contextlib.redirect_stdout(io.StringIO()):
        try: return P.generate_labels_and_ranges(s)
        except Exception as e: return type(e).__name__
for s in ('5-10', '5-10, 30-20', '30-20', '10-5', '5-10, 7', '7', '5-10,20-30', '-5-10', '5-10, 10-15', '<5, >9'): print(repr(s), 'code', code(s), 'rule', ask(M.profile(s))[0])
F = json.load(open(INDIA / 'watersheds.json'))['features']; from shapely.geometry import shape, box
S = [shape(f['geometry']) for f in F]; r = random.Random(4); rows = []; d = .00336
for s in S:   # pixels of a satellite of some 375 m, and one fire day in one pixel of 25, over 21 years
    w, so, e, n = s.bounds; px = [s.intersection(box(x * d, y * d, x * d + d, y * d + d)).area / d / d for x in range(math.floor(w / d), math.ceil(e / d)) for y in range(math.floor(so / d), math.ceil(n / d))]; rows.append([max(1, round(p * 10 ** 6)) for p in px if p > 1e-6])
def days(least, dens): return ask(*[M.fires(21, least, [(p, 0, 0, 1 if r2.random() < dens else 0) for p in ps]) for ps, r2 in zip(rows, map(random.Random, range(len(rows))))])
for dens in (.002, .01, .04):
    out = {'small': [0, 0], 'large': [0, 0]}; order = sorted(range(len(rows)), key=lambda i: sum(rows[i])); half = set(order[:57]); tot = {k: [0, 0] for k in out}
    for least in (0, 1000):
        for i, a in enumerate(days(least, dens)):
            k = 'small' if i in half else 'large'; f = a[1:]; v = f[-3] if f[-4] else 0; tot[k][least > 0] += v; out[k][least > 0] += v > 0
    print('made-up fires', dens, 'watersheds with fire days, least 0 and 1 day:', out, 'days lost', {k: f'{100 * (1 - b / a):.1f}%' if a else '-' for k, (a, b) in tot.items()})
print('pixels cut by the border: small', round(np.mean([np.mean([p < 999_999 for p in rows[i]]) for i in order[:57]]), 2), 'large', round(np.mean([np.mean([p < 999_999 for p in rows[i]]) for i in order[57:]]), 2))
a, = ask(M.fires(21, 0, [(10 ** 6, 5, 5, 21), (10 ** 6, None, None, None), (10 ** 6, None, None, None)])); print('three pixels, days of two unknown:', a, '-> days / all part', a[-3] / 3, ', days / part with known days', a[-3])
with rasterio.open(PIPE / 'E/slope.tif') as q: Z = q.read(1).astype(float); Z = Z[(Z > 0) & (Z < 90)]
print('slope map', Z.size, 'quartiles in degrees', np.percentile(Z, [50, 95, 99.9]).round(2)); t = [Fraction_(z) for z in ()] if False else None
from fractions import Fraction as Fr
v = np.percentile(Z, [50, 95, 99.9]); print('gradient by section 12', [ask(M.slope((x.numerator, x.denominator)))[0] for x in (Fr(math.tan(math.radians(z)) ** 2).limit_denominator(10 ** 12) for z in v)])
print('dry soil: 75, 55 ->', ask(M.dry(7500), M.dry(5500)), 'the runoff of the code uses', [round(4.2 * c / (10 - .058 * c), 2) for c in (75, 55)])
