"""classify_checkdams of 800ff992, read from git and run in memory (nothing of it is kept), against mine.py. scikit-learn is replaced by numpy."""
import subprocess, sys, types, random, io, contextlib, pathlib
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import mine
src = subprocess.run(['git', '-C', __import__('os').environ['REPO'] + '/.tools/core-stack-backend', 'show', '800ff992:gee_computing/utils.py'], capture_output=True, text=True, check=True).stdout
src = src[src.index('def calculate_slopes_with_smoothing'):src.index('def plot_intervals')] + src[src.index('def classify_checkdams('):]
class L:
    def fit(s, x, y): s.mx = x.mean(0); s.my = y.mean(0); s.coef_ = np.linalg.lstsq(x - s.mx, y - s.my, rcond=1e-14)[0].T; return s
    def predict(s, x): return s.my + (x - s.mx) @ s.coef_.T
class Poly:
    def __init__(s, degree): s.d = degree
    def fit_transform(s, x): return np.hstack([x.astype(float) ** k for k in range(s.d + 1)])
for n, a in (('sklearn', {}), ('sklearn.linear_model', {'LinearRegression': L}), ('sklearn.preprocessing', {'PolynomialFeatures': Poly})): m = types.ModuleType(n); m.__dict__.update(a); sys.modules[n] = m
g = {'np': np}; exec(src, g); r = random.Random(5); bad = tail = last = 0
def code(l, deg=8, th=.01):
    with contextlib.redirect_stdout(io.StringIO()): a, b, z = g['classify_checkdams']([l], deg, th)
    return z[0]['zoi'], int(0 in a)
for t in range(1500):
    n = 29 if t % 3 else r.choice((8, 9, 10, 13, 22, 25, 26, 28)); deg = 8 if t % 2 else 2; s = r.choice((.005, .02)); l = [round(-r.choice((0, .001, .003)) * i + r.gauss(0, s), 6) for i in range(n)]
    w = mine.rings(10000, deg, 1, 100, 50, 1, 1, [round(v * 1e6) for v in l]); mineans = (w[1] if w[2] == 0 else 400, w[3]); bad += code(l, deg) != mineans
print('project against words:', bad, 'of 1500 differ')
# Does the last piece count for the flag? Slopes given outright, so that only the last piece falls.
for n in (8, 25, 26, 29):
    J = -(-(n - 1) // 3); g['calculate_slopes_with_smoothing'] = lambda v, d, J=J: ([], [], [(0. if j < J - 1 else -1., None, None) for j in range(J)]); print(n, 'rings,', J, 'pieces, only the last falls: distance and flag', code([0] * n))
