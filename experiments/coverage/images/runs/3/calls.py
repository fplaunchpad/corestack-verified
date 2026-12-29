"""What the finished programs answer already: entry 3 by native/overlaps, and one image of entries 148, 155 and 230 by native/sites, run on the pixels kept in found.json. Asks nothing; $PY after places_env.sh, and both programs built."""
import importlib.util, json, pathlib, struct, subprocess, sys, tempfile
HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parents[4]; F = json.loads((HERE / 'found.json').read_text()); out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp())
sys.argv = ['facts_7.py']; import contextlib, io
with contextlib.redirect_stdout(io.StringIO()): s = importlib.util.spec_from_file_location('f7', HERE / 'facts_7.py'); f7 = importlib.util.module_from_spec(s); s.loader.exec_module(f7)
# entry 3: a map in thousandths of a mm, below 0 where there is none; positions in millionths of a degree, so u = 10000
px = F['3 the pixels of Bundelkhand']['answer']['list']; X = sorted({round(p[0], 3) for p in px}); Y = sorted({round(p[1], 3) for p in px}, reverse=True); v = {(round(x, 3), round(y, 3)): -1 if e < 0 else round(e * 1000) for x, y, e in px}
text = 'mean 0 1 steps 10000\n' + ''.join('shape part ring ' + ' '.join(f'{round(x * 1e6)} {round(y * 1e6)}' for x, y in s) + '\n' for s in f7.SHAPES) + f'map {round(X[0] * 1e6) - 5000} {round(Y[0] * 1e6) + 5000} 10000 10000 {len(Y)} {len(X)} 1000\n' + ''.join('row ' + ' '.join(str(v[x, y]) for x in X) + '\n' for y in Y)
def overlaps(t): (out / 'in').write_text(t); return subprocess.run([ROOT / 'native/build/overlaps_proof/run', out / 'in'], capture_output=True, text=True).stdout.split('\n')
a = overlaps(text)
print('overlaps', a[:4]); m = {int(l.split()[0]) - 1: l.split()[2] for l in a if ' mean ' in l}; k = {int(l.split()[0]) - 1: int(l.split()[2]) for l in a if ' known ' in l}
d = [abs(int(m[r[1]]) / 1e4 - r[2]) for r in f7.rows if r[7]]; print('entry 3:', len(m), 'shapes, largest difference from the exact mean of facts_7.py, which is given in tenths:', round(max(d), 3), 'mm; shapes with a known share below 1:', sum(x < 1000000 for x in k.values()))
# entry 155: the crop pixels of one watershed, weights are the parts of the pixels in millionths
from shapely.geometry import shape, box
from shapely.prepared import prep
W = shape([f for f in json.loads((ROOT / 'native/build/india/watersheds.json').read_text())['features'] if f['properties']['uid'] == '3_7453'][0]['geometry']); P = prep(W); h = 15 / 111319.49079327358; val, wei = [], []
for x, y, n, c in F['155 3_7453 the pixels, and 50 m around']['answer']['list']:
    b = box(x - h, y - h, x + h, y + h); w = 10 ** 6 if P.contains(b) else round(W.intersection(b).area / (2 * h) ** 2 * 1e6)
    if w: val.append(round(n * 1e6) if c in (8, 9, 10, 11) and n > -8 else -10 ** 18); wei.append(w)
(out / 'q').write_bytes(struct.pack(f'<{4 + 2 * len(val)}q', 1, 0, 0, len(val), *val, *wei)); subprocess.run([ROOT / 'native/build/sites/sites', out / 'q', out / 'a'], check=True, capture_output=True); print('sites: 0, count, known share, mean, smallest, percentile:', (out / 'a').read_text().split(), '| Earth Engine', F['155 3_7453 mean']['answer']['crop_2023-01-21'])
