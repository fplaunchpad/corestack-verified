"""The program on Chintamani: 114 watersheds, seasons 2017 to 2025. compare.py [again]
Runs prepare.py when its files are missing, or with `again`, then the program in three processes. Compares the lists of
pixels with those of Shapely, the numbers with those of native/indices, the classes with those of the finished pipeline
and with the published ones. Stops with 1 when a figure is not the one of README.md."""
import contextlib, io, json, subprocess, sys, time; from concurrent.futures import ThreadPoolExecutor
import numpy as np
from prepare import *
import second as S
bad = 0
def figure(name, got, want):
    global bad; bad += bool(got != want); print(f'{name}: {got}', '' if got == want else f'  WRONG, expected {want}')
if 'again' in sys.argv or not all((OUT / f'real{p}.bin').exists() for p in range(3)):
    subprocess.run([sys.executable, str(here / 'prepare.py'), '3'], check=True)
t0 = time.time()
with ThreadPoolExecutor(3) as pool: parts = list(pool.map(lambda p: answers(OUT / f'real{p}.bin'), range(3)))
print(f'the program: {time.time() - t0:.1f} s in three processes'); out = [parts[i % 3][i // 3] for i in range(114)]
figure('watersheds with an answer', sum('drought' in o for o in out), 114)
with contextlib.redirect_stdout(io.StringIO()): import drought as D

print('\n== Pixels of 500 m, against Shapely and floating point ==')
figure('pixels of the watersheds', sum(len(o['cells']) for o in out), 6579)
figure('lists of rain cells that differ', sum(o['cells'] != D.cell.ravel()[p].tolist() for o, p in zip(out, D.OF)), 0)
figure('lists of cropland that differ', sum(o['crop'] != p.tolist() for o, p in zip(out, D.CROP)), 0)
g = S.Grid(*grid()[:3], D.r0, D.c0, D.h, D.w); corners = [c for s in C.shapes() for p in outline(s) for r in p for c in r]
far = max(max(abs(a / 1e15 - b) for a, b in zip(S.flat(*c), C.sinusoidal(*c))) for c in corners)
figure('corners', len(corners), 57022)
figure('  more than 5 nm from the projection in floating point', sum(max(abs(a / 1e15 - b) for a, b in zip(S.flat(*c),
    C.sinusoidal(*c))) > 5e-9 for c in corners), 0)
figure('second.py finds the same pixels in every tenth watershed', all(S.pixels(g, outline(s)) == D.OF[i].tolist() for i,
    s in list(enumerate(C.shapes()))[::10]), True)

print('\n== Numbers of the weather, against native/indices ==')
X = np.load(NATIVE / 'build/indices/real.npz'); get = lambda k, w: np.array([o[k] for o in out]).reshape(114, 9, w).transpose(1,
    0, 2)
rain, normal, vci, mai, spi, known = get('week_rain', 52), get('week_normal', 52), get('vci', 22), get('mai', 22), get('spi',
    22), get('spi_known', 22)
for name, a, b in (('rain', rain[:, :, 18:43], X['rain']), ('normal', normal[:, :, 18:43], X['normal']), ('vci', vci, X['vci']),
    ('mai', mai, X['mai'])):
    figure(f'{name}: {a.size} numbers, differ', int((a != b).sum()), 0)
figure('weeks in no season with a number', int((rain[:, :, np.r_[:18, 43:52]] != -1).sum() + (normal[:, :, np.r_[:18,
    43:52]] != -1).sum()), 0)
figure('spi: known', int(known.sum()), 22572)
figure('  on another side of -1.5', int(((spi < -15000) != (X['spi'] == -1501)).sum()), 0)

print('\n== The finished pipeline, native/build/chain.json ==')
chain = json.loads((NATIVE / 'build/chain.json').read_text())
names = ['sown', 'kharif', 'cropped', 'intensity', 'ofLargest', 'perLargest']
old = [chain[u] for u in C.UIDS]
figure('crop figures that differ', sum(a != [b[k] for k in names] for o, c in zip(out, old) for a, b in zip(o['crops'],
    c['crops'], strict=True)), 0)
L = np.array([[d['labels'] for d in o['drought']] for o in out])
L0 = np.array([[d['labels'] for d in c['drought']] for c in old])
figure('weeks with another class', int((L != L0).sum()), 12); have = lambda n, *s: np.fromfile(NATIVE / f'build/inputs/{n}.bin',
    '<i4').reshape(s)
other = [(i, j, k) for i in range(114) for j in range(9) for k, (a, b) in enumerate(zip(out[i]['drought'][j]['windows'],
    old[i]['drought'][j]['windows'])) if a != b]; before = have('spi', 9, 22, 114)
figure('  windows', len(other), 3)
figure('  where the SPI of the mean rain is under -1.5, and the mean SPI of the cells is not', sum(bool(spi[j, i,
    k] < -15000 <= before[j, k, i]) for i, j, k in other), 3)
figure('seasons with another onset', sum(d['onset'] != e['onset'] for o, c in zip(out, old) for d, e in zip(o['drought'],
    c['drought'])), 0)
figure('  or longest dry spell', sum(d['spell'] != e['drySpell'] for o, c in zip(out, old) for d, e in zip(o['drought'],
    c['drought'])), 0)

print('\n== The published classes, from the onset on ==')
P = have('published_labels', 9, 114, 22); same = tot = 0; differ = {}
for j in range(9):
    for i in range(114):
        l = [v for v in P[j, i] if v >= 0]; m = L[i, j][out[i]['drought'][j]['onset']:].tolist(); assert len(l) == len(m)
        tot += len(l)
        for k, (a, b) in enumerate(zip(l, m)):
            same += a == b
            if a != b: differ[2017 + j, b, a] = differ.get((2017 + j, b, a), 0) + 1
figure('weeks', tot, 21619); figure('  with the published class', same, 21582)
print('  year, class here, published class: weeks', differ)
level = lambda a, b: 2 if 4 * a <= 3 * b else 1 if 20 * a < 17 * b else 0
sown = [(i, j) for i in range(114) for j, d in enumerate(out[i]['drought']) if level(d['sown'], d['usual']) != level(D.sown[j,
    i], 100)]
swapped = np.array(X['labels']); both = sum(int((L[i, j] != swapped[j, i]).sum()) for i in range(114) for j in range(9))
figure('seasons where the sown land of the 10 m pixels has another level than the share by 500 m pixels', len(sown), 10)
figure('  of them with another class', sum(bool((L[i, j] != swapped[j, i]).any()) for i, j in sown), 4)
figure('  weeks with another class in all seasons', both, 13)
figure('  in these seasons', sum(int((L[i, j] != swapped[j, i]).sum()) for i, j in sown), 13)
print('\nfigures that are wrong:', bad); sys.exit(bad > 0)
