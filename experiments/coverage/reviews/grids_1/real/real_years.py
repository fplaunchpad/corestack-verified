"""Section 6 on a real series. REAL: GLC-FCS30D of 2005, 2010, 2015 and 2020 for Chik Ballapur (30 m). ASSUMED: its classes put into those of CoRE Stack: 10, 11, 12, 20 (crops) -> 8 one crop; 51 to 92 (forest) -> 6; 120 to 122 shrubs -> 12;
130 grass, 140, 150 to 153 sparse, 200 to 202 bare -> 7; 190 built -> 1; 210 water -> 2; 180 to 187 wetland -> 3; else missing. Every 5th pixel both ways."""
import os
import pathlib, subprocess, collections, itertools, numpy as np, rasterio, time
H = pathlib.Path(os.environ['OUT']); RUN = H/'work/prog/grids'; T = H/'real'; P = os.environ['REPO']+'/native/build/pipelines/D/glc_%d.tif'
Y = (2005, 2010, 2015, 2020); a = [rasterio.open(P % y).read(1)[::5, ::5] for y in Y]; print('shape', a[0].shape, 'codes', sorted(set(np.unique(np.stack(a)))))
def m(c):
    c = int(c)
    return 8 if c in (10, 11, 12, 20) else 6 if 51 <= c <= 92 else 12 if 120 <= c <= 122 else 7 if c in (130, 140, 150, 152, 153, 200, 201, 202) else 1 if c == 190 else 2 if c == 210 else 3 if 180 <= c <= 187 else None
px = [tuple(map(m, v)) for v in zip(*(x.ravel() for x in a))]; px = [p for p in px if any(p)]
def ask(px, skip, tie):
    q = [6, skip, tie, len(px[0]), len(px)] + [w for p in px for w in [len(p)] + [z for v in p for z in ([0] if v is None else [1, v])]]
    (T/'yin').write_text(' '.join(map(str, q))+'\n'); subprocess.run([str(RUN), str(T/'yin'), str(T/'yout')], check=True, capture_output=True); a = list(map(int, (T/'yout').read_text().split())); assert a[0] == 0; i = 1; out = []
    for _ in px:
        if a[i]: c = a[i+1]; i += 2
        else: c = None; i += 1
        out.append((c, *a[i:i+3])); i += 3
    assert i == len(a); return out
def mine(p, tie):
    k = [v for v in p if v]; c = collections.Counter(k); m = max(c.values()); L = [x for x in c if c[x] == m]
    if len(L) == 1: r = L[0]
    elif tie == 0: r = min(L)
    elif tie == 2: r = [v for v in k if v in L][-1]
    elif tie == 3: r = None
    else: n = len(p); r = min((abs(2*(y+1)-(n+1)), y, v) for y, v in enumerate(p) if v in L)[2]
    return r, m, len(k), int(len(L) > 1)
for name, q in (('four years', px), ('the latest three', [p[1:] for p in px if any(p[1:])])):
    r = {t: ask(q, 1, t) for t in range(4)}; print(name, len(q), 'pixels, right by a second count:', all(r[t] == [mine(p, t) for p in q] for t in range(4)))
    ch = [i for i, p in enumerate(q) if len({v for v in p if v}) > 1]; tied = [i for i in ch if r[0][i][3]]; print(f'  changed at least once {len(ch)/len(q):.1%}; tied {len(tied)/len(q):.2%}; class by tie differs from low: middle {sum(r[1][i][0] != r[0][i][0] for i in range(len(q)))/len(q):.2%}, late {sum(r[2][i][0] != r[0][i][0] for i in range(len(q)))/len(q):.2%}')
    tc = [i for i, p in enumerate(q) if {v for v in p if v} == {6, 8}]; print(f'  land that was both trees and crops and nothing else: {len(tc)}; low says trees for {sum(r[0][i][0] == 6 for i in tc)}, of these by a tie {sum(r[0][i][3] for i in tc)}; crops for {sum(r[0][i][0] == 8 for i in tc)}')
    last = [i for i in ch if q[i][-1] and r[0][i][0] != q[i][-1]]; print(f'  the class is not that of the latest year for {len(last)/len(q):.1%} of all, {len(last)/len(ch):.1%} of the changed ones'); f = [i for i, p in enumerate(q) if p[-1] and p[-1] != 6 and r[0][i][0] == 6]; print(f'  called trees and not trees in the latest year: {len(f)} of {sum(x[0] == 6 for x in r[0])} called trees')
