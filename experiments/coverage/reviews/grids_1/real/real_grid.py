"""Section 2 on a real tehsil. REAL: the 443 villages of Chintamani (layer panchayat_boundaries). ASSUMED: their union is the border of the tehsil (CoRE Stack reads an SOI tehsil layer we do not have).
Runs the proved program, shapely, and gen_grids of CoRE Stack taken from its own file (executed, not copied)."""
import os
import json, sys, time, subprocess, math, ast, os, pathlib, random
from shapely.geometry import shape, Polygon, box
from shapely.ops import unary_union
import shapely
H = pathlib.Path(os.environ['OUT']); RUN = H/'work/prog/grids'; T = H/'real'
P = os.environ['REPO']+'/native/build/pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json'
v = [shape(f['geometry']).buffer(0) for f in json.load(open(P))['features']]
U = 10**15; S = 4*10**12; I = lambda p: (round(p[0]*U), round(p[1]*U))
def polys(g): return list(getattr(g, 'geoms', [g]))
def line(shapes, by, holes, least=300, side=S):
    w = [2, by, holes, side, least, len(shapes)]
    for p in shapes:
        r = [p.exterior, *p.interiors]; w.append(len(r))
        for q in r:
            c = [I(x) for x in q.coords[:-1]]; w.append(len(c)); w += [z for x in c for z in x]
    return ' '.join(map(str, w))
def run(text):
    (T/'in').write_text(text + '\n'); t = time.time(); r = subprocess.run(['/usr/bin/time', '-l', str(RUN), str(T/'in'), str(T/'out')], capture_output=True, text=True); t = time.time() - t
    mem = int([l for l in r.stderr.split('\n') if 'maximum resident' in l][0].split()[0]) / 1e9; return list(map(int, (T/'out').read_text().split())), t, mem
def read(a):
    assert a[0] == 0, a[:3]; out = []; i = 2
    for _ in range(a[1]):
        n = a[i]; i += 1; c = [tuple(a[i+3*k:i+3*k+3]) for k in range(n)]; i += 3*n
        if a[i]: left = a[i+1]; i += 2
        else: left = None; i += 1
        out.append((c, left))
    assert i == len(a); return out
def ground(g):
    """square metres on WGS 84: sum of thin strips in latitude (edges straight in degrees)."""
    e2 = 0.00669437999014; a = 6378137.0; tot = 0; x0, y0, x1, y1 = g.bounds; n = max(1, int((y1-y0)/0.0005) + 1)
    n = min(n, 1000)
    for k in range(n):
        s = y0 + (y1-y0)*k/n; e = y0 + (y1-y0)*(k+1)/n; m = math.radians((s+e)/2); q = 1 - e2*math.sin(m)**2
        f = a*a*(1-e2)*math.cos(m)/q**2 * math.radians(1)**2; tot += f*g.intersection(box(x0-1, s, x1+1, e)).area
    return tot
o = unary_union(v); assert o.geom_type == 'Polygon'; x0, y0, x1, y1 = o.bounds
(a, t, mem) = run(line([o], 0, 0)); (cells, left), = read(a)
cell = lambda i, j: box(x0+i*.004, y0+j*.004, x0+(i+1)*.004, y0+(j+1)*.004)
want = {}
for i in range(int((x1-x0)/.004)+1):
    for j in range(int((y1-y0)/.004)+1):
        s = o.intersection(cell(i, j)).area/1.6e-5
        want[i, j] = s
got = {(i, j): s for i, j, s in cells}; exp = {k for k, s in want.items() if s >= .3}
print(f'tehsil: {len(o.exterior.coords)-1} corners, {len(want)} cells of the grid, kept {len(got)}, shapely keeps {len(exp)}, differ {len(set(got)^exp)}, largest difference of a share {max(abs(got[k]/1e6-want[k]) for k in got):.2e}, left {left} millionths, {t:.1f} s, {mem:.2f} GB')
true = ground(o)/1e4; k_ = len(got); one = ground(cell(20, 50))/1e4
print(f'true area {true:.0f} ha; kept cells {k_}: times 16 ha = {k_*16} ({k_*16/true-1:+.1%}); times {one:.2f} ha = {k_*one:.0f} ({k_*one/true-1:+.1%}); weighed by share {sum(got.values())/1e6*one:.0f} ha ({sum(got.values())/1e6*one/true-1:+.1%})')
edge = [s for s in got.values() if s < 10**6]; print(f'cells at the border {len(edge)} of {k_} ({len(edge)/k_:.1%}); land outside the tehsil in kept cells {sum(1-s/1e6 for s in edge)*one:.0f} ha; tehsil land in no kept cell {left/1e6*true:.0f} ha')
# cells only by the villages as 443 parts, whole: overlaps and slivers do not count twice
(a, t, mem) = run(line([p for g in v for p in polys(g)], 0, 0)); (c2, l2), = read(a); d = {(i, j): s for i, j, s in c2}
print(f'443 villages as parts, whole: {sum(len(r.coords)-1 for g in v for p in polys(g) for r in [p.exterior, *p.interiors])} corners, kept {len(c2)}, differ {len(set(d)^set(got))}, {t:.1f} s, {mem:.2f} GB')
(a, t, mem) = run(line([p for g in v for p in polys(g)], 1, 1)); r = read(a); n = sum(len(c) for c, _ in r); none = sum(1 for c, _ in r if not c)
va = sum(g.area for g in v); print(f'each village its own grid (parts, fill): {n} cells = {n*1.6e-5/o.area:.3f} times the tehsil; shapes without a cell {none}; land in no kept cell {sum((l or 0)/1e6*p.area for (c, l), p in zip(r, [p for g in v for p in polys(g)]))/va:.1%}; {t:.1f} s')
src = open(os.environ['REPO']+'/.tools/core-stack-backend/computing/crop_grid/crop_grid.py').read()
f = [n for n in ast.parse(src).body if isinstance(n, ast.FunctionDef) and n.name == 'gen_grids']; from shapely import geometry
ns = {'geometry': geometry, 'json': json}; exec(compile(ast.Module(f, []), 'crop_grid.py', 'exec'), ns); ns['gen_grids'](str(T/'code'), [[list(c) for c in o.exterior.coords]])
k = json.load(open(str(T/'code')+'_grids_without_LULC_1.geojson'))['features']; code = {(round((min(p[0] for p in f['geometry']['coordinates'][0])-x0)/.004), round((min(p[1] for p in f['geometry']['coordinates'][0])-y0)/.004)) for f in k}
print(f'CoRE Stack gen_grids on the same border: {len(k)} cells, differ from the program {len(code ^ set(got))}')
