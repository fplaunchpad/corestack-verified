"""Shared by the scripts of section 13: the real layers, the program, areas on the ellipsoid."""
import os
import json, sys, subprocess, pathlib, math, tempfile
sys.dont_write_bytecode = True
ROOT = pathlib.Path(os.environ['REPO']+''); PIPE = ROOT / 'native/build/pipelines'; INDIA = ROOT / 'native/build/india'
R2 = pathlib.Path(__file__).resolve().parent.parent; sys.path.insert(0, str(R2 / 'base/native/grids'))
import model as M
GRIDS = R2 / 'base/native/build/grids/grids'
def layer(p): return json.load(open(PIPE / p))['features']
def ask(*lines):
    with tempfile.TemporaryDirectory(dir=R2 / 'tmp') as t:
        a, b = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; a.write_text(''.join(M.say(l) + '\n' for l in lines)); subprocess.run([GRIDS, a, b], check=True, capture_output=True); return [list(map(int, l.split())) for l in b.read_text().split('\n')[:-1]]
b_, e_ = 6356752.314245179, 0.0818191908426215
def q(d): s = math.sin(math.radians(d)); return b_ * b_ / 2 * (s / (1 - (e_ * s) ** 2) + math.atanh(e_ * s) / e_)
def strip(s, n): return (q(n) - q(s)) * math.pi / 180   # m2 of one degree of longitude
def ring_ha(r):
    """Area in ha of a ring with edges straight in degrees; each edge short enough for the middle rule in cells of 0.5 km."""
    t = 0.0
    for (x, y), (u, v) in zip(r, r[1:]):
        n = max(1, int(abs(v - y) / .002)); 
        for k in range(n): y0, y1 = y + (v - y) * k / n, y + (v - y) * (k + 1) / n; xm = x + (u - x) * (k + .5) / n; t += xm * (q(y1) - q(y0)) * math.pi / 180
    return abs(t) / 1e4
def ha(g):
    ps = g.geoms if hasattr(g, 'geoms') else [g]
    return sum(ring_ha(list(p.exterior.coords)) - sum(ring_ha(list(h.coords)) for h in p.interiors) for p in ps)
def units(c): return tuple(int(round(v * 10 ** 15)) for v in c[:2])
def outline(g):
    ps = g.geoms if hasattr(g, 'geoms') else [g]
    return [[[units(c) for c in r.coords[:-1]] for r in [p.exterior, *p.interiors]] for p in ps]
def read_cells(a):
    assert a[0] == 0, a[:3]; i = 2; out = []
    for _ in range(a[1]):
        n = a[i]; i += 1; cells = [tuple(a[i + 3 * k:i + 3 * k + 3]) for k in range(n)]; i += 3 * n
        left = a[i + 1] if a[i] else None; i += 2 if a[i] else 1; out.append((cells, left))
    return out
