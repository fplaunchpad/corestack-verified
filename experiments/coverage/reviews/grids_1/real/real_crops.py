"""Sections 2 and 3 together on a real place. REAL: border from the 443 villages of Chintamani, GLC-FCS30D of 2020 (30 m). ASSUMED: their union is the tehsil; crops are the GLC classes 10, 11, 12 and 20, given to the program as class 8, all others as 7.
What a planner reads as the cropped area: kept cells x 16 ha, and the crops that are really there."""
import os
import json, pathlib, subprocess, math, numpy as np, rasterio
from shapely.geometry import shape
from shapely.ops import unary_union
from rasterio.features import geometry_mask
exec(open(pathlib.Path(__file__).with_name('figures.py')).read().split('for l in')[0])  # ha()
H = pathlib.Path(os.environ['OUT']); RUN = str(H/'work/prog/grids'); T = H/'real'; P = os.environ['REPO']+'/native/build/pipelines/'
o = unary_union([shape(f['geometry']).buffer(0) for f in json.load(open(P+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']]); I = lambda v: round(v*10**15)
def ask(text): (T/'cin').write_text(text+'\n'); subprocess.run([RUN, str(T/'cin'), str(T/'cout')], check=True, capture_output=True); return list(map(int, (T/'cout').read_text().split()))
c = o.exterior.coords[:-1]; a = ask(f'2 0 0 {4*10**12} 300 1 1 {len(c)} ' + ' '.join(f'{I(x)} {I(y)}' for x, y in c)); cells = [tuple(a[3+3*k:6+3*k]) for k in range(a[2])]
d = rasterio.open(P+'D/glc_2020.tif'); g = d.read(1); print('grid', d.crs, d.transform[0], g.shape); assert d.crs.to_epsg() == 4326
crop = np.isin(g, (10, 11, 12, 20)); x0, y0 = o.bounds[:2]; px, py = d.transform[0], -d.transform[4]; X, Y = d.transform[2], d.transform[5]
def pix(i, j):
    w, s = x0+i*.004, y0+j*.004; c0 = math.ceil((w-X)/px-.5); c1 = math.ceil((w+.004-X)/px-.5); r0 = math.floor((Y-s-.004)/py-.5)+1; r1 = math.floor((Y-s)/py-.5)+1; return slice(r0, r1), slice(c0, c1)
L = [crop[pix(i, j)].ravel() for i, j, _ in cells]; q = '3 400 4 8 9 10 11 ' + str(len(L)) + ''.join(f' {len(l)}' + ''.join(' 1 8' if v else ' 1 7' for v in l) for l in L); a = ask(q); k = []; i = 1
for l in L: assert a[i] == a[i+1] == len(l) and a[i+2] == 1; k.append((a[i+3], a[i+4])); i += 5
assert i == len(a) and all(v[1] == (1000*l.sum() > 400*len(l)) for v, l in zip(k, L))
a = 6378137.0; one = ha(13.48); inside = ~geometry_mask([o], g.shape, d.transform); true = (crop & inside).sum()/inside.sum()*87968; kept = [n for n, v in enumerate(k) if v[1]]; n = len(kept)
print(f'cells {len(cells)}, with more than 40% crops {n}; crops inside the tehsil {true:.0f} ha; read as cells x 16 ha {16*n} ha ({16*n/true-1:+.0%}); cells x {one:.1f} ha {n*one:.0f} ha ({n*one/true-1:+.0%})')
print(f'sum of share x {one:.1f} ha over all cells {sum(v[0] for v in k)/1e6*one:.0f} ha ({sum(v[0] for v in k)/1e6*one/true-1:+.0%}); crops in cells that are dropped {sum(v[0] for v in k if not v[1])/1e6*one:.0f} ha in {len(cells)-n} cells')
