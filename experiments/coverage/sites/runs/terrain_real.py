"""Slope and aspect of the published SRTM maps of Chintamani against the rule, and what CLART's
limits mean there. Needs rasterio and native/build/pipelines/E, native/build/india."""
import sys, os, json
sys.path.insert(0, os.path.dirname(__file__))
import numpy as np, rasterio
from rasterio.features import geometry_mask
from load import ROOT
E = ROOT / "native/build/pipelines/E"
def rd(n):
    with rasterio.open(E / n) as f: return f.read(1).astype(float), f.transform
z, t = rd("elevation.tif"); s, _ = rd("slope.tif"); a, _ = rd("aspect.tif")
lat = np.radians(t.f + t.e * (np.arange(z.shape[0]) + .5))[1:-1, None]
aa, f = 6378137.0, 1 / 298.257223563; e2 = f * (2 - f); w = 1 - e2 * np.sin(lat) ** 2
c, i = slice(1, -1), None
de, dn = z[1:-1, 2:] - z[1:-1, :-2], z[:-2, 1:-1] - z[2:, 1:-1]          # east - west, north - south
for name, kx, ky in (("ellipsoid", np.radians(t.a) * aa * np.cos(lat) / np.sqrt(w), np.radians(-t.e) * aa * (1 - e2) / w ** 1.5),
                     ("sphere 6378137, square", np.radians(t.a) * aa * np.cos(lat), np.radians(-t.e) * aa)):
    gx, gy = de / (2 * kx), dn / (2 * ky)
    sl = np.degrees(np.arctan(np.hypot(gx, gy)))
    d = np.abs(sl - s[1:-1, 1:-1]); print(name, "slope: difference, largest and mean", d.max(), d.mean(), "median", np.median(d))
    down = np.degrees(np.arctan2(-gx, -gy)) % 360
    flat = (de == 0) & (dn == 0)
    b = np.abs((down - a[1:-1, 1:-1] + 180) % 360 - 180)[~flat]
    print("   aspect downhill: largest", b.max(), "mean", b.mean(), "median", np.median(b), " flat", flat.sum(), "of these published as 0", (a[1:-1, 1:-1][flat] == 0).sum())
kx = np.radians(t.a) * aa * np.cos(lat) / np.sqrt(w); ky = np.radians(-t.e) * aa * (1 - e2) / w ** 1.5
g2 = (de / (2 * kx)) ** 2 + (dn / (2 * ky)) ** 2
ws = json.load(open(ROOT / "native/build/india/watersheds.json"))["features"]
t2 = t * t.translation(1, 1)
roi = ~geometry_mask([q["geometry"] for q in ws], g2.shape, t2)
p = 100 * np.sqrt(g2[roi]); M = p.max()
print("pixels", p.size, "steepest %", M, " next", np.sort(p)[-6:], "99.9% below", np.percentile(p, 99.9))
ps = 100 * np.tan(np.radians(s[1:-1, 1:-1][roi])); print("with the published slope: steepest", ps.max(), "share up to 0.20 of it", (ps <= .2 * ps.max()).mean())
for name, m in (("max", M), ("99.9 percentile", np.percentile(p, 99.9))):
    print(name, "share <=.20 M", (p <= .2 * m).mean(), " .20-.25", ((p > .2 * m) & (p < .25 * m)).mean(), " .25-.30", ((p >= .25 * m) & (p <= .3 * m)).mean(), " >.30", (p > .3 * m).mean())
# aspect of made-up square sites of 5 by 5 pixels: plain mean against the most frequent sector
rng = np.random.default_rng(1); A = a[1:-1, 1:-1]; n = same = near = nov = 0
fl = (de == 0) & (dn == 0)
def sec(v): return int(((v + 22.5) % 360) // 45)
for _ in range(20000):
    r, q = rng.integers(0, A.shape[0] - 5), rng.integers(0, A.shape[1] - 5)
    v, fz = A[r:r + 5, q:q + 5].ravel(), fl[r:r + 5, q:q + 5].ravel()
    v2 = v[~fz]
    if not len(v2): nov += 1; continue
    k = np.bincount([sec(x) for x in v2], minlength=8); n += 1
    same += sec(v.mean()) == int(k.argmax()); near += k[sec(v.mean())] == 0
print("sites", n, "same sector as the most frequent", same / n, "sector that no pixel has", near / n, "all flat", nov)
