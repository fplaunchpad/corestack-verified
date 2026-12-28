"""Entries that a proved program gives with other arguments. Asks the built programs and CoRE Stack's functions the same.
usage: covered.py SCRATCH"""
import subprocess, sys, random, numpy as np, geopandas as gpd
from pathlib import Path
from shapely.geometry import Polygon
from pull import pull
ROOT = Path(__file__).resolve().parents[4]; B = ROOT / 'native/build'; tmp = Path(sys.argv[1])
def run(prog, *texts):
    fs = []
    for i, t in enumerate(texts): f = tmp / f'in{i}'; f.write_text(t); fs.append(str(f))
    return subprocess.run([str(B / prog), *fs], capture_output=True, text=True, check=True).stdout
h = pull('computing/local_compute_helper.py', {'compute_cropping_intensity', 'compute_pixel_area_grid'}, np=np)

# 238: area of a site. The line `area` of native/overlaps beside the area in EPSG:6933
rnd = random.Random(1); worst = 0; text = 'shares steps 1000000'; true = []
for _ in range(200):
    x, y, w = rnd.uniform(70, 95), rnd.uniform(8, 36), rnd.uniform(.0005, .02)
    p = [(x, y), (x + w, y + w * rnd.uniform(-.3, .3)), (x + w * rnd.uniform(.5, 1), y + w), (x, y + w * rnd.uniform(.6, 1))]
    q = [(round(a * 1e8), round(b * 1e8)) for a, b in p]
    text += ' shape part ring ' + ' '.join(f'{a} {b}' for a, b in q)
    true.append(Polygon([(a / 1e8, b / 1e8) for a, b in q]))
got = [int(l.split()[2]) for l in run('overlaps_proof/run', text).splitlines() if ' area ' in l]
code = gpd.GeoSeries(true, crs=4326).to_crs(6933).area / 1e4
print('238: sites', len(got), 'largest relative difference', max(abs(g / 1e8 - c) / c for g, c in zip(got, code)))

# 340: a watershed of four pixels with the areas single, double, triple and the rest that was cropped in another year
worst = 0; n = 0
for _ in range(300):
    s, d, t, r = (rnd.choice((0, rnd.randint(1, 10 ** 9))) for _ in range(4))
    ever = s + d + t + r
    # one figure with weights 1, 2, 3 on the codes 8, 9 / 10 / 11 of map 0, below: a crop in map 0 or map 1
    head = '0 2 -1000000 -1000000 1  3 1 1 1 0 1 8 9 2 1 1 0 1 10 10 3 1 1 0 1 11 11  1 2 2 0 1 8 11 1 1 8 11  1 4 1 2 ' + ' '.join(str(max(v, 1)) for v in (s, d, t, r))
    ids = ' '.join('1' if v else '0' for v in (s, d, t, r))
    if not ever: continue
    out = run('class_areas_proof/run', head, ids + ' 8 10 11 6  6 6 6 8').split()
    n += 1; worst = max(worst, abs(int(out[-1]) / 1e6 - float(h['compute_cropping_intensity']([s], [d], [t], [ever])[0])))
print('340: watersheds', n, 'largest difference', worst)

# 334: the largest number at pixels whose centre is in an outline, coarse in native/near
line = '3 100000000 1  7800000000 1350000000 10000 10000  1 2 7800000000 1350000000 30000 30000 0 1 5  1 2 7800000000 1350000000 30000 30000 0 9 100  1  1 1 1 4 7800040000 1349975000 7800050000 1349975000 7800050000 1349990000 7800040000 1349990000'
print('334: a body around the centre of the second pixel:', run('near/near', line, '') if 0 else subprocess.run([str(B / 'near/near'), str((tmp / 'q').write_text(line + '\n') and tmp / 'q'), str(tmp / 'a')], check=True) and (tmp / 'a').read_text().strip())
# 142: watersheds within D of a point, with bodies in their place and D = 90 m
line = '7 100000000 7800000000 1300000000 90  2  1 1 4 7800082900 1300000000 7800090000 1300000000 7800090000 1300010000 7800082900 1300010000  1 1 4 7800083000 1300000000 7800090000 1300000000 7800090000 1300010000 7800083000 1300010000'
(tmp / 'q').write_text(line + '\n'); subprocess.run([str(B / 'near/near'), str(tmp / 'q'), str(tmp / 'a')], check=True); print('142: bodies from 0.000829 and 0.000830 degree to the east, 90 m:', (tmp / 'a').read_text().strip())
