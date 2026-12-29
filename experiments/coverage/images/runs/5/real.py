"""Single pixels of public collections: what the choice of the cloud bits, the scale, the direction of a line and the near infrared band changes. Counts images and places. All arithmetic but the medians of `direction` is that of rule.py."""
from made import *
from facts_6_places import PLACES
import random, statistics as st
import rule as r
from rule import RED, NIR, F, M
begin(); med = lambda v: st.median(v) if v else None; show = lambda v, n=3: '   none' if v is None else f'{float(v):7.{n}f}'
six = lambda v: None if v is None else v / 1e6
A, B = '2022-07-01', '2023-07-01'
def region_of(name, c, bands, scale, p, a=A, b=B): return ask(name, lambda: ee.ImageCollection(c).filterDate(a, b).filterBounds(ee.Geometry.Point(p)).select(bands).getRegion(ee.Geometry.Point(p), scale).slice(1).map(lambda x: ee.List(x).slice(3)))
line = [('forth', *r.SR)]; oli = lambda j, way='forth': line + [(way, r.SLOPE['OLI'][j], r.OFFSET['OLI'][j], 10**5)]

print('Landsat 8 images from July 2022 to June 2023 at one pixel of each place: kept by a test, and median NDVI from reflectance')
TESTS = {'none': (0, 0), 'bit 4': (16, 0), 'bits 3, 4': (24, 0), 'bits 0-4, no saturation': (31, 65535), 'bits 0-5, red and NIR': (63, 2072), 'bits 3, 4 and 9': (24 + 512, 0)}
rows = {k: region_of(f'landsat 8, {k}', 'LANDSAT/LC08/C02/T1_L2', ['SR_B4', 'SR_B5', 'QA_PIXEL', 'QA_RADSAT'], 30, p) for k, p in PLACES.items()}
print(' ' * 28 + '  '.join(f'{k:>13}' for k in PLACES))
for t, (q, s) in TESTS.items():
    cells = []
    for k in PLACES:
        v = [r.index('difference', [(int(x[3]), q, [0]), (int(x[4]), s, [0])], (int(x[2]), line), (int(x[1]), line))[0] for x in rows[k] if x[1] is not None]; cells.append(f'{sum(w is not M for w in v):4} {show(six(med([w for w in v if w is not M])))}')
    print(f'{t:28}' + '  '.join(f'{c:>13}' for c in cells))
clean = [(k, int(x[1]), int(x[2])) for k in PLACES for x in rows[k] if x[1] is not None and not r.clear([(int(x[3]), 63, [0]), (int(x[4]), 2072, [0])])[0]]
print(len(clean), 'clear images. Medians of the index from reflectance and from stored numbers')
for kind in ('difference', 'soil', 'modified', 'kernel'):
    a = [r.index(kind, [], (n, line), (d, line))[0] for _, d, n in clean]; b = [r.index(kind, [], (n,), (d,))[0] for _, d, n in clean]; pairs = [(x, y) for x, y in zip(a, b) if x is not M]
    turned = sum((x1 > x2) != (y1 > y2) for i, (x1, y1) in enumerate(pairs) for x2, y2 in pairs[:i]); print(f'  {kind:11} {show(six(med([x for x, _ in pairs])))} {show(six(med([y for _, y in pairs])))}  pairs of images in another order {turned} of {len(pairs) * (len(pairs) - 1) // 2}')
wet = [(k, r.index('difference', [], (n, line), (d, line), below='use')[0]) for k, d, n in clean]; print('  images with an NDVI below 0:', sum(v < 0 for _, v in wet))

print('HLS from Sentinel-2: NDVI from B8, as the code does, and from B8A. Clear by Fmask (bits 1 to 3 are 0)')
allp = []; alln = []
for k, p in PLACES.items():
    x = region_of(f'hls s30, {k}', 'NASA/HLS/HLSS30/v002', ['B4', 'B8', 'B8A', 'Fmask'], 30, p); l = region_of(f'hls l30, {k}', 'NASA/HLS/HLSL30/v002', ['B4', 'B5', 'Fmask'], 30, p)
    ten = lambda v: (round(v * 10**4),); nd = lambda n, d: r.index('difference', [], ten(n), ten(d))[0]
    s = [(int(t), nd(b8, b4), nd(b8a, b4)) for t, b4, b8, b8a, f in x if None not in (b4, b8, b8a, f) and not int(f) & 14]; s = [v for v in s if M not in v]
    o = [(int(t), nd(b5, b4)) for t, b4, b5, f in l if None not in (b4, b5, f) and not int(f) & 14]; o = [v for v in o if v[1] is not M]; allp += [(b - a) / 1e6 for _, a, b in s]
    near = [(a, b, w) for t, a, b in s for u, w in o if abs(t - u) < 86400000 * 1.5]; alln += near
    print(f'  {k:14} {len(s):3} images, median B8 {show(six(med([a for _, a, _ in s])))}, B8A {show(six(med([b for _, _, b in s])))}; Landsat within 1.5 days {len(near):2} pairs, median of S2 minus Landsat: B8 {show(six(med([a - w for a, _, w in near])))}, B8A {show(six(med([b - w for _, b, w in near])))}')
print(f'  all: {len(alln)} pairs, S2 minus Landsat: median B8 {st.median([a - w for a, _, w in alln]) / 1e6:.4f}, B8A {st.median([b - w for _, b, w in alln]) / 1e6:.4f}; mean of the distances {st.mean([abs(a - w) for a, _, w in alln]) / 1e6:.4f} and {st.mean([abs(b - w) for _, b, w in alln]) / 1e6:.4f}')
print(f'  all: {len(allp)} images, B8A minus B8: median {st.median(allp):.4f}, below 0 in {sum(v < 0 for v in allp)}')
print('requests', total())
