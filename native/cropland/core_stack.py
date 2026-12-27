"""Runs the cropland stage of CoRE Stack from its checkout on made-up maps, for the findings in rule.md. Needs a Python with
rasterio. It writes only to a temporary folder and copies nothing of the project. The module that reads the addresses of the
server's folders from config.yaml is stood in for, as every path is given here."""
import sys, tempfile, types; from collections import Counter; from fractions import Fraction as F; from pathlib import Path
sys.dont_write_bytecode = True; here = Path(__file__).resolve().parent
where = types.ModuleType("computing.config_loader")
where.DATA_DIR = where.LULC_BASE_DIR = Path(tempfile.gettempdir()); where.LULC_VERSION = 'v4'
sys.modules['computing.config_loader'] = where; sys.path[:0] = [str(here), str(here.parents[1] / '.tools/core-stack-backend')]
import numpy as np, rasterio
from rasterio.transform import Affine, from_origin
from rasterio.windows import Window
from computing.drought.local import cropland as C, rules
from computing.drought.local.config import Paths
import second as S
PX = 463.3127165279165; X, Y = -20015109.354, 10007554.677; ROW, COL = 18310, 61380    # the grid of the images, near Chintamani
GRID = tuple(int(F(repr(v)) * 10**15) for v in (X, Y)) + (int(F(repr(PX)) * 10**15 / 2),) * 2
def tif(path, a, transform, crs):
    path.parent.mkdir(parents=True, exist_ok=True)
    with rasterio.open(path, 'w', driver='GTiff', width=a.shape[1], height=a.shape[0], count=1, dtype='uint8', crs=crs,
        transform=transform) as d: d.write(a, 1)
def stage(folder, years, n, step=.0002):
    """`years[y][k]`: how many map pixels of each class pixel k of an n by n image has in year y. Gives the paths, and a
    function that runs the stage and reads a band. Of the map pixels in an image pixel the first ones get a class and the others
    no data."""
    top = float(Y - ROW * PX) / 6371007.181 * 180 / np.pi + step
    left = float(X + COL * PX) / 6371007.181 / np.cos(np.radians(top)) * 180 / np.pi - 100 * step
    size = int(n * PX / 111195 / step) + 130; frame = (left, top, step, step); held = {}
    for p, k in S.places(frame, (size, size), GRID, (ROW, COL, n, n)).items():
        if k: held.setdefault(k[0] * n + k[1], []).append(p)
    paths = Paths(Path(folder), Path(folder) / 'lulc'); modis = Affine(PX, 0, X + COL * PX, 0, -PX, Y - ROW * PX)
    tif(paths.modis_mask, np.ones((n, n), 'u1'), modis, '+proj=sinu +R=6371007.181 +units=m')
    for y, pixels in years.items():
        m = np.zeros((size, size), 'u1')
        for k, counts in enumerate(pixels):
            values = [c for c, q in counts.items() for _ in range(q)]; assert len(values) <= len(held[k]), (len(values),
                len(held[k]))
            for v, p in zip(values, held[k]): m[p] = v
        tif(paths.lulc_file(y), m, from_origin(left, top, step, step), 'EPSG:4326')
    def run(season, band):
        C.run(paths, [season], Window(0, 0, n, n), workers=1)
        with rasterio.open(C.share_file(paths, season) if band ==
            'sown' else C.normal_file(paths)) as d: return d.read(3 if band == 'sown' else 2 if band == 'cropland' else 1).ravel()
    return paths, run
def ties(folder):
    """Kharif level with trees in every year. Only how it is split over the classes 8, 10 and 11 differs."""
    rng = np.random.default_rng(1); n = 10; years = {y: [] for y in range(2017, 2025)}
    for k in range(n * n):
        for y in years:
            a = int(rng.integers(3, 40)); c = sorted(rng.integers(0, a + 1, 2)); rest = int(rng.integers(0, a))
            years[y].append({8: a, 6: a, 7: rest} if k < n * n // 2 else {8: int(c[0]), 10: int(c[1] - c[0]), 11: int(a - c[1]),
                6: a, 7: rest})
    _, run = stage(folder, years, n); got = run(2017, 'cropland')
    print('kharif exactly level with trees. All in class 8:', dict(Counter(got[:n * n // 2].tolist())),
        ' split over 8, 10 and 11:', dict(Counter(got[n * n // 2:].tolist())))
def sown(folder):
    """The usual share is 200 of 400 pixels in seven years. In 2024 it is less, and so is the mean."""
    now = [144, 145, 146, 147, 165, 166, 167, 168]; years = {y: [{8: 200, 7: 200} for _ in range(9)] for y in range(2017, 2024)}
    years[2024] = [{8: q, 7: 400 - q} for q in now] + [{8: 200, 7: 200}]
    _, run = stage(folder, years, 3); got = run(2024, 'sown'); names = {0: 'normal', 1: 'mild', 2: 'moderate', 3: 'severe'}
    for q, g in zip(now, got):
        e = F(q, 400) / ((F(7, 2) + F(q, 400)) / 8) * 100; a, b = (int(np.asarray(rules.sown_class(v))) for v in
            (float(e), float(g)))
        print(f'area sown {float(e):.3f}% of the usual, class {a}; stored as {g}, class {b}', '  <- another class' if a !=
            b else '')
def twice(folder):
    """The same season, made with the usual share in memory and made again with the one in the file, which has four places."""
    years = {y: [{8: 1 if y == 2017 else 0, 7: q} for q in (200, 300, 400, 150, 350, 390, 410, 120, 420)] for y in
        range(2017, 2025)}
    paths, run = stage(folder, years, 3); a = run(2017, 'sown'); C.share_file(paths, 2017).unlink(); b = run(2017, 'sown')
    print('usual share in the file, in 1/10,000:', run(2017, 'normal').tolist())
    print('area sown, made with it for the first time:', a.tolist()); print('the same season made again:            ', b.tolist())
def chintamani(folder):
    """The published maps through the stage, against the proved program. Needs compare.py first."""
    build = here.parent / 'build'; p = np.load(build / 'cropland/answer.npz'); row, col, down, across = (int(v) for v in
        p['images'])
    paths = Paths(Path(folder), Path(folder) / 'lulc'); (Path(folder) / 'lulc').mkdir()
    for y in range(2017, 2025): paths.lulc_file(y).symlink_to(build / f'india/{y}.tif')
    tif(paths.modis_mask, np.ones((down, across), 'u1'), Affine(PX, 0, X + col * PX, 0, -PX, Y - row * PX),
        '+proj=sinu +R=6371007.181 +units=m')
    C.run(paths, [2017], Window(0, 0, across, down), workers=1)
    with rasterio.open(C.normal_file(paths)) as d: a = d.read(2).ravel()
    none = p['seen'] == 0; other = np.flatnonzero(~none & (a != p['cropland']))
    print(f'Chintamani: {(~none).sum()} pixels with data, of which {len(other)} differ', other.tolist(), '; no data in both:',
        bool((a[none] == 65535).all()), '; level with another class:', p['level'].tolist())
if __name__ == '__main__':
    for f in (ties, sown, twice, chintamani):
        with tempfile.TemporaryDirectory() as t: f(t)
