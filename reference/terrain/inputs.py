"""Makes the pixels of Chintamani for the terrain pipeline, and the table of centres.

usage: inputs.py CHECKOUT PIXELS.json PUBLISHED LAYER_ZIP OUT_DIR
PIXELS.json and PIXELS.bin come from `class-areas clip` (native/whole/README.md). PUBLISHED has
landforms.tif, the published raster of 30 m, and the published layers. Needs rasterio and geopandas.

OUT_DIR/landform.bin   one byte for each 10 m pixel: the landform, 1 to 11, of the 30 m pixel under
                       its centre; 254 outside the watershed; 255 inside, without a landform. The
                       order is that of one year in PIXELS.bin: window after window as in
                       PIXELS.json, row by row. A window starts at its `at` divided by the number of years.
OUT_DIR/coarse.bin     the same for the 30 m pixels themselves, those whose own centre is inside.
OUT_DIR/coarse.json    where its windows are, in the format of PIXELS.json; `ground` is the area of a
                       pixel of each row in square centimetres on the WGS 84 ellipsoid.
OUT_DIR/centres.json   centres of the terrain and of every zone, from the checkout: `whole` in
                       hundredths of a percent, `exact` as in the project. Not for the repository.
"""
import ast, json, pathlib, sys
from decimal import Decimal
from fractions import Fraction
import numpy as np

OUTSIDE, MISSING = 254, 255
NAMES = {'plains': ('lulc_plain', 'LxP_cluster'), 'slopes': ('lulc_slope', 'LxS_cluster')}


def assigned(path, name):
    for n in ast.parse(path.read_text()).body:
        if isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') == name:
            v = n.value
            return ast.literal_eval(v.args[0] if isinstance(v, ast.Call) else v)
    raise SystemExit(f'{name} is not in {path}')


def centres(checkout):
    """Centres of the terrain and of the zones, by zone and side, with the names of the labels."""
    c = pathlib.Path(checkout) / 'computing'
    def pack(vectors):
        exact = [[repr(float(x)) for x in v] for v in vectors]
        return {'whole': [[round(Fraction(Decimal(x)) * 10_000) for x in v] for v in exact], 'exact': exact}
    zones = {}
    for zone, sides in assigned(c / 'lulc_X_terrain/utils.py', 'aez_lulcXterrain_cluster_centroids').items():
        zones[zone.removeprefix('aez')] = {}
        for side, t in sides.items():
            if list(t) != [str(k) for k in range(len(t))]: raise SystemExit(f'{zone} {side}: labels are not 0, 1, 2')
            zones[zone.removeprefix('aez')][side] = {**pack([v['cluster_vector'] for v in t.values()]),
                                                     'names': [v['cluster_name'] for v in t.values()]}
    return {'terrain': pack(assigned(c / 'local_compute_helper.py', 'TERRAIN_CLUSTER_CENTROIDS')), 'zones': zones}


def fits(table, published):
    """The zones that have every label of the published layers with its name."""
    pairs = {side: {(f['properties'][key], f['properties']['clust_name'])
                    for f in json.loads((published / f'{layer}.json').read_text())['features']}
             for side, (layer, key) in NAMES.items()}
    return [z for z, sides in table['zones'].items()
            if all(k < len(sides[s]['names']) and sides[s]['names'][k] == n for s in pairs for k, n in pairs[s])]


def ellipsoid(top, step, width, rows):
    """Area of a pixel of each row, in whole square centimetres."""
    a, b, e = 6378137.0, 6356752.314245179, 0.0818191908426215
    lat = np.radians(top - step * np.asarray(rows, float)); low = np.radians(top - step * (np.asarray(rows, float) + 1))
    q = lambda x: b * b / 2 * (np.sin(x) / (1 - (e * np.sin(x)) ** 2) + np.arctanh(e * np.sin(x)) / e)
    return [int(v) for v in np.rint(np.radians(width) * (q(lat) - q(low)) * 1e4)]


def windows(index, landform, years):
    """For each watershed: name, landform, the years of land cover, area of each row's pixel, which pixels are inside."""
    index = pathlib.Path(index); px = json.loads(index.read_text())
    cover = np.memmap(index.with_suffix('.bin'), 'u1', 'r'); form = np.memmap(landform, 'u1', 'r')
    for v in px['windows']:
        shape = len(v['ground']), v['width']; size = shape[0] * shape[1]; start = v['at']
        l = form[start // len(px['years']):][:size].reshape(shape)
        maps = [cover[start + px['years'].index(y) * size:][:size].reshape(shape) for y in years]
        yield v['uid'], l, maps, v['ground'], l != OUTSIDE


def coarse(folder):
    """For each watershed: name, landform of the 30 m pixels, area of each row's pixel, which pixels are inside."""
    folder = pathlib.Path(folder); form = np.memmap(folder / 'coarse.bin', 'u1', 'r')
    for v in json.loads((folder / 'coarse.json').read_text())['windows']:
        shape = len(v['ground']), v['width']
        l = form[v['at']:][:shape[0] * shape[1]].reshape(shape)
        yield v['uid'], l, v['ground'], l != OUTSIDE


def main(checkout, index, published, layer, out):
    import geopandas as gpd, rasterio
    from rasterio.features import rasterize
    from rasterio.transform import Affine
    index, published, out = pathlib.Path(index), pathlib.Path(published), pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    px = json.loads(index.read_text()); cover = np.memmap(index.with_suffix('.bin'), 'u1', 'r')
    with rasterio.open(published / 'landforms.tif') as r: form, at = r.read(1), r.transform
    values, counts = np.unique(form, return_counts=True)
    print('30 m raster', form.shape, 'values', dict(zip(values.tolist(), counts.tolist())))
    form = np.where((form >= 1) & (form <= 11), form, MISSING).astype('u1')

    # How the two grids lie: the place of the corner of the fine grid, in pixels of the coarse one.
    fine = Affine(px['dx'], 0, px['x'], 0, -px['dy'], px['y'])
    corner, far = ~at * (px['x'], px['y']), ~at * (fine * (px['w'], px['h']))
    print(f'size of a 30 m pixel in 10 m pixels: {at.a / px["dx"]:.9f} by {-at.e / px["dy"]:.9f}')
    print(f'corner of the 10 m map, in 30 m pixels: {corner[0]:.6f}, {corner[1]:.6f}; opposite corner {far[0]:.6f}, {far[1]:.6f}')

    inside = missing = 0; least = 1.0
    with open(out / 'landform.bin', 'wb') as f:
        for v in px['windows']:
            h, w = len(v['ground']), v['width']; start = v['at']
            own = cover[start:start + h * w].reshape(h, w) != OUTSIDE
            x = (px['x'] + (v['col'] + np.arange(w) + .5) * px['dx'] - at.c) / at.a
            y = (px['y'] - (v['row'] + np.arange(h) + .5) * px['dy'] - at.f) / at.e
            for t in (x, y): least = min(least, float(np.abs(t - np.rint(t)).min()))
            c, r = np.floor(x).astype(int), np.floor(y).astype(int)
            good = ((r >= 0) & (r < form.shape[0]))[:, None] & ((c >= 0) & (c < form.shape[1]))[None, :]
            here = np.where(good, form[r.clip(0, form.shape[0] - 1)[:, None], c.clip(0, form.shape[1] - 1)[None, :]], MISSING)
            inside += int(own.sum()); missing += int((own & (here == MISSING)).sum())
            if f.tell() * len(px['years']) != start: raise SystemExit(f'{v["uid"]}: the windows are not in one line')
            f.write(np.where(own, here, OUTSIDE).astype('u1').tobytes())
    print(f'10 m pixels inside: {inside}; without a landform: {missing}')
    print(f'no centre is nearer to an edge of a 30 m pixel than {least:.6f} of its size')

    shapes = gpd.read_file(f'zip://{layer}')[['uid', 'geometry']].to_crs(4326).set_index('uid').geometry
    windows, start, inside, missing = [], 0, 0, 0
    with open(out / 'coarse.bin', 'wb') as f:
        for v in px['windows']:
            g = shapes[v['uid']]; west, south, east, north = g.bounds
            c0, r0 = (int(np.floor(t)) for t in ~at * (west, north)); c1, r1 = (int(np.ceil(t)) for t in ~at * (east, south))
            if min(c0, r0) < 0 or r1 > form.shape[0] or c1 > form.shape[1]: raise SystemExit(f'{v["uid"]} is beyond the 30 m raster')
            own = rasterize([g], (r1 - r0, c1 - c0), transform=at * Affine.translation(c0, r0)).astype(bool)
            here = form[r0:r1, c0:c1]
            inside += int(own.sum()); missing += int((own & (here == MISSING)).sum())
            f.write(np.where(own, here, OUTSIDE).astype('u1').tobytes())
            windows.append({'uid': v['uid'], 'row': r0, 'col': c0, 'width': c1 - c0, 'at': start,
                            'ground': ellipsoid(at.f, -at.e, at.a, range(r0, r1))})
            start += own.size
    print(f'30 m pixels inside: {inside}; without a landform: {missing}')
    (out / 'coarse.json').write_text(json.dumps({'x': at.c, 'y': at.f, 'dx': at.a, 'dy': -at.e, 'w': form.shape[1],
                                                 'h': form.shape[0], 'years': [0], 'windows': windows}))

    table = centres(checkout); table['chintamani'] = fits(table, published)
    (out / 'centres.json').write_text(json.dumps(table, indent=1))
    print(f'{len(table["zones"])} zones; zones with the names and numbers of the published labels: {table["chintamani"]}')
    import second
    zone = {s: tuple(map(tuple, t['whole'])) for s, t in table['zones']['8'].items()}
    if tuple(map(tuple, table['terrain']['whole'])) != second.TERRAIN or zone != second.ZONE_8:
        raise SystemExit('the numbers of the draft are not those of the checkout, rounded')
    print('the numbers of the draft are those of the checkout, rounded')


if __name__ == '__main__':
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); main(*sys.argv[1:])
