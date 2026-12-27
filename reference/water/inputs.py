"""Makes the real inputs of Chintamani for pipeline A, in the format of second.py.

usage: inputs.py RASTER_DIR LAYER.json OUT_DIR      needs rasterio and geopandas
RASTER_DIR has the land cover 2017.tif to 2025.tif and the watersheds, layer.zip. watersheds.json has
the same shapes rounded to eight decimals, which moves 71 pixels whose centre is on an edge.
LAYER.json is the published layer of water bodies.

OUT_DIR/pixels.txt     the pixels whose centre is in the shape of a body: ground area on the WGS 84
                       ellipsoid in whole cm2, body, watershed that holds the centre, nine classes
OUT_DIR/layer.txt      the same bodies from the properties of the layer
OUT_DIR/names.json     the names: `bodies` (UID) and `watersheds` (uid), in the order of their numbers,
                       `lists`, the list of each body as it is published, and `grid`, the west and north
                       edge of the maps and the size of a pixel in degrees

Both have the same cropped land: the ground area of classes 8, 9, 10 and 11 of the pixels whose
centre is in the watershed. All arguments are 0. Watersheds are numbered in the order of their names,
bodies in the order of the layer. A watershed in a list that is not one of the 114 is 0.
"""
import json, pathlib, sys
from decimal import Decimal, ROUND_HALF_UP
import numpy as np
import second

YEARS = range(2017, 2026)
CROPS = (8, 9, 10, 11)      # one crop in kharif, one crop outside it, two crops, three crops


def row_areas(top, step, width, rows):
    """Ground area of a pixel of each row on the WGS 84 ellipsoid, in whole cm2."""
    b, e = 6356752.314245179, 0.0818191908426215
    s = np.sin(np.radians(top - step * np.arange(rows + 1)))
    zone = b * b / 2 * (s / (1 - (e * s) ** 2) + np.arctanh(e * s) / e)
    return [int(v) for v in np.rint(np.radians(width) * (zone[:-1] - zone[1:]) * 1e4)]


def whole(value, unit):
    """A published number in whole units, a half up. A missing one is -1."""
    return -1 if value is None else int((Decimal(value) * unit).to_integral_value(ROUND_HALF_UP))


def floats(v):
    return [floats(x) for x in v] if isinstance(v, list) else float(v)


def layer_rows(p):
    years = [f'{y % 100}-{y % 100 + 1}' for y in YEARS]
    return (whole(p.get('area_ored'), 10 ** 8), whole(p.get('total_area'), 10 ** 8),
            [(whole(p.get(f'area_{y}'), 10 ** 8), *(whole(p.get(f'{k}_{y}'), 10 ** 4) for k in ('k', 'kr', 'krz'))) for y in years])


def main(tifs, published, out):
    import geopandas as gpd, rasterio
    from rasterio.features import rasterize
    tifs, out = pathlib.Path(tifs), pathlib.Path(out); out.mkdir(parents=True, exist_ok=True)
    maps = []
    for y in YEARS:
        with rasterio.open(tifs / f'{y}.tif') as r:
            maps.append(r.read(1)); at = r.transform
            if y == YEARS[0]: grid = r.transform, r.shape
            elif grid != (r.transform, r.shape): raise SystemExit(f'the map of {y} has another grid')
    ground = np.array(row_areas(at.f, -at.e, at.a, grid[1][0]))
    sheds = gpd.read_file(f'zip://{tifs / "layer.zip"}').sort_values('uid')
    bodies = json.loads(pathlib.Path(published).read_text(), parse_float=str)['features']
    names = sheds.uid.tolist(); number = {u: i for i, u in enumerate(names, 1)}

    def burn(geometries):
        shapes = [(g, i) for i, g in enumerate(geometries, 1)]
        first = rasterize(shapes, grid[1], transform=at, dtype='int32')
        last = rasterize(shapes[::-1], grid[1], transform=at, dtype='int32')
        return first, last
    body, body_too = burn([{'type': f['geometry']['type'], 'coordinates': floats(f['geometry']['coordinates'])} for f in bodies])
    shed, shed_too = burn(sheds.geometry)
    twice = shed != shed_too        # shapes that overlap
    if (body != body_too).any() or (twice & (body > 0)).any(): raise SystemExit('a pixel of a body is in two shapes')
    if twice.any(): print(f'{twice.sum()} pixels outside the bodies are in two watersheds, and count in the cropped land of both')

    crops = []
    for w in range(1, len(sheds) + 1):
        r, c = np.nonzero((shed == w) | (shed_too == w))
        crops.append([tuple(int(ground[r[m[r, c] == k]].sum()) for k in CROPS) for m in maps])
    lists = [f['properties']['mws_uid_list'].split('|') for f in bodies]
    numbers = [[number.get(u, 0) for u in l] for l in lists]
    r, c = np.nonzero(body)
    rows = [(int(ground[i]), int(body[i, j]), int(shed[i, j]), tuple(int(m[i, j]) for m in maps)) for i, j in zip(r, c)]
    stray = [p for p in rows if p[2] and p[2] not in numbers[p[1] - 1]]
    if stray: print(f'{len(stray)} pixels are held by a watershed that the list of their body does not have')
    n = len(YEARS)
    second.write(out / 'pixels.txt', 'pixels', n, len(sheds), numbers, None, rows, crops)
    second.write(out / 'layer.txt', 'layer', n, len(sheds), numbers, [layer_rows(f['properties']) for f in bodies], [], crops)
    (out / 'names.json').write_text(json.dumps({'bodies': [f['properties']['UID'] for f in bodies], 'watersheds': names, 'lists': lists,
                                                'grid': [at.c, at.f, at.a]}))
    print(f'{len(bodies)} bodies, {len(sheds)} watersheds, {len(rows)} pixels, {sum(p[2] == 0 for p in rows)} of them in no watershed')
    print(f'pixels without data in some year: {sum(not all(1 <= k <= 13 for k in p[3]) for p in rows)}')
    print(f'ground area of a pixel: {min(p[0] for p in rows)} to {max(p[0] for p in rows)} cm2')


if __name__ == '__main__': main(*sys.argv[1:])
