"""Writes the published water bodies of a tehsil as an input for the program, from the layer or
from the land cover inside their shapes. Then compares the figures of the bodies with the layer.

    prepare.py layer  LAYER.json WATERSHEDS.json OUT.txt [base bare]
    prepare.py pixels LAYER.json WATERSHEDS.json OUT.txt RASTERS [gaps split base bare]
    prepare.py compare LAYER.json ANSWER.txt

Not verified. `pixels` needs rasterio. Decimals are converted exactly, a half up."""
import json, math, pathlib, sys
from decimal import Decimal, ROUND_FLOOR
YEARS = range(2017, 2026)
def load(path): return json.loads(pathlib.Path(path).read_text(), parse_float=Decimal, parse_int=Decimal)
def whole(x, scale):
    """A missing property is -1."""
    if x is None or x == 'NA': return -1
    return int((Decimal(x) * scale + Decimal('0.5')).to_integral_value(ROUND_FLOOR))
def tag(y): return f'{y % 100}-{y % 100 + 1}'
def lines(rows): return [' '.join(map(str, r)) for r in rows]
HA, PERCENT = 10**8, 10**4

def common(bodies, sheds, gaps, split, base, bare):
    number = {f['properties']['uid']: j + 1 for j, f in enumerate(sheds)}
    lists = [[number.get(u.strip(), 0) for u in f['properties']['mws_uid_list'].split('|')] for f in bodies]
    out = [f'years {len(YEARS)}', f'watersheds {len(sheds)}', f'gaps {gaps}', f'split {split}', f'base {base}',
           f'bare {bare}', f'bodies {len(bodies)}'] + lines([len(l), *l] for l in lists)
    for name, column in (('only_kharif', 'single_kharif'), ('only_other', 'single_non_kharif'), ('double', 'doubly'), ('triple', 'triply')):
        out += [name] + lines([whole(f['properties'].get(f'{column}_cropped_area_{y}'), HA) for f in sheds] for y in YEARS)
    return out, lists

def from_layer(bodies):
    get = lambda name, scale: [whole(f['properties'].get(name), scale) for f in bodies]
    out = ['layer', 'extent', *lines([get('area_ored', HA)]), 'total', *lines([get('total_area', HA)])]
    for name, column, scale in (('area', 'area_', HA), ('k', 'k_', PERCENT), ('kr', 'kr_', PERCENT), ('krz', 'krz_', PERCENT)):
        out += [name] + lines(get(column + tag(y), scale) for y in YEARS)
    return out

def ground(top, dx, dy, row):
    """Area in cm2 of a pixel of a row on the WGS 84 ellipsoid, as in native/areas/run.ml."""
    b, e = 6356752.314245179, 0.0818191908426215
    def q(lat):
        s = math.sin(math.radians(lat)); return b*b/2*(s/(1 - e*e*s*s) + math.atanh(e*s)/e)
    lat = top - row*dy
    return round(math.radians(dx)*abs(q(lat) - q(lat - dy))*1e4)

def from_pixels(bodies, sheds, lists, rasters):
    import numpy, rasterio, rasterio.features
    maps = []
    for y in YEARS:
        with rasterio.open(pathlib.Path(rasters)/f'{y}.tif') as r:
            maps.append(r.read(1)); shape, t = r.shape, r.transform
    # The centre of a pixel decides, for bodies and for watersheds.
    burn = lambda fs: rasterio.features.rasterize([(json.loads(json.dumps(f['geometry'], default=float)), j + 1)
        for j, f in enumerate(fs)], out_shape=shape, transform=t, fill=0, dtype='int32')
    body, shed = burn(bodies), burn(sheds)
    rows, cols = numpy.nonzero(body)
    area = [ground(t.f, t.a, -t.e, r) for r in range(shape[0])]
    b, w = body[rows, cols].tolist(), shed[rows, cols].tolist()
    print('pixels', len(b), 'outside the list of their body', sum(w and w not in lists[b - 1] for b, w in zip(b, w)),
          'bodies without a pixel', len(bodies) - len(set(b)), file=sys.stderr)
    classes = zip(*(m[rows, cols].tolist() for m in maps))
    return [f'pixels {len(b)}'] + lines((area[r], b, w, *c) for r, b, w, c in zip(rows.tolist(), b, w, classes))

def compare(bodies, answer):
    """Largest differences of the program from the published figures."""
    names = 'extent area_kharif share_kharif share_rabi share_zaid'.split()
    worst, over, labels, classes = dict.fromkeys(names, 0), dict.fromkeys(names, 0), ['0-500', '500-1000', '1000-5000', '5000 and above'], 0
    rows = [l.split() for l in answer.splitlines() if l.startswith('body')]
    assert len(rows) == len(bodies)
    for f, r in zip(bodies, rows):
        p = f['properties']; v = list(map(int, r[2:])); n = len(YEARS); years, shares = v[2:2 + 3*n], v[2 + 3*n:]
        classes += labels[v[0]].replace(' ', '') != str(p['category_sq_m']).replace(' ', '')
        def put(name, got, want, limit):
            d = abs(got - want); worst[name] = max(worst[name], d); over[name] += d > limit
        put('extent', v[1], whole(p['area_ored'], HA), 10_000)
        for j, y in enumerate(YEARS):
            put('area_kharif', years[3*j], whole(p['area_' + tag(y)], HA), 10_000)
            for s, (name, k) in enumerate((('share_kharif', 'k_'), ('share_rabi', 'kr_'), ('share_zaid', 'krz_'))):
                put(name, shares[3*j + s], whole(p[k + tag(y)], PERCENT), 100)
    for n in names: print(n, 'largest difference', worst[n], 'above 1 m2 or 0.01%', over[n])
    print('size classes that differ', classes, 'of', len(bodies))

if __name__ == '__main__':
    kind, *a = sys.argv[1:]
    bodies = load(a[0])['features']
    if kind == 'compare': compare(bodies, pathlib.Path(a[1]).read_text())
    else:
        sheds = load(a[1])['features']; more = a[3:]
        if kind == 'layer':
            out, _ = common(bodies, sheds, 0, 0, *(more or [0, 0])); out += from_layer(bodies)
        else:
            out, lists = common(bodies, sheds, *(more[1:] or [0, 0, 0, 0])); out += from_pixels(bodies, sheds, lists, more[0])
        pathlib.Path(a[2]).write_text('\n'.join(out) + '\n')
