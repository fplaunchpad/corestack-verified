"""Shared by the scripts here: the watersheds, Earth Engine with a cost record, and the output folder.

CORESTACK_KEY is the path of the service account's key. Nothing is written to Earth Engine."""
import contextlib, io, json, os, pathlib, re
HERE = pathlib.Path(__file__).resolve().parent
NATIVE = HERE.parent.parent / 'native'
OUT = NATIVE / 'build' / 'inputs'
RAW = OUT / 'raw'                      # what the servers returned, kept so that a rerun asks nothing twice
RAW.mkdir(parents=True, exist_ok=True)
FEATURES = sorted(json.load(open(NATIVE / 'build/india/watersheds.json'))['features'], key=lambda f: f['properties']['uid'])
UIDS = [f['properties']['uid'] for f in FEATURES]
SEASONS = list(range(2017, 2026))      # calendar years of the drought seasons, start years of the maps

def connect():
    import ee
    key = os.environ['CORESTACK_KEY']
    info = json.load(open(key))
    ee.Initialize(ee.ServiceAccountCredentials(info['client_email'], key), project=info['project_id'])
    return ee

UNIT = {'': 1, 'k': 1e3, 'M': 1e6, 'm': 1e-3, 'µ': 1e-6}
@contextlib.contextmanager
def cost(ee, what):
    """Adds the compute seconds of the calls inside to raw/cost.csv."""
    text = io.StringIO()
    with ee.profilePrinting(destination=text):
        yield
    total = 0
    for line in text.getvalue().split('\n')[1:]:
        m = re.match(r'\s*([\d.]+)([kMmµ]?)\s', line)
        if m: total += float(m[1]) * UNIT[m[2]]
    with open(RAW / 'cost.csv', 'a') as f: f.write(f'{what},{total:.2f}\n')

def cached(name, get):
    path = RAW / name
    if not path.exists():
        value = get()
        part = path.with_suffix('.part'); part.write_text(json.dumps(value)); part.rename(path)
    return json.loads(path.read_text())

# {1 Grids} A grid is (crs, x of the left edge, y of the top edge, pixel width, pixel height).
SRTM = ('EPSG:4326', -180.0001388888889, 60.00013888888889, 1 / 3600, 1 / 3600)
SOIL = ('EPSG:4326', -180.002170844, 90.002208316, 0.002245788210303053, 0.002245788210300429)
CHIRPS = ('EPSG:4326', -180, 50, 0.05, 0.05)
SINUSOIDAL, EARTH = 'SR-ORG:6974', 6371007.181
MODIS_PX = 463.3127165279165
MODIS = (SINUSOIDAL, -20015109.354, 10007554.677003, MODIS_PX, MODIS_PX)

def sinusoidal(lon, lat):
    import numpy as np
    return EARTH * np.radians(lon) * np.cos(np.radians(lat)), EARTH * np.radians(lat)

def read_grid(ee, image, grid, col, row, width, height, check=False, empty=-9999):
    """The bands of an image on pixels [row, row + height) by [col, col + width) of a grid, as lists."""
    crs, x, y, dx, dy = grid
    proj = ee.Projection(crs, [dx, 0, x, 0, -dy, y])
    corners = [x + (col + .02) * dx, y - (row + height - .02) * dy, x + (col + width - .02) * dx, y - (row + .02) * dy]
    box = ee.Geometry.Rectangle(corners, ee.Projection(crs), False)
    image = image.reproject(proj)
    if check: image = image.addBands(ee.Image.pixelCoordinates(proj).floor().toInt().rename("px", "py").reproject(proj))
    want = image.bandNames().size().getInfo()
    got = image.sampleRectangle(box, None, empty).getInfo()['properties']
    got = {name: v for name, v in got.items() if isinstance(v, list)}   # the image's own properties come along
    for name, v in got.items():
        assert len(v) == height and len(v[0]) == width, (name, len(v), len(v[0]), height, width)
    assert len(got) == want, f'{want - len(got)} bands without any value'
    if check:
        assert got['px'][0][0] == col and got['px'][-1][-1] == col + width - 1
        assert got['py'][0][0] == row and got['py'][-1][-1] == row + height - 1
        del got['px'], got['py']
    return got

# {1 The published maps}
def land_cover(year):
    """Class of each 10 m pixel (0: no data), and the map's left, top and pixel size in degrees."""
    import numpy as np, struct, zlib
    d = open(NATIVE / f'build/india/{year}.tif', 'rb').read()
    assert d[:4] == b'MM\0*'
    at, = struct.unpack('>I', d[4:8]); n, = struct.unpack('>H', d[at:at + 2]); tag = {}
    for i in range(n):
        k, ty, c, = struct.unpack('>HHI', d[at + 2 + 12 * i:at + 10 + 12 * i]); p = at + 10 + 12 * i
        size, code = {1: (1, 'B'), 2: (1, 'c'), 3: (2, 'H'), 4: (4, 'I'), 5: (8, 'Q'), 12: (8, 'd')}[ty]
        if c * size > 4: p, = struct.unpack('>I', d[p:p + 4])
        tag[k] = struct.unpack(f'>{c}{code}', d[p:p + c * size])
    w, h = tag[256][0], tag[257][0]; m = tag[34264]
    assert tag[322][0] == tag[323][0] == 512 and tag.get(317, (1,))[0] == 1
    out = np.zeros((h, w), np.uint8); across = (w + 511) // 512
    for i, (o, c) in enumerate(zip(tag[324], tag[325])):
        t = np.frombuffer(zlib.decompress(d[o:o + c]), np.uint8).reshape(512, 512)
        r, q = 512 * (i // across), 512 * (i % across)
        out[r:r + 512, q:q + 512] = t[:h - r, :w - q]
    return out, (m[3], m[7], m[0], -m[5])

def shapes():
    """Each watershed as a shapely geometry in degrees, in the order of UIDS, with the full
    coordinates of the shapefile, as the class areas stage reads them."""
    import geopandas
    table = geopandas.read_file(f'zip://{NATIVE}/build/india/layer.zip').set_index('uid')
    return [table.geometry[u] for u in UIDS]

def members(shape, x, y, dx, dy, w, h):
    """The rows and columns of the pixels of a north-up grid whose centre is inside a shape."""
    import numpy as np, shapely
    a, b, c, d = shape.bounds
    c0, c1 = max(int((a - x) / dx) - 1, 0), min(int((c - x) / dx) + 2, w)
    r0, r1 = max(int((y - d) / dy) - 1, 0), min(int((y - b) / dy) + 2, h)
    cx, cy = np.meshgrid(x + (np.arange(c0, c1) + .5) * dx, y - (np.arange(r0, r1) + .5) * dy)
    shapely.prepare(shape)
    r, c = np.nonzero(shapely.contains_xy(shape, cx, cy))
    return r + r0, c + c0

def save(name, array, unit, axes, note=''):
    """Writes an array as little-endian int32 (int64 for areas) and records it for the manifest."""
    import numpy as np
    a = np.asarray(array); a = a.astype('<i8' if np.abs(a).max() > 2**31 - 1 else '<i4')
    a.tofile(OUT / f'{name}.bin')
    path = OUT / 'arrays.json'; all_ = json.loads(path.read_text()) if path.exists() else {}
    all_[name] = {'file': f'{name}.bin', 'type': 'int64' if a.dtype.itemsize == 8 else 'int32', 'shape': list(a.shape),
                  'axes': axes, 'unit': unit, 'note': note}
    path.write_text(json.dumps(all_, indent=1))
    print(name, a.shape, a.dtype, 'missing', int((a == -1).sum()))
