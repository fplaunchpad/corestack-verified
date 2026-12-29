"""Which cell of MODIS does a pixel of 30 m get in the filled series (82, 228)? One request, about 1,700 pixels and 200 cells read.
CORESTACK_KEY is the path of a key for a service account. It writes nothing.

A square of 1.2 km is asked on the grid of the code, longitude and latitude at 30 m. `code` is the median of the window as pairLSModis makes it, one image here. `i` and `j` are
the column and the row of the cell of MODIS in which the centre of the pixel lies. `smooth` is the same image after resample('bilinear'), so that a difference can be seen.
The second table is the image on its own grid, where nothing is resampled: the value of each cell by its i and j.
Seen on 30 December 2026: 1,681 of 1,681 pixels have the value of the cell under their centre, and bilinear differs at 1,637.
The rule is right when `code` is the value of cell (i, j) at every pixel, but for a few pixels whose centre is within some metres of an edge. `smooth` has to differ at most of them."""
import os
import ee
ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
square = ee.Geometry.Rectangle([78.050, 13.400, 78.061, 13.411], 'EPSG:4326', False)
images = ee.ImageCollection('MODIS/061/MOD13Q1').filterDate('2022-10-08', '2022-10-24').select(['NDVI', 'SummaryQA'])
one = ee.Image(images.first()).select('NDVI'); own = one.projection()
place = ee.Image.pixelCoordinates(own).rename(['x', 'y'])
fine = images.filterBounds(square).median().select(['NDVI'], ['code']).addBands(one.resample('bilinear').rename('smooth')).addBands(place)
a = fine.sample(region=square, scale=30, projection='EPSG:4326', geometries=False)
b = one.addBands(place).sample(region=square.buffer(800), projection=own, geometries=False)
table = lambda f, names: f.reduceColumns(ee.Reducer.toList(len(names)), names).get('list')
got = ee.Dictionary({'images': images.size(), 'pixels': table(a, ['code', 'smooth', 'x', 'y']), 'cells': table(b, ['NDVI', 'x', 'y'])}).getInfo()
cell = {(int(x // 1), int(y // 1)): v for v, x, y in got['cells']}; right = wrong = none = differ = 0; far = 0.0
for v, s, x, y in got['pixels']:
    w = cell.get((int(x // 1), int(y // 1))); edge = min(x % 1, 1 - x % 1, y % 1, 1 - y % 1) * 231.656
    if w is None: none += 1
    elif w == v: right += 1
    else: wrong += 1; far = max(far, edge)
    differ += abs(s - v) > 1
print(got['images'], 'image in the window (has to be 1);', len(got['pixels']), 'pixels,', len(cell), 'cells,', len(set(cell.values())), 'values')
print('value of the cell under the centre:', right, '; another value:', wrong, f', the farthest of these {far:.1f} m from an edge of its cell; no cell read:', none, '; bilinear differs at', differ)
