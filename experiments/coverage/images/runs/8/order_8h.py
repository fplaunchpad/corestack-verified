"""Which mean Earth Engine takes first, over the images of a list or over the small cells of a large one.
Two stored images with gaps from clouds (surface temperature of MODIS, 1 km), asked at cells of FACTOR by FACTOR stored ones."""
import os, sys, ee, numpy as np
ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
N = 32
def ask(image, step, size, p, x, y):
    t = p['transform']
    return ee.data.computePixels({'expression': image.unmask(-1).toDouble(), 'fileFormat': 'NUMPY_NDARRAY', 'grid': {'dimensions': {'width': size, 'height': size},
        'affineTransform': {'scaleX': t[0]*step, 'shearX': 0, 'translateX': t[2]+t[0]*x, 'shearY': 0, 'scaleY': t[4]*step, 'translateY': t[5]+t[4]*y}, 'crsWkt': p['wkt']}})['v']
c = ee.ImageCollection('MODIS/061/MOD11A1').filterDate(sys.argv[1], sys.argv[2]).select(['LST_Day_1km'], ['v'])
l = c.toList(2); one = [ee.Image(l.get(i)) for i in (0, 1)]
print('columns and rows of the grid start at', end=' ')
info = one[0].projection().getInfo(); p = {'transform': info['transform'], 'wkt': one[0].projection().wkt().getInfo()}
cx, cy = ee.Geometry.Point([77.5, 15]).transform(one[0].projection(), 1).coordinates().getInfo()
t = p['transform']; x = int(cx) // 64 * 64; y = int(cy) // 64 * 64
print(x, y)
def mean(a, axis):
    m = np.ma.masked_equal(a, -1); return m.mean(axis=axis)
for f in (2, 4):
    fine = np.stack([ask(i, 1, N*f, p, x, y) for i in one])
    large = np.stack([ask(i, f, N, p, x, y) for i in one])
    got = np.ma.masked_equal(ask(c.mean(), f, N, p, x, y), -1)
    b = fine.reshape(2, N, f, N, f)
    cells = np.ma.masked_equal(b, -1).mean(axis=(2, 4))
    images_first = mean(fine, 0).reshape(N, f, N, f).mean(axis=(1, 3))
    cells_first = cells.mean(axis=0)
    of_large = mean(large, 0)
    apart = ~np.ma.getmaskarray(got) & (np.abs(images_first.filled(0)-cells_first.filled(0)) > 0.5)
    far = lambda a: float(np.abs(a-got)[apart].max()) if apart.any() else None
    print('factor', f, 'cells with a value', int(got.count()), 'where the two orders differ by more than 0.5:', int(apart.sum()))
    print('   largest distance there: from the mean of the large cells of each image', far(of_large), '; cells first', far(cells_first), '; images first', far(images_first))
    print('   one image, large cell against the plain mean of its small ones:', float(np.abs(np.ma.masked_equal(large, -1)-cells).max()))
