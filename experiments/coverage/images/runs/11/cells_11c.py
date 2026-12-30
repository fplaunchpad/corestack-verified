"""How Earth Engine makes a whole-degree cell from the cells of GLDAS where some have no number, how a line between four cells of MODIS goes where one has none, and which pixel of a scene an output pixel in degrees shows. To read only."""
import sys, ee
from grids_11a import once, scene, MODIS, GLDAS
BANDS = ['Tair_f_inst', 'RootMoist_inst']
def day(): return ee.ImageCollection(GLDAS).filterDate('2022-12-27', '2022-12-28').select(BANDS)
def grid(west, south, wide, high):
    """the whole-degree cells of the mean, and the cells of 0.25 degrees of the mean on its own grid, with -9999 for none"""
    g = day(); own = g.first().projection(); m = g.mean().toDouble().unmask(-9999); r = ee.Geometry.Rectangle([west + .01, south + .01, west + wide - .01, south + high - .01], 'EPSG:4326', False); p1 = g.mean().projection()
    def take(im, p): return im.reproject(p).sampleRectangle(r, defaultValue=-9999).toDictionary(BANDS)
    return ee.Dictionary({'degree': take(g.mean().toDouble().unmask(-9999), p1), 'quarter': take(g.mean().reproject(own).toDouble().unmask(-9999), own), 'one image': take(g.first().toDouble().unmask(-9999), own), 'counts': take(g.count().reproject(own).toDouble().unmask(-9999), own)})
def lines(x, y, part, n=12):
    """a made-up image on the grid of MODIS with holes, and the PET of one date, both on the line between four cells at pixels of a scene"""
    p = scene(x, y).projection(); pet = ee.ImageCollection(MODIS).filterDate('2022-12-01', '2022-12-20').first().select('PET'); q = pet.projection(); c = ee.Image.pixelCoordinates(q).toDouble().floor(); a, b = c.select('x'), c.select('y')
    v = a.multiply(7919).add(b.multiply(104729)).mod(1000).add(1).toDouble().setDefaultProjection(q); hole = a.add(b.multiply(3)).mod(7).neq(0); valid = pet.updateMask(pet.gte(0)).updateMask(pet.lte(32700))
    im = ee.Image.cat(ee.Image.pixelCoordinates(q).toDouble().rename(['x', 'y']), v.updateMask(hole).setDefaultProjection(q).resample('bilinear').unmask(-9999).rename('holes'), valid.divide(8).resample('bilinear').toDouble().rename('pet')).reproject(crs=p, scale=30)
    f = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([x + .0031 * i, y + .0027 * j])) for i in range(n) for j in range(n)]); own = pet.toDouble().unmask(-9999).reproject(q)
    k = ee.Kernel.fixed(3, 3, [[1] * 3] * 3, 1, 1); around = own.neighborhoodToArray(k).reproject(q).rename('around')
    return im.reduceRegions(f, ee.Reducer.first(), crs=p, scale=30).toList(n * n).map(lambda g: ee.Feature(g).toDictionary()) if part == 'line' else around.reduceRegions(f, ee.Reducer.first(), crs=q).toList(n * n).map(lambda g: ee.Feature(g).toDictionary())
def through(x, y, n=8):
    """the image of a scene's grid seen by output pixels of 30 m in degrees, as in the export for whole zones"""
    p = scene(x, y).projection(); o = ee.Projection('EPSG:4326').atScale(30); c = ee.Image.pixelCoordinates(p).toDouble()
    im = ee.Image.cat(c.rename(['X', 'Y']), c.reproject(crs=p, scale=30).rename(['seen_X', 'seen_Y']), ee.Image.pixelLonLat().toDouble().reproject(crs=p, scale=30).rename(['seen_lon', 'seen_lat'])).reproject(o)
    return im.reduceRegions(ee.FeatureCollection([ee.Feature(ee.Geometry.Point([x + .00037 * i, y + .00041 * j])) for i in range(n) for j in range(n)]), ee.Reducer.first(), crs=o).toList(n * n).map(lambda g: ee.Feature(g).toDictionary())
if __name__ == '__main__':
    for k, v in {'south India': (74, 7, 9, 8), 'Gujarat': (68, 20, 6, 5), 'Bengal': (86, 20, 6, 4)}.items(): r = once(f'cells {k}', lambda: grid(*v)); print(k, r.get('error') or {q: (len(w[BANDS[0]]), len(w[BANDS[0]][0])) for q, w in r.items()})
    for k, v in {'Garhwal': (79.3, 30.4), 'Assam': (94.9, 27.4)}.items(): 
        for part in ('line', 'cells'): r = once(f'{part} {k}', lambda: lines(*v, part)); print(k, r if 'error' in r else (len(r), r[0]))
    r = once('through', lambda: through(78.05, 13.4)); print(r if 'error' in r else r[0])
