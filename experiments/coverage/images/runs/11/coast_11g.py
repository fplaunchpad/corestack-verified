"""The line between four whole-degree cells at the coast of south India, where a cell stands on few of its 16 cells: does such a cell count less? To read only."""
import ee
from grids_11a import once, scene
from cells_11c import day, BANDS
def ask(n=12):
    m = day().mean(); f = ee.FeatureCollection([ee.Feature(ee.Geometry.Point([74.55 + .66 * i, 7.55 + .61 * j])) for i in range(n) for j in range(n)]); o = ee.Projection('EPSG:4326').atScale(1000); own = m.projection()
    im = ee.Image.cat(m.resample('bilinear').toDouble().rename(['line_' + b for b in BANDS]), ee.Image.pixelLonLat().toDouble()).reproject(o); k = ee.Image.cat(m.mask().toDouble().rename(['mask_' + b for b in BANDS])).unmask(0).reproject(own)
    return ee.List([im.reduceRegions(f, ee.Reducer.first(), crs=o).toList(n * n).map(lambda g: ee.Feature(g).toDictionary()), k.sampleRectangle(ee.Geometry.Rectangle([74.01, 7.01, 82.99, 14.99], 'EPSG:4326', False), defaultValue=0).toDictionary()])
if __name__ == '__main__': r = once('coast', ask); print(r if 'error' in r else (r[0][:2], [[round(255 * x) for x in q] for q in r[1]['mask_Tair_f_inst']]))
