"""Two made-up cases on the grid of the model: a cell without a height between four that have one, and a slope just below 30 degrees. To read only; answers are kept in slope.json."""
import math
import ee
from slope_9a import once
COL = math.floor((79.3 + 180) * 1200); WHERE = (COL + .5) / 1200 - 180
def at(row): return ee.Geometry.Point([WHERE, 60 - (row + .5) / 1200])
def base(row=53897): p = ee.Image('CGIAR/SRTM90_V4').projection(); c = ee.Image.pixelCoordinates(p); return p, c.select('x').floor().subtract(COL), c.select('y').floor().subtract(row)
def hole():
    p, x, y = base(); h = x.multiply(50).add(1000).toDouble(); s = ee.Terrain.slope(h.updateMask(x.neq(0).Or(y.neq(0))).setDefaultProjection(p)).toDouble().unmask(-99999); one = ee.Terrain.slope(h.setDefaultProjection(p)).toDouble()
    return ee.Image.cat(s.rename('with the hole'), one.rename('without')).reduceRegion(ee.Reducer.first(), at(53897), crs=p)
def edge(row, east, north, crs):
    """a plane with these differences between the two neighbours, asked at one point"""
    p, x, y = base(row); s = ee.Terrain.slope(x.multiply(east / 2).subtract(y.multiply(north / 2)).add(1000).toDouble().setDefaultProjection(p))
    im = ee.Image.cat(s.toDouble().rename('slope'), s.gte(30).toDouble().rename('steep'), ee.Image(5).toInt8().where(s.gte(30), 6).toDouble().rename('label'))
    return im.reduceRegion(ee.Reducer.first(), at(row), crs=p if crs == 'own' else 'EPSG:4326', **({} if crs == 'own' else {'scale': 10}))
if __name__ == '__main__':
    print('hole', once('made up, hole', hole))
    for row, x, y in ((59552, 103, 22), (48320, 80, 65), (48870, 101, 0), (57612, 103, 19)):   # below 30 by 3e-8, 1.7e-6, 2.3e-6 and 1.6e-6 degrees
        for crs in ('own', '10 m'): print(row, x, y, crs, once(f'made up, {row} {x} {y} {crs}', lambda: edge(row, x, y, crs)))
