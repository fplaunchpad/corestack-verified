"""On which grid is the slope worked out? Heights and slopes at output pixels of 10 m and 30 m without a named grid for the slope, and cells whose slope is close to 30 degrees. To read only; answers are kept in slope.json."""
import ee
from slope_9a import once
def out(lon, lat, scale, n=30):
    dem = ee.Image('CGIAR/SRTM90_V4'); p = ee.Projection('EPSG:4326').atScale(scale); d = scale * n / 2 / 111000
    im = dem.toDouble().rename('h').addBands(ee.Terrain.slope(dem).toDouble().rename('s')).addBands(ee.Image.pixelLonLat().toDouble()).reproject(p)
    return im.sampleRectangle(ee.Geometry.Rectangle([lon - d, lat - d, lon + d, lat + d], 'EPSG:4326', False), defaultValue=-99999).toDictionary(['h', 's', 'longitude', 'latitude'])
def label(lon, lat, n=30):
    """the step of the code with a made-up label 5 everywhere, at output pixels of 10 m"""
    dem = ee.Image('CGIAR/SRTM90_V4'); p = ee.Projection('EPSG:4326').atScale(10); d = 10 * n / 2 / 111000; five = ee.Image(5).toInt8()
    im = five.where(five.eq(5).And(ee.Terrain.slope(dem).gte(30)), 6).toDouble().rename('l').addBands(ee.Image.pixelLonLat().toDouble()).reproject(p)
    return im.sampleRectangle(ee.Geometry.Rectangle([lon - d, lat - d, lon + d, lat + d], 'EPSG:4326', False), defaultValue=-99999).toDictionary(['l', 'longitude', 'latitude'])
def close(lon, lat, d=0.1):
    dem = ee.Image('CGIAR/SRTM90_V4'); p = dem.projection(); s = ee.Terrain.slope(dem).toDouble().rename('s'); k = ee.Kernel.fixed(3, 3, [[0, 1, 0], [1, 0, 1], [0, 1, 0]], 1, 1)
    im = s.addBands(dem.toDouble().neighborhoodToBands(k)).addBands(ee.Image.pixelLonLat().toDouble()).updateMask(s.subtract(30).abs().lt(0.05)).reproject(p)
    return im.sample(region=ee.Geometry.Rectangle([lon - d, lat - d, lon + d, lat + d], 'EPSG:4326', False), projection=p, dropNulls=True).limit(200)
if __name__ == '__main__':
    for k, (x, y) in {'Garhwal': (79.3, 30.5), 'Ghats': (77.05, 10.15)}.items():
        for m in (10, 30):
            r = once(f'output {m} m {k}', lambda: out(x, y, m)); print(k, m, r.get('error') or (len(r['h']), len(r['h'][0])))
        r = once(f'label 10 m {k}', lambda: label(x, y)); print(k, r.get('error') or len(r['l']))
        r = once(f'close {k}', lambda: close(x, y)); print(k, r.get('error') or (len(r['features']), r['features'][0]['properties'] if r['features'] else ''))
