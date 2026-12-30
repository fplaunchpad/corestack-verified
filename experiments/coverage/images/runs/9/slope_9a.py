"""Heights and slopes of Earth Engine at squares of 14 by 14 cells of CGIAR/SRTM90_V4, to read only. Answers are kept in slope.json; a second run asks nothing.
Needs CORESTACK_KEY, the path of a key, which is only handed to the library."""
import json, os, pathlib, re
import ee
KEPT = pathlib.Path(__file__).with_name('slope.json'); found = json.loads(KEPT.read_text()) if KEPT.exists() else {}
def once(name, make):
    if name not in found:
        if not ee.data.is_initialized(): ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
        try: answer = make().getInfo()
        except ee.EEException as x: answer = {'error': re.sub(r'\S+@\S+', '<account>', str(x))[:400]}
        found[name] = answer; KEPT.write_text(json.dumps(found, sort_keys=True) + '\n')
    return found[name]
SITES = {'Ghats 10 N': (77.05, 10.15), 'Garhwal 30.5 N': (79.3, 30.5), 'Ladakh 34.5 N': (76.5, 34.5), 'Andes 33 S': (-70.0, -33.0), 'Norway 59.9 N': (7.0, 59.9),
         'Norway 60 N, edge': (6.8, 59.9985), 'Konkan coast 16 N': (73.4615, 16.0), 'Kanyakumari 8 N': (77.55, 8.077)}
def square(lon, lat, n=14):
    dem = ee.Image('CGIAR/SRTM90_V4'); p = dem.projection(); d = n / 2400
    def text(v): return v.toDouble().unmask(-99999)
    im = text(dem.select(0).rename('h')).addBands(text(ee.Terrain.slope(dem).rename('s'))).addBands(ee.Image.pixelLonLat().toDouble()).reproject(p)
    return im.sampleRectangle(ee.Geometry.Rectangle([lon - d, lat - d, lon + d, lat + d], 'EPSG:4326', False), defaultValue=-99999).toDictionary(['h', 's', 'longitude', 'latitude'])
if __name__ == '__main__':
    print(once('projection', lambda: ee.Image('CGIAR/SRTM90_V4').projection()))
    for k, (x, y) in SITES.items():
        r = once(k, lambda: square(x, y)); print(k, r.get('error') or (len(r['h']), len(r['h'][0]), 'missing', sum(v == -99999 for q in r['h'] for v in q), 'slope missing', sum(v == -99999 for q in r['s'] for v in q), 'steepest', max(max(q) for q in r['s'])))
