"""Which outlines filterBounds takes, with made-up squares, and what the table of the zones holds. To read only."""
import ee
from grids_11a import once
AEZ = 'projects/ext-datasets/assets/datasets/Agro_Ecological_Zones'
def table():
    t = ee.FeatureCollection(AEZ)
    return t.map(lambda f: ee.Feature(None, {'code': f.get('ae_regcode'), 'index': f.get('system:index'), 'geodesic': f.geometry().geodesic(), 'type': f.geometry().type(), 'area': f.geometry().area(100), 'corners': ee.Number(f.geometry().geometries().map(lambda g: ee.Geometry(g).coordinates().flatten().size()).reduce(ee.Reducer.sum())).divide(2), 'kinds': f.geometry().geometries().map(lambda g: ee.Geometry(g).type()).distinct(), 'crs': f.geometry().projection().crs()})).toList(100).map(lambda f: ee.Feature(f).toDictionary())
def box(w, s, e, n, geodesic): return ee.Geometry.Polygon([[[w, s], [e, s], [e, n], [w, n]]], None, geodesic)
CASES = {'share an area': (.5, .5, 1.5, 1.5), 'share a side': (1, 0, 2, 1), 'share a corner': (1, 1, 2, 2), 'inside': (.4, .4, .6, .6), 'gap 1e-3 m': (1 + 1e-8, 0, 2, 1), 'gap 0.1 m': (1 + 1e-6, 0, 2, 1), 'gap 1 m': (1 + 1e-5, 0, 2, 1), 'gap 11 m': (1 + 1e-4, 0, 2, 1), 'gap 1 km': (1.01, 0, 2, 1), 'corner gap 0.1 m': (1 + 1e-6, 1 + 1e-6, 2, 2), 'north, straight in degrees 100 m apart': (0, 1.001, 1, 2)}
def made(geodesic, y=20, x=77):
    zone = ee.FeatureCollection([ee.Feature(box(x, y, x + 1, y + 1, geodesic), {'n': 1})]); out = {}
    for k, (w, s, e, n) in CASES.items(): out[k] = zone.filterBounds(ee.FeatureCollection([ee.Feature(box(x + w, y + s, x + e, y + n, geodesic))]).geometry()).size()
    ring = ee.Feature(ee.Geometry.Polygon([[[x, y], [x + 1, y], [x + 1, y + 1], [x, y + 1]], [[x + .2, y + .2], [x + .2, y + .8], [x + .8, y + .8], [x + .8, y + .2]]], None, geodesic)); out['in a hole'] = ee.FeatureCollection([ring]).filterBounds(box(x + .4, y + .4, x + .6, y + .6, geodesic)).size()
    ell = ee.Feature(ee.Geometry.Polygon([[[x, y], [x + 1, y], [x + 1, y + .1], [x + .1, y + .1], [x + .1, y + 1], [x, y + 1]]], None, geodesic)); out['in the box only'] = ee.FeatureCollection([ell]).filterBounds(box(x + .5, y + .5, x + .6, y + .6, geodesic)).size()
    return ee.Dictionary(out)
def order():
    a = ee.Feature(box(77, 20, 78, 21, False), {'code': 5}); b = ee.Feature(box(77.5, 20, 79, 21, False), {'code': 3}); r = box(77.4, 20.2, 78.5, 20.4, False)
    return ee.List([ee.FeatureCollection([a, b]).filterBounds(r).first().get('code'), ee.FeatureCollection([b, a]).filterBounds(r).first().get('code'), ee.FeatureCollection(AEZ).filterBounds(ee.Geometry.Rectangle([76, 11, 79, 15], 'EPSG:4326', False)).aggregate_array('ae_regcode'), ee.FeatureCollection(AEZ).aggregate_array('ae_regcode')])
def bend():
    """a side of 10 degrees along 25 N: straight in degrees or on the sphere. A small square stands north of the straight line and south of the arc"""
    small = box(79.9, 25.05, 80.1, 25.08, False); return ee.Dictionary({str(g): ee.FeatureCollection([ee.Feature(box(75, 20, 85, 25, g))]).filterBounds(small).size() for g in (True, False)})
if __name__ == '__main__':
    print(once('zones, table', table)); print('planar', once('zones, made up, planar', lambda: made(False))); print('geodesic', once('zones, made up, geodesic', lambda: made(True))); print(once('zones, order', order)); print('bend', once('zones, bend', bend))
