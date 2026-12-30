"""Where a pixel lies in the grids of the weather and of MODIS, as Earth Engine has it, and what its line between four cells gives. To read only; answers are kept in found.json.
Needs CORESTACK_KEY, the path of a key, which is only handed to the library."""
import json, os, pathlib, re
import ee
KEPT = pathlib.Path(__file__).with_name('found.json'); found = json.loads(KEPT.read_text()) if KEPT.exists() else {}
def once(name, make):
    if name not in found:
        if not ee.data.is_initialized(): ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
        try: answer = make().getInfo()
        except ee.EEException as x: answer = {'error': re.sub(r'\S+@\S+', '<account>', str(x))[:500]}
        found[name] = answer; KEPT.write_text(json.dumps(found, sort_keys=True) + '\n')
    return found[name]
MODIS, GLDAS, LANDSAT = 'MODIS/061/MOD16A2GF', 'NASA/GLDAS/V021/NOAH/G025/T3H', 'LANDSAT/LC08/C02/T1_L2'
SITES = {'Chintamani': (78.05, 13.4), 'Kanyakumari': (77.55, 8.2), 'Garhwal': (79.3, 30.5), 'Assam': (94.9, 27.4), 'Kutch': (69.5, 23.5)}
def scene(x, y): return ee.ImageCollection(LANDSAT).filterBounds(ee.Geometry.Point([x, y])).filterDate('2022-11-01', '2023-05-01').first().select('SR_B5')
def grids():
    pet = ee.ImageCollection(MODIS).filterDate('2022-12-01', '2022-12-20').first().select('PET'); g = ee.ImageCollection(GLDAS).filterDate('2022-12-27', '2022-12-28').select('Tair_f_inst')
    return ee.Dictionary({'MODIS': [pet.projection().wkt(), pet.projection().transform(), pet.get('system:index')], 'GLDAS': [g.first().projection().wkt(), g.first().projection().transform()], 'mean': [g.mean().projection().wkt(), g.mean().projection().transform()],
        **{k: [scene(*v).projection().wkt(), scene(*v).projection().transform(), scene(*v).get('system:index')] for k, v in SITES.items()}})
def corner(x, y, target, n=9):
    """at n by n pixels of a scene, 3 km apart: longitude, latitude, and the places in the grids: by pixelCoordinates, and by the straight line between cells whose number is their own column or row"""
    p = scene(x, y).projection() if target == 'scene' else ee.Projection('EPSG:4326').atScale(30); pet = ee.ImageCollection(MODIS).filterDate('2022-12-01', '2022-12-20').first().select('PET').projection(); day = ee.ImageCollection(GLDAS).filterDate('2022-12-27', '2022-12-28').select('Tair_f_inst').mean().projection()
    out = [ee.Image.pixelLonLat().toDouble(), ee.Image.pixelCoordinates(p).toDouble().rename(['X', 'Y'])]
    for name, q in (('modis', pet), ('degree', day)):
        c = ee.Image.pixelCoordinates(q).toDouble(); out += [c.rename([name + '_x', name + '_y']), c.floor().setDefaultProjection(q).resample('bilinear').rename([name + '_line_x', name + '_line_y'])]
    im = ee.Image.cat(out).reproject(crs=p, scale=30) if target == 'scene' else ee.Image.cat(out).reproject(p)
    centre = ee.Geometry.Point([x, y]).transform(p, .001).coordinates(); step = 3000 if target == 'scene' else .027
    points = [ee.Feature(ee.Geometry.Point([ee.Number(centre.get(0)).add(step * (i - n // 2)), ee.Number(centre.get(1)).add(step * (j - n // 2))], p)) for i in range(n) for j in range(n)]
    return im.reduceRegions(collection=ee.FeatureCollection(points), reducer=ee.Reducer.first(), crs=p, **({'scale': 30} if target == 'scene' else {})).toList(n * n).map(lambda f: ee.Feature(f).toDictionary())
if __name__ == '__main__':
    print(json.dumps(once('grids', grids), indent=1)[:9000])
    for k, (x, y) in SITES.items():
        for t in ('scene', 'degrees'): r = once(f'places {k} {t}', lambda: corner(x, y, t)); print(k, t, r if 'error' in r else (len(r), r[0]))
