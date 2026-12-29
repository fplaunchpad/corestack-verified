"""On which grid the pixels lie: the projections of the images that the code uses, what scale does, and what is seen of a finer class map."""
from region import *
begin(); R = ee.Reducer; D = ee.Dictionary; P = ee.Geometry.Point([78.05, 13.4]); box1 = P.buffer(300).bounds()
DS = 'projects/corestack-datasets/assets/datasets/'; AL = 'projects/corestack-datasets-alpha/assets/datasets/'
def pr(i): p = ee.Image(i).select(0).projection(); return D({'crs': p.crs(), 'transform': p.transform(), 'scale': p.nominalScale()})
hls = ee.ImageCollection('NASA/HLS/HLSL30/v002').filterBounds(P).filterDate('2022-12-01', '2022-12-20').select('B5')
dw = ee.ImageCollection('GOOGLE/DYNAMICWORLD/V1').filterBounds(P).filterDate('2022-12-01', '2022-12-20').select('label')
l8 = ee.ImageCollection('LANDSAT/LC08/C02/T1_TOA').filterBounds(P).filterDate('2022-12-01', '2022-12-20').select(['B5', 'B6'])
print('projections', once('projections', lambda: D({'constant': pr(ee.Image(1)), 'one HLS image': pr(hls.first()), 'median of HLS': pr(hls.median()), 'median of HLS, clipped, to bands': pr(ee.ImageCollection([hls.median().clip(box1)]).toBands()), 'mode of Dynamic World': pr(dw.mode()), 'NDMI of a mean': pr(l8.mean().normalizedDifference(['B5', 'B6'])), 'SRTM': pr(ee.Image('USGS/SRTMGL1_003'))})))
for k, a in {'LULC v4 2022': DS + 'lulc_v4/pan_india/lulc_v4_2022_2023', 'LULC v3 2022': DS + 'LULC_v3_river_basin/pan_india_lulc_v3_2022_2023', 'FLDAS annual': AL + 'ET_FLDAS/ET_annual/ET_2017_2018_Hydroyear', 'FLDAS fortnight': AL + 'ET_FLDAS/ET_fortnight/Hydro_20200111_20200124'}.items():
    print('asset', k, once(f'asset {k}', lambda: D({'projection': pr(ee.Image(a)), 'type': ee.Image(a).bandTypes(), 'properties': ee.Image(a).propertyNames()})))
# scale on an image that has the made-up grid of its own: numbers of the rows that a box of exactly 2 by 2 pixels sees, with their weights
i, j = columns(); own = j.setDefaultProjection(proj()); b = box(10, 10, 12, 12); h = lambda im, **k: im.reduceRegion(R.frequencyHistogram(), b, **k).values().get(0)
print('scale', once('scale and grid', lambda: D({'crsTransform': h(own, crs=CRS, crsTransform=GRID), 'scale 30, own grid': h(own, scale=30), 'no scale': h(own), 'crs and scale 30': h(own, crs=CRS, scale=30), 'scale 10': h(own, scale=10), 'scale 60': h(own, scale=60), 'scale 30 in degrees': h(own, crs='EPSG:4326', scale=30)})))
# positions of the pixels at scale 30 in degrees, and which of nine finer pixels is seen
ll = ee.Image.pixelLonLat(); w = P.buffer(45).bounds(); m = 111319.49079327358
fine = ee.Image.pixelCoordinates(ee.Projection('EPSG:4326').scale(10 / m, -10 / m)); lab = fine.select('x').floor().mod(3).add(fine.select('y').floor().mod(3).multiply(10)).rename('c')
print('positions', once('positions at 30 m in degrees', lambda: D({'lon / pixel': ll.select(0).multiply(m / 30).reduceRegion(R.toList(), w, 30).values().get(0), 'lat / pixel': ll.select(1).multiply(m / 30).reduceRegion(R.toList(), w, 30).values().get(0), 'which of nine': lab.reduceRegion(R.toList(), w, 30).values().get(0)})))
print(total())
