"""The images of single pixels that real.py reads: kept in found.json."""
from made6 import *
from facts_6_places import PLACES
begin(); pt = ee.Geometry.Point
def region(name, c, bands, scale, p, *f):
    def go():
        x = ee.ImageCollection(c)
        for g in f: x = x.filter(g)
        return x.select(bands).getRegion(pt(p), scale).slice(1).map(lambda v: ee.List(v).slice(3))
    return ask(name, go)
for k, p in PLACES.items():
    region(f'mod13, {k}', 'MODIS/061/MOD13Q1', ['NDVI', 'SummaryQA'], 250, p, ee.Filter.date('2022-06-01', '2023-08-01'))
    region(f'mod09, {k}', 'MODIS/061/MOD09A1', ['sur_refl_b01', 'sur_refl_b02', 'sur_refl_b04', 'sur_refl_b06', 'StateQA'], 500, p, ee.Filter.date('2000-01-01', '2025-01-01'), ee.Filter.calendarRange(170, 275, 'day_of_year'))
    region(f'chirps, {k}', 'UCSB-CHG/CHIRPS/DAILY', ['precipitation'], 5566, p, ee.Filter.date('1981-01-01', '2025-01-01'), ee.Filter.calendarRange(183, 212, 'day_of_year'))
india = ee.Geometry.Rectangle([72, 9, 86, 29], None, False)
def codes():
    i = ee.Image(ee.ImageCollection('MODIS/061/MOD13Q1').filterDate('2022-07-01', '2022-08-01').first()); q = i.select('SummaryQA').unmask(9)
    return q.add(i.select('NDVI').mask().Not().multiply(10)).rename('c').reduceRegion(ee.Reducer.frequencyHistogram(), india, 5000, maxPixels=1e7)
print('quality, with 10 more where MODIS has no NDVI, 9 for no quality:', ask('mod13 without a value', codes))
print('requests', total())
