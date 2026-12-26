"""Fetches CHIRPS rain and the MODIS composites for the drought inputs into raw/. drought.py uses them."""
import datetime as dt, math, sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from common import *
import weeks as W
BOXES = np.array([s.bounds for s in shapes()]); WEST, SOUTH = BOXES[:, :2].min(0); EAST, NORTH = BOXES[:, 2:].max(0)
def cells(margin=0):
    _, x, y, dx, dy = CHIRPS
    c0, c1 = math.floor((WEST - x) / dx) - margin, math.floor((EAST - x) / dx) + 1 + margin
    r0, r1 = math.floor((y - NORTH) / dy) - margin, math.floor((y - SOUTH) / dy) + 1 + margin
    return c0, r0, c1 - c0, r1 - r0
def pixels():
    lon, lat = np.concatenate([np.array(p.exterior.coords) for s in shapes() for p in (s.geoms if hasattr(s, 'geoms') else [s])]).T
    px, py = sinusoidal(lon, lat); _, x, y, d, _ = MODIS
    c0, c1, r0, r1 = (math.floor(v / d) for v in (px.min() - x, px.max() - x, y - py.max(), y - py.min()))
    return c0 - 1, r0 - 1, c1 - c0 + 3, r1 - r0 + 3
# The 12 stations of the mainland Kerala onset rule, as (longitude, latitude) of their CHIRPS cells.
KERALA = [(76.925, 8.475), (76.925, 9.025), (76.625, 8.875), (76.325, 9.525), (76.525, 9.575), (76.275, 9.975), (76.225, 10.525),
          (75.775, 11.275), (75.475, 11.775), (75.375, 11.875), (74.975, 12.525), (74.875, 12.925)]
YEARS = range(1981, 2026)

def rain_year(ee, year):
    daily = ee.ImageCollection('UCSB-CHG/CHIRPS/DAILY').select('precipitation')
    um = lambda image: image.multiply(1000).round().toInt()
    def get():
        parts = [daily.filterDate(W.start(year, w).isoformat(), W.start(year, w + 1).isoformat()) for w in range(1, 53)]
        weekly = ee.Image.cat([um(p.sum()).rename(f'w{i + 1:02d}') for i, p in enumerate(parts)])
        a, b = dt.date(year, 5, 7), dt.date(year, 9, 1)
        season = daily.filterDate(a.isoformat(), b.isoformat())
        days = um(season.toBands().rename([f'd{k:03d}' for k in range((b - a).days)]))
        points = ee.FeatureCollection([ee.Feature(ee.Geometry.Point(p), {'k': k}) for k, p in enumerate(KERALA)])
        at = days.setDefaultProjection('EPSG:4326', [.05, 0, -180, 0, -.05, 50]).reduceRegions(points, ee.Reducer.first(), 5566)
        names = ['k'] + [f'd{k:03d}' for k in range((b - a).days)]
        return {'counts': ee.List([p.size() for p in parts]).getInfo(), 'weekly': read_grid(ee, weekly, CHIRPS, *cells()),
                'daily': read_grid(ee, days, CHIRPS, *cells(10)),
                'kerala': at.reduceColumns(ee.Reducer.toList(len(names)), names).get('list').getInfo()}
    with cost(ee, f'chirps {year}'): return cached(f'chirps-{year}.json', get)

def green_year(ee, year):
    """NDVI and NDWI in ten thousandths, and whether the pixel is clear, of each composite that is there."""
    base = ee.ImageCollection('MODIS/061/MOD09A1')
    def get():
        here = {d for d in base.filterDate(f'{year}-01-01', f'{year + 1}-01-01').aggregate_array('system:index').getInfo()}
        use = [c for c, _ in W.season(year) if c.strftime('%Y_%m_%d') in here]
        bands = []
        for c in use:
            im = ee.Image(f'MODIS/061/MOD09A1/{c:%Y_%m_%d}'); q = im.select('StateQA')
            nir = im.select('sur_refl_b02').toFloat()
            index = lambda other: nir.subtract(other).divide(nir.add(other)).multiply(10000).round().clamp(-32000, 32000).toInt()
            clear = q.bitwiseAnd(3).eq(0).Or(q.bitwiseAnd(3).eq(3)).And(q.bitwiseAnd(4 + 1024).eq(0)).And(q.neq(65535)).unmask(0)
            bands += [index(im.select('sur_refl_b01').toFloat()).rename(f'v{c:%m%d}'), index(im.select('sur_refl_b06').toFloat()).rename(f'w{c:%m%d}'),
                      clear.toInt().rename(f'c{c:%m%d}')]
        return {'starts': [c.isoformat() for c in use], 'data': read_grid(ee, ee.Image.cat(bands), MODIS, *pixels(), year == 2000, -32768)}
    with cost(ee, f'mod09a1 {year}'): return cached(f'mod09a1-{year}.json', get)

def water_year(ee, year):
    """ET and potential ET in 0.1 mm of each 8-day composite; -1 where there is none."""
    base = ee.ImageCollection('MODIS/061/MOD16A2GF')
    def get():
        here = {d for d in base.filterDate(f'{year}-01-01', f'{year + 1}-01-01').aggregate_array('system:index').getInfo()}
        use = [c for c, _ in W.season(year) if c.strftime('%Y_%m_%d') in here]
        im = ee.Image.cat([ee.Image(f'MODIS/061/MOD16A2GF/{c:%Y_%m_%d}').select(['ET', 'PET'], [f'e{c:%m%d}', f'p{c:%m%d}']).toInt() for c in use])
        return {'starts': [c.isoformat() for c in use], 'data': read_grid(ee, im, MODIS, *pixels(), year == 2017, -1)}
    with cost(ee, f'mod16a2gf {year}'): return cached(f'mod16a2gf-{year}.json', get)

if __name__ == '__main__':
    ee = connect(); print('rain cells', cells(), 'modis pixels', pixels())
    jobs = [(rain_year, y) for y in YEARS] + [(green_year, y) for y in range(2000, 2026)] + [(water_year, y) for y in SEASONS]
    if len(sys.argv) > 1: jobs = [(rain_year, 1981), (green_year, 2000), (water_year, 2017)]
    def run(job):
        try: job[0](ee, job[1])
        except Exception as e: return f'{job[0].__name__} {job[1]}: {str(e)[:300]}'
    with ThreadPoolExecutor(3) as pool: print([r for r in pool.map(run, jobs) if r])
