"""Daily rain of each watershed from GSMaP (JAXA/GPM_L3/GSMaP/v6/operational), the source of computing/mws.

A day runs from 00:00 to 24:00 UTC. The watershed's value is the mean over the 0.1 degree cells,
weighted by the part inside. Also returns how many hourly images each day has."""
import datetime, sys
from concurrent.futures import ThreadPoolExecutor
from common import *
FIRST, DAYS, STEP = datetime.date(2017, 6, 26), (datetime.date(2026, 7, 1) - datetime.date(2017, 6, 26)).days, 28
if __name__ == '__main__':
    ee = connect()
    hourly = ee.ImageCollection('JAXA/GPM_L3/GSMaP/v6/operational').select('hourlyPrecipRate')
    zones = ee.FeatureCollection([ee.Feature(ee.Geometry(f['geometry'], None, False), {'uid': f['properties']['uid']}) for f in FEATURES])
    def fetch(lo):
        n = min(STEP, DAYS - lo)
        def get():
            start = ee.Date(FIRST.isoformat()).advance(lo, 'day')
            days = [hourly.filterDate(start.advance(k, 'day'), start.advance(k + 1, 'day')) for k in range(n)]
            image = ee.Image.cat([d.sum().rename(f'd{k:02d}') for k, d in enumerate(days)])
            got = image.setDefaultProjection('EPSG:4326', [0.1, 0, -180, 0, -0.1, 90]).reduceRegions(zones, ee.Reducer.mean(), 11132)
            keys = ['uid'] + [f'd{k:02d}' for k in range(n)]
            return ee.Dictionary({'hours': [d.size() for d in days],
                'rows': got.reduceColumns(ee.Reducer.toList(n + 1), keys).get('list')}).getInfo()
        with cost(ee, f'rain {lo}'): return cached(f'rain-{lo:04d}.json', get)
    todo = range(0, DAYS, STEP)
    if len(sys.argv) > 1: todo = todo[:int(sys.argv[1])]
    for lo in todo: fetch(lo) if len(todo) < 3 else None
    if len(todo) >= 3:
        with ThreadPoolExecutor(3) as pool: list(pool.map(fetch, todo))
