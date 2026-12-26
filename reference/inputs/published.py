"""The published water balance and drought layers of Chintamani, from the public GeoServer."""
import datetime as dt, sys, time, urllib.request
import numpy as np
from common import *
SERVER = 'https://geoserver.core-stack.org:8443/geoserver'
LAYERS = {'dgf': ('mws_layers', 'deltaG_fortnight_chik_ballapur_chintamani'),
          'dga': ('mws_layers', 'deltaG_well_depth_chik_ballapur_chintamani'),
          'drought': ('drought', 'chik_ballapur_chintamani_drought')}
def layer(name):
    space, title = LAYERS[name]
    def get():
        time.sleep(2)
        url = f'{SERVER}/{space}/ows?service=WFS&version=1.0.0&request=GetFeature&typeName={space}%3A{title}&outputFormat=application%2Fjson'
        return json.load(urllib.request.urlopen(url, timeout=240))
    rows = {f['properties']['uid']: f['properties'] for f in cached(f'{name}.json', get)['features']}
    assert sorted(rows) == UIDS
    return [rows[u] for u in UIDS]
FIELDS = ['Precipitation', 'RunOff', 'ET', 'DeltaG', 'G']
def balance(rows, scale=FIELDS):
    columns = sorted(k for k in rows[0] if k.startswith('20'))
    got = [[json.loads(r[c]) for c in columns] for r in rows]
    holes = sum(v.get(f) is None for r in got for v in r for f in scale)
    return columns, np.array([[[round(v[f] * (1e6 if f == 'WellDepth' else 1000)) for f in scale] for v in r] for r in got]), holes
if __name__ == '__main__':
    columns, v, holes = balance(layer('dgf')); starts = [dt.date.fromisoformat(c) for c in columns]
    assert holes == 0
    assert all((b - a).days == 14 for a, b in zip(starts, starts[1:]))
    axes = ['watershed', 'fortnight', 'rain, runoff, evapotranspiration, change of storage, running total']
    save('published_fortnight', v, 'um', axes, f'{len(columns)} periods of 14 days, the first from {columns[0]}, the last from {columns[-1]}. Can be negative.')
    save('et_fortnight', v[:, :, 2], 'um', ['watershed', 'fortnight'], 'the third column of published_fortnight')
    columns, v, holes = balance(layer('dga'), FIELDS + ['WellDepth']); assert holes == 0
    save('published_year', v, 'um', ['watershed', 'year', axes[2] + ', change of well depth'], f'years {columns[0]} to {columns[-1]}. Can be negative.')
    save('specific_yield', [round(float(r['weighted_avg_yeild']) * 1e4) for r in layer('dga')], 'hundredths of a percent', ['watershed'], 'weighted_avg_yeild')
    rows = layer('drought'); years = sorted(int(k[-4:]) for k in rows[0] if k.startswith('drought_labels_')); print('drought years', years)
    def number(name, unit): return [[-1 if r[f'{name}_{y}'] is None else round(float(r[f'{name}_{y}']) * unit) for r in rows] for y in years]
    labels = [[json.loads(r[f'drought_labels_{y}'] or '[]') for r in rows] for y in years]; most = max(len(l) for q in labels for l in q)
    print('labels a year', sorted({len(l) for q in labels for l in q}))
    save('published_labels', [[l + [-1] * (most - len(l)) for l in q] for q in labels], 'class 0 to 3', ['season', 'watershed', 'week from the published onset'], f'seasons {years[0]} to {years[-1]}; -1 after the last week')
    day = lambda s: -1 if s is None else dt.date(*map(int, s.split('-'))).timetuple().tm_yday
    save('published_onset', [[day(r[f'monsoon_onset_{y}']) for r in rows] for y in years], 'day of the year', ['season', 'watershed'])
    save('published_sown', number('percent_of_area_cropped_kharif', 100), 'hundredths of a percent', ['season', 'watershed'])
    save('published_dry_weeks', np.stack([number('total_dryspell_weeks', 1), number('dryspell_length', 1)], 1), 'weeks', ['season', 'weeks in dry spells, longest', 'watershed'])
    import weeks as W
    def share(r, y, w):
        d = W.start(y, w); v = r.get(f'monthly_rainfall_deviation_{y}-{d.month}-{d.day}'); return -1 if v is None else round(v * 100) + 10000
    save('published_window_rain', [[[share(r, y, w) for r in rows] for w in W.STARTS] for y in years], 'hundredths of a percent',
         ['season', 'window of four weeks from week 19 to 40', 'watershed'], 'rain as a share of the normal, 100% plus the published deviation; -1 before the onset')
