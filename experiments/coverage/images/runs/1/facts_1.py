"""Facts on the reducers of Earth Engine: few values, masked ones, ties, empty collections, the end of a window, 32 or 64 bits."""
import ee
from earth import ask, begin, image, images, look, total, DAY
begin(); R = ee.Reducer; N = None
few = {'one': [5], 'two': [1, 2], 'four': [1, 2, 4, 10], 'three': [10, 1, 4], 'gap': [5, N, 8], 'none': [N, N]}
named = {}
for k, v in few.items():
    c = images(v)
    for r in ('median', 'mean', 'sum', 'count', 'max', 'mode'): named[f'{k}_{r}'] = c.reduce(getattr(R, r)())
ask('few values', lambda: look(named))
ties = {'a': [1, 2], 'b': [2, 1], 'c': [3, 1, 3, 1], 'd': [1, 3, 3, 1], 'e': [7, 2, 2, 7, 5], 'f': [5, 3, 4], 'g': [4, 5, 3], 'h': [8, 0, 8, 0, 0, 8], 'i': [6, 6, 1, 1, 4, 4, 4], 'j': [N, 6, 1]}
ask('mode with ties', lambda: look({k: images(v, kind='byte').reduce(R.mode()) for k, v in ties.items()}))
P = {'20': range(1, 21), '10': range(1, 11), '2': [1, 2], '1': [7], '21': range(1, 22), '100': range(1, 101), 'uneven': [2, 3, 5, 9, 17, 33, 65], 'gap': [N, 3, N, 9], 'none': [N]}
ask('percentiles', lambda: look({f'n{k}_p{p}': images(list(v)).reduce(R.percentile([p])) for k, v in P.items() for p in (0, 50, 95, 100)}))
t0 = 1656633600000  # 1 July 2022, 0:00 UTC
at = images([0, 1, 2, 3, 4, 5], [t0 - 1, t0, t0 + 1, t0 + 16 * DAY - 1, t0 + 16 * DAY, t0 + 16 * DAY + 1])
def names(c): return c.toList(20).map(lambda i: ee.Image(i).get('system:time_start')).map(lambda t: ee.Number(t).subtract(t0))
d = ee.Date('2022-07-01')
ask('ends of a window', lambda: ee.Dictionary({'16 days': names(at.filterDate(d, d.advance(16, 'day'))), 'texts': names(at.filterDate('2022-07-01', '2022-07-17')), 'same day twice': names(images([1, 2], [t0, t0]).filterDate(d, d.advance(1, 'day'))),
    'month after 31 Jan': ee.Date('2023-01-31').advance(1, 'month').format('YYYY-MM-dd HH:mm'), 'month after 1 Jan': ee.Date('2023-01-01').advance(1, 'month').format('YYYY-MM-dd HH:mm'), 'fromYMD': ee.Date.fromYMD(2022, 7, 1).millis(), 'text': d.millis(), 'India': ee.Date('2022-07-01', 'Asia/Kolkata').millis(),
    'image with offset': ee.Date('2022-07-01T00:00:00+05:30').millis(), '45 days': d.advance(45, 'day').millis().subtract(d.millis()), 'start and end': names(ee.ImageCollection([image(1, t0 - DAY).set('system:time_end', t0 + DAY)]).filterDate(d, d.advance(1, 'day')))}))
c = images([1, 2], [t0, t0 + DAY]); none = c.filterDate('2001-01-01', '2002-01-01')
ask('empty collections, bands', lambda: ee.Dictionary({k: f().bandNames() for k, f in {'mean': none.mean, 'sum': none.sum, 'median': none.median, 'max': none.max, 'mode': none.mode, 'count': none.count, 'new': ee.ImageCollection([]).mean, 'with empty': none.merge(ee.ImageCollection([image(None)])).median}.items()}))
ask('empty collection, sum toFloat select', lambda: none.sum().select('x').toFloat().bandNames())
big = 16777216
ask('bits', lambda: look({'sum float': images([big, 1, 1], kind='float').sum(), 'mean float': images([big, 1, 1], kind='float').mean(), 'sum of tenths': images([.1] * 10, kind='float').sum(), 'sum byte': images([200, 200], kind='byte').sum(), 'sum int16': images([32000] * 3, kind='int16').sum(), 'median float': images([.1, .2], kind='float').median(), 'mean float2': images([.1, .2], kind='float').mean()}))
ask('types', lambda: ee.Dictionary({k: i.bandTypes().get(i.bandNames().get(0)) for k, i in {'sum float': images([1], kind='float').sum(), 'mean float': images([1], kind='float').mean(), 'median float': images([1], kind='float').median(), 'sum byte': images([1], kind='byte').sum(), 'mean byte': images([1], kind='byte').mean(), 'mode byte': images([1], kind='byte').reduce(R.mode()), 'median byte': images([1], kind='byte').median(), 'max byte': images([1], kind='byte').max(), 'percentile float': images([1], kind='float').reduce(R.percentile([95]))}.items()}))
print('requests', total())
