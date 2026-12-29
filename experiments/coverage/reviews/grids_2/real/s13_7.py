"""Item 7: greenness of cropped land by month, and the mean without some months. Published series, 14 days apart; each date of each watershed is one value."""
from common13 import *
import collections, datetime
for kind in ('crop', 'tree'):
    K = layer(f'B/ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_{kind}.json'); rows = []
    for f in K:
        rows.append({d: float(v) for d, v in f['properties'].items() if d[:2] == '20' and v not in (None, '', 'None')})
    dates = sorted({d for r in rows for d in r}); print(kind, len(K), 'watersheds', len(dates), 'dates', dates[0], dates[-1])
    m = collections.defaultdict(list)
    for r in rows:
        for d, v in r.items(): m[int(d[5:7])].append(v)
    print(' by month', {k: round(sum(m[k]) / len(m[k]), 3) for k in sorted(m)})
    def mean(skip):
        """July to June, each watershed and year alone through section 8 of the program, then the plain mean."""
        qs, out = [], []
        for r in rows:
            for y in range(2017, 2025):
                a, b = (datetime.date(y, 7, 1).toordinal() - 730_000, datetime.date(y + 1, 6, 30).toordinal() - 730_000)
                ds = [(datetime.date.fromisoformat(d).toordinal() - 730_000, None if int(d[5:7]) in skip else round(v * 10_000), None) for d, v in r.items() if f'{y}-07' <= d < f'{y + 1}-07']
                if ds: qs.append(M.green('with', a, b, [], ds))
        for a in ask(*qs):
            assert a[0] == 0; 
            if a[-3 - 1] == 1 and a[-2] > 0: out.append(a[-3] / 10_000)
        return sum(out) / len(out), len(out)
    base, n = mean(()); print(' yearly mean', round(base, 4), n)
    for name, s in (('without July, August', (7, 8)), ('without August to November', (8, 9, 10, 11)), ('without July', (7,)), ('without June to September', (6, 7, 8, 9)), ('without July to September', (7, 8, 9))):
        print(' ', name, f'{mean(s)[0] - base:+.4f}')
