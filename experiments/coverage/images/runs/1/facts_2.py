"""Facts on many values: when do the median, the percentile and the most frequent value stop to be exact, and which rule holds before that."""
import ee
from earth import ask, begin, look, total
from facts_rank import rank
begin(); R = ee.Reducer
value = lambda k: (k * 7919) % 100003 / 97          # irregular, all different up to 100,003
def far(n): return ee.List.sequence(1, n).map(lambda k: ee.Number(k).multiply(7919).mod(100003).divide(97))
NS = list(range(1, 65)) + [100, 101, 128, 199, 200, 255, 256, 257, 500, 511, 512, 513, 1000, 1023, 1024, 1025, 1026, 1500, 2000, 2047, 2048, 2049, 3000, 4096, 4097, 5000, 9125]
got = ask('many values, list', lambda: ee.List([far(n).reduce(R.median().combine(R.percentile([5, 90, 95]), None, True)) for n in NS]))
if isinstance(got, list):
    for n, g in zip(NS, got):
        v = [value(k) for k in range(1, n + 1)]; want = {'median': rank(v, 50), 'p5': rank(v, 5), 'p90': rank(v, 90), 'p95': rank(v, 95)}
        off = {k: round(g[k] - want[k], 4) for k in want if abs(g[k] - want[k]) > 1e-9}
        if off: print(n, 'differs', off, 'exact', {k: round(want[k], 3) for k in off})
CS = [100, 255, 256, 257, 1000, 1024, 1025, 2000]
def of(n): return ee.ImageCollection.fromImages(far(n).map(lambda x: ee.Image.constant(ee.Number(x)).toDouble().rename('x')))
got = ask('many values, images', lambda: look({f'{r}_{n}': of(n).reduce(R.median() if r == 'median' else R.percentile([95])) for n in CS for r in ('median', 'p95')}))
if isinstance(got, dict):
    for k, g in got.items(): r, n = k.split('_'); w = rank([value(i) for i in range(1, int(n) + 1)], 50 if r == 'median' else 95); print(k, g, 'exact', w, 'difference', g - w)
print('requests', total())
