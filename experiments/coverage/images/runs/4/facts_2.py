"""How many equal distances keep their order: the first class among the nearest, for lists of 3 to 60 centres and three patterns. A list with a distance of 1 at some places and 2 at the others; the class is the place in the list."""
from made import *
from earth import image
begin(); R = ee.Reducer; rows = {}
PATTERN = {'every second': lambda k, n: 1 if k % 2 else 2, 'two in the middle': lambda k, n: 1 if k in (n // 2, n // 2 + 1) else 2 + (k * 7) % 5, 'all but the first': lambda k, n: 2 if k == 0 else 1}
def first(ds):
    c = ee.Image(ee.Array([[float(d), k] for k, d in enumerate(ds)])); return c.arraySort(c.arraySlice(1, 0, 1)).arraySlice(0, 0, 1).arrayProject([1]).arrayFlatten([['distance', 'class']]).select(1)
N = range(3, 61)
for name, f in PATTERN.items():
    got = ask('equal distances, ' + name, lambda: ee.Image.cat([first([f(k, n) for k in range(n)]).rename(f'n{n}') for n in N]).reduceRegion(R.first(), ee.Geometry.Point([77.5, 13.5]), 1000))
    want = {n: min(range(n), key=lambda k: (f(k, n), k)) for n in N}; print(name, 'not the first for', [(n, want[n], got[f'n{n}']) for n in N if got[f'n{n}'] != want[n]])
print(total())
