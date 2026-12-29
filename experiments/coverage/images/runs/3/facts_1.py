"""Which weight a pixel has that an outline cuts, and which pixels a count takes. Made-up outlines on a made-up grid."""
from region import *
begin(); R = ee.Reducer; one = ee.Image.constant(1).rename('v')
both = R.sum().combine(R.count(), sharedInputs=True)
F = [k / 1024 for k in (0.25, 0.5, 1, 1.5, 2, 2.5, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 100, 101, 102, 103, 104, 105, 106, 107, 108, 255, 256, 257, 258, 259, 260, 340, 341, 342, 500, 508, 510, 511, 511.9, 512, 512.1, 513, 514, 516, 600, 700, 800, 900, 1000, 1010, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024)]
def show(title, rows, exact):
    print(title); [print(f'  {e:.6f}  sum {r.get("sum")}  *255 {None if r.get("sum") is None else round(r["sum"] * 255, 4)}  count {r.get("count")}') for e, r in zip(exact, rows)]
show('one pixel, part from the west', table('cut from the west', lambda: regions(one, [box(10, 10, 10 + f, 11) for f in F], both)), F)
show('one pixel, part from the east', table('cut from the east', lambda: regions(one, [box(11 - f, 10, 11, 11) for f in F], both)), F)
show('one pixel, part from the north', table('cut from the north', lambda: regions(one, [box(10, 10, 11, 10 + f) for f in F], both)), F)
