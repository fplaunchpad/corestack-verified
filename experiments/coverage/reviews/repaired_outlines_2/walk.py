"""The edges of the program, walked on as README.md says, and the rings given to the library as polygons."""
import sys, random
sys.path.insert(0, sys.argv[1]); import own
from shapely.geometry import Polygon
from shapely.validation import explain_validity
def rings(es, pick):
    left = list(es); out = []
    while left:
        e = left.pop(0); r = [e[0]]; at = e[1]
        while at != r[0]:
            r.append(at); i = pick([i for i, f in enumerate(left) if f[0] == at]); at = left.pop(i)[1]
        out.append(r)
    return out
def rect(a, b, c, d): return [(a, b), (c, b), (c, d), (a, d)]
for name, o in (('two parts at a corner', [[rect(0, 0, 1, 1)], [rect(1, 1, 2, 2)]]), ('a square with a hole', [[rect(0, 0, 9, 9), rect(2, 2, 4, 4)]]), ('two squares apart', [[rect(0, 0, 1, 1)], [rect(3, 3, 4, 4)]])):
    es = own.edges(o, 0)
    for how, pick in (('first', lambda l: l[0]), ('last', lambda l: l[-1])):
        rs = rings(es, pick); f = [[(float(x), float(y)) for x, y in r] for r in rs]
        print(name, how, [len(r) for r in rs], 'each ring:', [explain_validity(Polygon(r)) for r in f], '| all in one part:', explain_validity(Polygon(f[0], f[1:])), Polygon(f[0], f[1:]).area)
