"""The repaired outlines beside the library that the code calls: buffer(0) and make_valid, on made-up outlines with small whole corners that are not valid."""
import sys, collections; sys.path.insert(0, sys.argv[1]); import own, shapely
from shapely.geometry import Polygon, MultiPolygon
from shapely.ops import polygonize
n = collections.Counter(); show = {}
def made(g, kind):
    try: return shapely.make_valid(g)
    except shapely.errors.GEOSException: n[kind, 'make_valid ends with an error'] += 1; return None
def area(es): return float(sum(a[0] * b[1] - b[0] * a[1] for a, b in es)) / 2
for l in open(sys.argv[2]):
    try: fill, os = own.read(l)
    except Exception: continue
    for o in os:
        if not o or any(not p or any(len(r) < 3 for r in p) for p in o) or max(abs(v) for p in o for r in p for c in r for v in c) > 10**6: continue
        g = [Polygon(p[0], p[1:]) for p in o]; g = g[0] if len(g) == 1 else MultiPolygon(g); kind = 'one ring' if len(o) == 1 == len(o[0]) else 'one part with holes' if len(o) == 1 else 'several parts'
        if g.is_valid: n[kind, 'valid'] += 1; continue
        n[kind, 'not valid'] += 1; b = g.buffer(0); m = made(g, kind); sides = [own.edges(o, k) for k in range(3)]
        for name, h in (('buffer(0)', b), ('make_valid', m)):
            for k in range(3):
                if h is not None and abs(h.area - area(sides[k])) > 1e-6 * max(1, h.area): n[kind, f'{name}: another area than fill {k}'] += 1; (k == 2 and name[0] == 'b') and show.__setitem__(str(o), (h.area, [area(s) for s in sides]))
        if b.is_empty != (not sides[2]): n[kind, 'buffer(0) empty, or side without edges, but not both'] += 1
for k, v in sorted(n.items()): print(v, *k)
for k, v in show.items(): print(k, v)
