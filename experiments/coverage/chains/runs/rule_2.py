"""rule_2.md in exact Python, by its author: sections 2 to 6, each a whole chain. Slow, not verified, and it finds no misreading.
The steps are taken from the programs of the rules that are named. The author of a second program should not open it."""
import importlib.util, sys
from fractions import Fraction as Q
from pathlib import Path
from rule_1 import M, Refused, need, R, known, gone, clean
UP = Path(__file__).resolve().parents[2]
def other(path):
    sys.path.insert(0, str(UP / path.rsplit('/', 1)[0])); s = importlib.util.spec_from_file_location(path.replace('/', '_'), UP / path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); sys.path.pop(0); return m
places, shapes, sites, texts, zones, overlaps = (other(p) for p in ('places/runs/rule_1.py', 'shapes/runs/rule_1.py', 'sites/runs/rule_1.py', 'report_texts/runs/2/rule.py', 'zones/runs/rule.py', 'overlaps/runs/shared.py'))
DEG = 10**15; TOP = 10**17
whole = lambda v, a, b: isinstance(v, int) and a <= v <= b
corners = lambda o: [p for part in o for r in part for p in r]
def positions(ps): need(all(whole(x, -180 * DEG, 180 * DEG) and whole(y, -60 * DEG, 60 * DEG) for x, y in ps), 'Range')
def things(os): return sum(1 + sum(1 + len(r) for r in p) for o in os for p in o)
degrees = lambda o: [[[(Q(x, DEG), Q(y, DEG)) for x, y in r] for r in p] for p in o]
def ground(*os):
    """overlaps, section 3: exact area in cm2 of the points in all these outlines"""
    return sum((v for q, v in overlaps.atoms([degrees(o) for o in os]).items() if len(set(q) - {None}) == len(os)), Q(0))
def centre(o):
    """zones, section 4: the centre in 10^-9 degree, None without one"""
    c = zones.shape_centre(degrees(o)); return c and (R(c[0] * 10**9), R(c[1] * 10**9))
def scales(o):
    """zones, sections 4 and 2: centre, kx, ky"""
    ps = corners(o); c = centre(o)
    need(c and all(max(p[i] for p in ps) - min(p[i] for p in ps) <= 2 * DEG for i in (0, 1)), 'Centre'); return c, *zones.scale(Q(c[1], 10**9))
def merged(lines): return places.regions(lines)

def remain(outlines, stored, source, least):
    """341"""
    need(source in ('column', 'each', 'drawn') and whole(least, 0, TOP), 'Argument'); need(len(outlines) <= 10**6 and len(stored) == len(outlines) and things([o for o in outlines if o != M]) <= 10**8, 'Size')
    positions([p for o in outlines if o != M for p in corners(o)]); need(all(s == M or whole(s, 0, TOP) for s in stored), 'Range')
    drawn = [None if o == M else ground(o) for o in outlines]; some = any(s != M for d, s in zip(drawn, stored) if d); out = []
    for d, s in zip(drawn, stored):
        if not d: out.append((1 if d is None else 2, M)); continue
        a = d if source == 'drawn' or s == M and (source == 'each' or not some) else s
        out.append((3, M) if a == M else (4 if a <= least else 0, R(a)))
    return [i for i, (w, _) in enumerate(out, 1) if w == 0], out, drawn

def plan(sheds, settlements, wells, pick, among):
    """325"""
    need(pick in ('largest', 'first') and among in ('chosen', 'all'), 'Argument'); need(max(len(sheds), len(settlements), len(wells)) <= 10**7 and things([o for _, o in sheds]) <= 10**8, 'Size')
    need(all(whole(n, 1, 10**9) for n, _ in sheds), 'Range'); positions([p for _, o in sheds for p in corners(o)] + [p for p in settlements + wells if p != M])
    ask = lambda S, P: [(s, n) for s, n, *_ in places.of_features(S, [None if p == M else p for p in P], pick)]
    home = ask(sheds, settlements); chosen = sorted({n for s, n in home if s == 1}); mine = [(n, o) for n, o in sheds if n in chosen]
    at = lambda o: gone(5) if centre(o) is None else known(centre(o))
    return dict(settlements=home, chosen=[(n, at(merged(mine)[n])) for n in chosen], centre=at([p for _, o in mine for p in o]), wells=ask(mine if among == 'chosen' else sheds, wells))

def count(regions, works, start, end, unknown, shared, least):
    """289. works: (position or M, stamp or None, kind or None)"""
    need(all(whole(y, 1900, 2200) for y in (start, end)) and start <= end < start + 100 and unknown in (0, 1, 2) and shared in (0, 1) and whole(least, 0, 10**6), 'Argument')
    need(len(regions) <= 10**7 and len(works) <= 10**6 and things([o for _, o in regions]) <= 10**8 and all(len(t or '') <= 1000 for w in works for t in w[1:]), 'Size')
    need(all(whole(n, 1, 10**9) for n, _ in regions), 'Range'); positions([p for _, o in regions for p in corners(o)] + [w[0] for w in works if w[0] != M])
    S = dict(sorted(merged(regions).items())); table = {}; five = dict(undated=0, other=0, left=0, outside=0, counted=0); lost = 0
    for p, stamp, kind in works:
        lost += p == M; y, why = texts.year(stamp); g = texts.kind(kind); at = [] if p == M else [n for n, o in S.items() if places.holds(o, p)][:None if shared else 1]
        f = 'undated' if why else 'other' if not start <= y <= end else 'left' if g == 0 and unknown == 2 else 'outside' if not at else 'counted'; five[f] += 1
        for n in at if f == 'counted' else []: c = (n, y, 7 if g == 0 and unknown == 1 else g); table[c] = table.get(c, 0) + 1
    total = {n: sum(v for c, v in table.items() if c[0] == n) for n in S}
    return dict(table=table, total=[(n, t, int(t < least)) for n, t in total.items()], five=tuple(five.values()), lost=lost)

def stream(body, maps, grow, small, take):
    """334. maps: (x0, y0, dx, dy, rows)"""
    need(take in ('centre', 'touched') and whole(grow, 0, 10**6) and whole(small, 0, TOP), 'Argument')
    need(things([body]) <= 10**8 and sum(len(r) for m in maps for r in m[4]) <= 10**9 and all(len(r) == len(m[4][0]) for m in maps for r in m[4]), 'Size')
    positions(corners(body) + [m[:2] for m in maps]); need(all(whole(m[2], 1, DEG) and whole(m[3], 1, DEG) for m in maps) and all(v == M or whole(v, -DEG, DEG) for m in maps for r in m[4] for v in r), 'Range')
    c, kx, ky = scales(body); area = places.shared(body, body) * kx * ky / DEG**2 / 100
    f = shapes.largest(body, kx, ky, area, grow, small, take, [(*m[:4], [[None if v == M else v for v in r] for r in m[4]]) for m in maps])
    return dict(figures=[(M if v is None else v, a, b) for v, a, b in f], area=R(area), margin=grow if area < small else 0, centre=c, scales=(kx, ky), exact=area)

def waters(outline, lines, polygons):
    """294. lines: (name or None, [parts]), polygons: (name or None, outline)"""
    need(max(len(lines), len(polygons)) <= 10**6 and things([outline] + [o for _, o in polygons] + [[l] for _, l in lines]) <= 10**8 and all(len(n or '') <= 1000 for n, _ in lines + polygons), 'Size')
    positions(corners(outline) + [p for _, l in lines for s in l for p in s] + [p for _, o in polygons for p in corners(o)])
    c, kx, ky = scales(outline); L = []
    for _, l in lines: L.append(sum((sites.share(a, b, outline) * sites.root(Q(((b[0] - a[0]) * kx)**2 + ((b[1] - a[1]) * ky)**2, DEG**2) * 10**6) for s in l for a, b in zip(s, s[1:])), Q(0)))
    group, begin = texts.same([(n, None) for n, _ in lines])
    return dict(rivers=[(f, R(sum(l for l, h in zip(L, group) if h == g), 1000)) for g, f in enumerate(begin, 1)], areas=[R(ground(outline, o)) for _, o in polygons], centre=c, scales=(kx, ky), exact=L)
