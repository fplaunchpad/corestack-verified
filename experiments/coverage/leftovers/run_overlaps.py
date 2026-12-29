"""238, area of a site, and the areas of 294: native/overlaps beside CoRE Stack.
usage: . .tools/kept/scripts/places_env.sh; $PY experiments/coverage/leftovers/run_overlaps.py SCRATCH"""
from base import *
from decimal import Decimal
import geopandas as gpd, pandas as pd
from types import SimpleNamespace as NS
from shapely.geometry import Polygon, MultiPolygon, Point, box, mapping

UNIT = 10 ** 13                                  # units in a hundredth of a degree: 15 decimals of a degree
def corner(v):
    q = Decimal(repr(float(v))) * 10 ** 15; assert q == q.to_integral_value(), v; return int(q)
def parts(g):
    out = []
    for p in getattr(g, 'geoms', [g]):
        out.append('part')
        for r in (p.exterior, *p.interiors): out += ['ring', *(str(corner(c)) for xy in r.coords for c in xy[:2])]
    return ' '.join(out)
def areas(shapes, polygons=()):
    """For each shape its area in cm2, or the word of the refusal, and the area that it shares with each polygon that it meets."""
    f = TMP / 'overlaps'; f.write_text(f'shares steps {UNIT} ' + ' '.join(f'polygon {i + 1} ' + parts(g) for i, g in enumerate(polygons)) + ' ' + ' '.join('shape ' + parts(g) for g in shapes))
    out = [[None, {}] for _ in shapes]
    for l in run('overlaps_proof/run', f).splitlines():
        w = l.split(); assert w[0] != 'refused', l
        if w[1] == 'area': out[int(w[0]) - 1][0] = int(w[2])
        elif w[1] == 'refused': out[int(w[0]) - 1][0] = w[2]
        elif w[1] == 'key': out[int(w[0]) - 1][1][int(w[3 - 1])] = int(w[3])
    return out

rng = random.Random(238)
num = lambda v: round(v, 9)
def site(i):
    """A made-up site: a star without crossings around a point, sometimes with a hole, in two pieces, or very small."""
    x, y, w = rng.uniform(70, 95), rng.uniform(8, 36), rng.choice((.0002, .003, .02))
    n = rng.randint(3, 9); a = sorted(rng.uniform(0, 2 * math.pi) for _ in range(n))
    p = Polygon([(num(x + w * r * math.cos(t)), num(y + w * r * math.sin(t))) for t in a for r in [rng.uniform(.5, 1)]])
    if i % 5 == 1: p = Polygon([(num(x), num(y)), (num(x + w), num(y)), (num(x + w), num(y + w)), (num(x), num(y + w))], [[(num(x + w * u), num(y + w * v)) for u, v in ((.2, .2), (.7, .3), (.4, .8))]])
    if i % 5 == 2: p = MultiPolygon([box(num(x), num(y), num(x + w), num(y + w)), box(num(x + 2 * w), num(y), num(x + 3 * w), num(y + w / 3))])
    return p
def kml(g, name):
    ring = lambda r: '<LinearRing><coordinates>' + ' '.join(f'{x!r},{y!r},0' for x, y in r.coords) + '</coordinates></LinearRing>'
    one = lambda p: '<Polygon><outerBoundaryIs>' + ring(p.exterior) + '</outerBoundaryIs>' + ''.join('<innerBoundaryIs>' + ring(r) + '</innerBoundaryIs>' for r in p.interiors) + '</Polygon>'
    body = one(g) if g.geom_type == 'Polygon' else '<MultiGeometry>' + ''.join(map(one, g.geoms)) + '</MultiGeometry>'
    f = TMP / f'{name}.kml'; f.write_text(f'<?xml version="1.0"?><kml xmlns="http://www.opengis.net/kml/2.2"><Document><Folder><name>s</name><Placemark><name>{name}</name>{body}</Placemark></Folder></Document></kml>')
    return NS(file=str(f), name=name, kml_hash=name)
U = pull('computing/plantation/utils/plantation_utils.py', ['combine_kmls', 'convert_to_2d'], gpd=gpd, pd=pd, fiona=NS(drvsupport=NS(supported_drivers={})), Point=Point, Polygon=Polygon, MultiPolygon=MultiPolygon, LineString=None, MultiLineString=None, MultiPoint=None)
def code_ha(sites): return list(U['combine_kmls']([kml(g, f's{i}') for i, g in enumerate(sites)])['area_ha'])
project = lambda gs: list(gpd.GeoSeries(gs, crs=4326).to_crs(6933).area / 1e4)

print('238, sites as KML files through combine_kmls; relative differences')
def ground(lat):
    """Area of a small square degree at a latitude over that at the equator, on the ellipsoid."""
    e, f = 0.00669437999014, math.radians(lat); return math.cos(f) / (1 - e * math.sin(f) ** 2) ** 2
def compare_238(name, sites, code):
    """The program takes one area of a square degree for each strip of 0.01 degree. The second line takes that out, for sites in one strip."""
    got = areas(sites); a, b = Tally(f'   {name}'), Tally('      those in one strip, with the change of a square degree inside the strip taken out')
    for i, (s, g, c) in enumerate(zip(sites, got, code)):
        a.close(g[0] / 1e8 / c, 1, 1e-4, i); j = math.floor(s.bounds[1] * 100)
        if s.bounds[3] * 100 <= j + 1: b.close(g[0] / 1e8 / c * ground(s.centroid.y) / ground((j + .5) / 100), 1, 1e-5, i)
    a.say(); b.say()
sites = [q for q in (site(i) for i in range(400)) if q.is_valid and q.area > 0]
single, pieces = [q for q in sites if q.geom_type == 'Polygon'][:250], [q for q in sites if q.geom_type != 'Polygon'][:50]
compare_238(f'{len(single)} made-up sites', single, code_ha(single))
compare_238(f'{len(pieces)} made-up sites in two pieces, by the formula of the code alone (combine_kmls loses them, #330)', pieces, project(pieces))
def moved(g):
    c = list(g.exterior.coords)[:-1]; c[0] = (num(c[0][0] + 1e-5), c[0][1]); return Polygon(c, g.interiors)
t = Tally('   control: one corner of each moved by 0.00001 degree, about 1 m')
for g, c in zip(areas([moved(g) for g in single]), code_ha(single)): t.close(g[0] / 1e8 / c, 1, 1e-4)
t.say()
bodies = [g for g in gpd.read_file(BUILD / 'pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json').geometry]
sheds = gpd.read_file(shed_file())
compare_238('2,676 published water bodies of Chintamani in the place of sites', bodies, project(bodies))
compare_238('114 watersheds of Chintamani', list(sheds.geometry), project(sheds.geometry))
x, y, w = 78, 13.5, .002
odd = {'two corners exchanged': Polygon([(x, y), (x + w, y + w), (x + w, y), (x, y + w)]), 'two pieces that overlap by half': MultiPolygon([box(x, y, x + w, y + w), box(x + w / 2, y, num(x + 3 * w / 2), y + w)]),
       'a line there and back': Polygon([(x, y), (x + w, y), (x, y)]), 'a site at 61 degrees north': box(x, 61, x + w, 61 + w)}
for (k, g), a in zip(odd.items(), areas(list(odd.values()))): print('  ', k, '| code', round(project([g])[0], 4), 'ha | program', a[0] if isinstance(a[0], str) else a[0] / 1e8)
bad = NS(file=str(TMP / 'none.kml'), name='none', kml_hash='none'); print('   a file that is not there beside a good one: sites that come out', len(U['combine_kmls']([bad, kml(single[0], 'ok')])))
two = U['combine_kmls']([kml(pieces[0], 'two'), kml(single[0], 'ok')]); print('   a site in two pieces beside a good one: columns that come out', list(two.columns))

print('294, areas of forests, lakes and reservoirs inside a watershed; relative differences')
G = pull('dpr/gen_mws_report.py', ['filter_within_boundary', 'calculate_area', 'create_gdf'], gpd=gpd, pd=pd)
def code_areas(gdf, shed, **k):
    inside, _, _ = G['filter_within_boundary'](gdf, gpd.GeoDataFrame(dict(uid=['1']), geometry=[shed], crs=4326), shed)
    return {int(r['name']): r['area_sq_m'] for r in G['calculate_area'](inside, **k)}
def compare_294(name, cases):
    """Cases of a watershed and its polygons."""
    a, b, c, small = Tally(f'   {name}: code, EPSG:3857, times cos2 of the latitude'), Tally(f'   {name}: the same function with target_crs EPSG:6933'), Tally(f'   {name}: which polygons are met'), 0
    for shed, polys in cases:
        gdf = G['create_gdf']([dict(name=str(i + 1), geometry=g) for i, g in enumerate(polys)])
        own = areas([shed], polys)[0][1]; code = code_areas(gdf, shed) if len(gdf) else {}; flat = code_areas(gdf, shed, target_crs='EPSG:6933') if len(gdf) else {}
        tiny = {k for k in set(own) | set(code) if max(own.get(k, 0) / 1e4, code.get(k, 0)) < 1}; small += len(tiny)   # below 1 m2
        c.equal(set(own) - tiny, set(code) - tiny)
        for k in (set(own) & set(code)) - tiny: a.close(code[k] / (own[k] / 1e4) * math.cos(math.radians(polys[k - 1].centroid.y)) ** 2, 1, .01, k); b.close(flat[k] / (own[k] / 1e4), 1, 2e-4, k)
    a.say(); b.say(); c.say(); print('      left out, below 1 m2 on both sides:', small)
rng = random.Random(294); cases = []
for k in range(60):
    x, y, w = num(rng.uniform(74, 85)), num(rng.uniform(9, 30)), .05
    shed = Polygon([(x, y), (num(x + w), num(y + rng.uniform(-.01, .01))), (num(x + w * .9), num(y + w)), (x, num(y + w * rng.uniform(.7, 1)))])
    polys = []
    for _ in range(0 if k == 0 else rng.randint(1, 9)):
        u, v, s = num(x + rng.uniform(-.03, w)), num(y + rng.uniform(-.03, w)), rng.choice((.0005, .005, .03))
        polys.append(rng.choice((box(u, v, num(u + s), num(v + s)), Polygon([(u, v), (num(u + s), num(v + s / 3)), (num(u + s / 4), num(v + s))]))))
    if k % 6 == 1: polys += [polys[0], box(num(x - .02), num(y - .02), num(x - .01), num(y - .01)), box(num(x - .01), y, x, num(y + .01))]   # twice, outside, and along the border
    cases.append((shed, polys))
compare_294(f'{sum(len(p) for _, p in cases)} made-up polygons in {len(cases)} watersheds', cases)
B = gpd.GeoSeries(bodies, crs=4326); real = []
for g in list(sheds.geometry)[:40]: real.append((g, [b for b in B[B.intersects(box(*g.bounds))]]))
compare_294(f'{sum(len(p) for _, p in real)} pairs of 40 watersheds and the published water bodies in their rectangle', real)
