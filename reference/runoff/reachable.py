"""Water pixels and rain windows as the Earth Engine loop builds them.

Usage: python reachable.py BACKEND_GIT KEY.json WORKDIR. Reads only."""
import ast, json, sys
import ee, source
from compare import inputs, on_earth_engine
repo, key = sys.argv[1:3]
ex = source.gee_expressions(repo); gee = source.gee_local(ex); chain = source.chain_local(ex)

far = edge = 0
for c in inputs(20000):
    if c[1] > 52.5 and c[0] >= c[3]/5:
        changed = gee(*c) != gee(*c[:4], 1.0)
        far += changed and c[0] >= 0.2*c[3]; edge += changed and c[0] < 0.2*c[3]
print('S3 matters above the average threshold:', far, '; only by rounding at the threshold itself:', edge)

w = chain(3, 0, 0.03)
cases = [(P, P5, *w) for P, P5 in ((40, 40), (50, 50), (51, 51), (52, 52), (55, 55), (55, 63), (60, 60), (63, 63), (64, 64), (100, 100), (20, 60), (150, 200))]
got, _ = on_earth_engine(key, ex, cases, [(3, 0, .03)])
print('Water, antecedent at least the rain of the day. Rain, antecedent, Earth Engine runoff in mm')
for c, v in zip(cases, got): print('  %5.0f %5.0f %10.1f' % (c[0], c[1], v))

tree = ast.parse(source.text(repo, 'computing/mws/run_off.py'))
names = [n.value for m in ('computing/mws/run_off.py', 'utilities/constants.py') for a in ast.walk(ast.parse(source.text(repo, m)))
         if isinstance(a, ast.Assign) and getattr(a.targets[0], 'id', '') == 'JAXA_PPT' for n in [a.value]]
path = names[0]; base = ee.Date('2020-08-15'); i = 0
day = lambda k: base.advance(-i-k, 'day').format('YYYY-MM-dd')
col = ee.ImageCollection(path); fmt = lambda c: ee.List(c.aggregate_array('system:time_start').map(lambda t: ee.Date(t).format('YYYY-MM-dd'))).distinct()
ante = col.filter(ee.Filter.date(day(4), day(0))); total = col.filter(ee.Filter.date(day(1), day(0)))
print('Dates', ee.Dictionary({'antecedent': fmt(ante), 'day': fmt(total)}).getInfo())

bad = [(P/2, Q/2) for P in range(0, 801) for Q in range(P, 1601) if gee(P/2, Q/2, *w) != 0]
print('Water, all rain up to 400 mm with antecedent from that rain to 800 mm, half-millimetre steps: nonzero runoff in', len(bad), 'cases')
crop = chain(3, 4, 0.03)
from compare import definition
print('Cropland on group C, slope 0.03. Rain today, rain on the previous 5 days (all on the day before)')
rows = [(20, 0), (50, 0), (80, 0), (100, 0), (50, 45), (80, 60), (100, 60)]
want = definition([(float(P), float(B), *crop) for P, B in rows], sys.argv[3])
sim = [(float(P), float(P+B), *crop) for P, B in rows]
got, _ = on_earth_engine(key, ex, sim, [(3, 4, .03)])
for (P, B), a, b in zip(rows, want, got): print(f'  {P:4} {B:4}  definition {a:6.1f}  Earth Engine {b:6.1f}  ({(b-a)/a if a else 0:+.0%})')
