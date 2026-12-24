"""Score the two well depth specifications against CoRE Stack's code before and after d339b68f.
Watersheds and aquifers are strips of unit height, so a small stand-in for GeoPandas gives exact areas."""
import ast, contextlib, io, json, random, subprocess, sys
from fractions import Fraction as F
import numpy as np, pandas as pd
repo, here = sys.argv[1:3]
class Strip:
    def __init__(s, a, b): s.a, s.b = a, max(a, b)
    area = property(lambda s: float(s.b-s.a)); is_empty = property(lambda s: s.b <= s.a)
    def intersection(s, o): return Strip(max(s.a, o.a), min(s.b, o.b))
class Index:
    def __init__(s, g): s.a = np.array([x.a for x in g]); s.b = np.array([x.b for x in g])
    def query(s, g, predicate):
        if isinstance(g, Strip): return np.flatnonzero((s.a <= g.b) & (s.b >= g.a))
        hits = [(i, j) for i, x in enumerate(g) for j in s.query(x, predicate)]
        return np.array([h[0] for h in hits]), np.array([h[1] for h in hits])
class Frame(pd.DataFrame):
    crs = 'made up'
    _constructor = property(lambda s: Frame)
    geometry = property(lambda s: s['geometry']); sindex = property(lambda s: Index(s['geometry']))
    def to_crs(s, _): return s.copy()
class shapely:
    area = staticmethod(lambda g: np.array([x.area for x in g]))
    intersection = staticmethod(lambda g, h: np.array([x.intersection(y) for x, y in zip(g, h)], dtype=object))
def load(rev):
    env = dict(np=np, pd=pd, json=json, shapely=shapely, validate_geometry=lambda g: g,
               get_watershed_areas_in_hectares=lambda g: g['geometry'].map(lambda x: x.area/1e4))
    for path in ('computing/misc/aquifer_vector_local.py', 'computing/mws/generate_hydrology_local.py'):
        code = subprocess.run(['git', '-C', repo, 'show', f'{rev}:{path}'], capture_output=True, text=True, check=True).stdout
        for n in ast.parse(code).body:
            const = isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', '') in ('YIELD_VALUE_MAP', 'PRINCIPAL_AQUIFERS', 'PRINCIPAL_AQUIFER_PERCENT_COLUMNS', 'CACHE_UID_COLUMN', 'MIN_KNOWN_YIELD_SHARE')
            func = isinstance(n, ast.FunctionDef) and n.name in ('_safe_string', '_safe_int', '_normalize_principal_name', '_map_yield_value', '_build_empty_aquifer_properties', '_build_aquifer_properties', '_prepare_aquifers_for_intersection', '_compute_aquifer_properties_for_watersheds', 'compute_watershed_specific_yield', '_add_annual_well_depth', '_add_annual_net_columns')
            if const or func: n.decorator_list = []; exec(compile(ast.Module([n], []), path, 'exec'), env)
    return env
rng = random.Random(3); YIELD = {'Upto 2%': '2/100', 'Upto 3%': '3/100', '8 - 18%': '18/100', '-': '-', '': '-', 'Not Explored': '-'}
sheds, aquifers, lines, share = [], [], [], []
for i in range(1500):
    at, x, pieces, known = 1000*i, 0, [], 0
    g = rng.randint(-400, 400)
    while x < 100 and len(pieces) < 5 and rng.random() < .9:
        w = rng.randint(1, 100-x)
        if rng.random() < .75:
            t = rng.choice(list(YIELD)); pieces.append(f'{w}/1:{YIELD[t]}'); known += w*(YIELD[t] != '-')
            aquifers.append(dict(yeild__=t, Principal_='Basalt', geometry=Strip(at+x, at+x+w), Age='', Lithology_=None, Major_Aq_1='', Major_Aqui='', Recommende=None, zone_m=''))
        x += w
    sheds.append(dict(uid=str(i), geometry=Strip(at, at+100), y=json.dumps({'DeltaG': g}))); lines.append(' '.join(['100/1', f'{g}/1', *pieces])); share.append(known/100)
def code(rev):
    with contextlib.redirect_stdout(io.StringIO()):
        d = load(rev)['_add_annual_well_depth'](Frame(sheds), ['y'], None, aquifers_gdf=Frame(aquifers))
    return [json.loads(v)['WellDepth'] for v in d['y']]
open(f'{here}/score.txt', 'w').write('\n'.join(lines)+'\n')
def spec(d):
    out = subprocess.run([f'{here}/{d}/.lake/build/bin/welldepth', f'{here}/score.txt'], capture_output=True, text=True, check=True).stdout.splitlines()
    return [None if v == '-' else float(F(v)) for v in out]
same = lambda a, b: a is b or (a is not None and b is not None and abs(a-b) <= 1e-9*max(1, abs(a)))
groups = {'all known': lambda s: s == 1, 'half or more known': lambda s: .5 <= s < 1, 'less than half known': lambda s: 0 < s < .5, 'none known': lambda s: s == 0}
specs = {d: spec(d) for d in ('with', 'without')}
print('the two specs differ on', sum(not same(a, b) for a, b in zip(*specs.values())), 'of', len(sheds))
for rev, name in (('d339b68f^', 'before'), ('d339b68f', 'after')):
    c = code(rev)
    for d, v in specs.items():
        print(name, d, {k: f'{sum(not same(a, b) for a, b, s in zip(c, v, share) if f(s))} of {sum(map(f, share))}' for k, f in groups.items()})
