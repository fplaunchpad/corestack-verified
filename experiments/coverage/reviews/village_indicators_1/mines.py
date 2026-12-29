"""CoRE Stack's own join of mines to watersheds (computing/misc/mining_data_local_compute.py) on the real watersheds of Chintamani and made-up mines of 10 ha on their borders."""
import os
import ast, geopandas as gpd, numpy as np
B = os.environ['REPO']+'/.tools/core-stack-backend/computing/misc/'; P = os.environ['REPO']+'/native/build/pipelines/'
def own(file, name):
    t = ast.parse(open(B + file).read()); f = next(n for n in t.body if isinstance(n, ast.FunctionDef) and n.name == name); g = {'gpd': gpd}; exec(compile(ast.Module([f], []), file, 'exec'), g); return g[name]
join = own('mining_data_local_compute.py', '_compute_mining_data_for_watersheds')
m = gpd.read_file(P + 'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json')[['uid', 'geometry']].to_crs(32643); m.geometry = m.geometry.make_valid(); m = m.reset_index(drop=True)
mines = []
for i in range(len(m)):
    for j in range(i + 1, len(m)):
        x = m.geometry[i].intersection(m.geometry[j]) if m.geometry[i].intersects(m.geometry[j]) else None
        if x is not None and x.length > 500: mines.append(x.centroid if False else x.interpolate(.5, normalized=True) if x.geom_type == 'LineString' else x.representative_point())
g = gpd.GeoDataFrame({'n': range(len(mines))}, geometry=[p.buffer(178.4) for p in mines], crs=m.crs); j = join(m, g); at = dict(zip(j.n, j.uid)); lost = wrong = 0; none = set()
for n, c in zip(g.n, g.geometry):
    part = m.geometry.intersection(c).area / c.area; hit = part[part > .1]; lost += len(hit) - (at[n] in set(m.uid[hit.index])); wrong += m.uid[part.idxmax()] != at[n]
print('mines', len(g), 'lines that the join gives', len(j), '; watersheds with at least a tenth of a mine that get no line for it', lost, '; mines that are given to a watershed with the smaller part', wrong)
