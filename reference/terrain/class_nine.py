"""CoRE Stack's own function on neighbouring watersheds of Chintamani, merged as in terrain_raster.py, at published pixels of class 9. Reads only."""
import json, os, pathlib, sys, types, collections
import numpy as np
R=pathlib.Path(__file__).resolve().parents[2]; B=R/'native/build'; sys.path.insert(0,str(R/'reference/inputs')); sys.path.insert(0,str(R/'.tools/core-stack-backend'))
sys.dont_write_bytecode=True
u=types.ModuleType('utilities'); k=types.ModuleType('utilities.constants'); k.FABDEM='projects/sat-io/open-datasets/FABDEM'; sys.modules.update({'utilities':u,'utilities.constants':k})
import importlib.util
s=importlib.util.spec_from_file_location('tu',R/'.tools/core-stack-backend/computing/terrain_descriptor/terrain_utils.py'); tu=importlib.util.module_from_spec(s); s.loader.exec_module(tu)
import common; ee=common.connect(); ee=ee or __import__('ee')
from shapely.geometry import shape, box
c=json.load(open(B/'terrain/coarse.json')); raw=np.fromfile(B/'terrain/coarse.bin',np.uint8); P={}
for w in c['windows']:
    v=raw[w['at']:w['at']+len(w['ground'])*w['width']].reshape(-1,w['width'])
    for r,q in np.argwhere(v==9): P[int(r+w['row']),int(q+w['col'])]=9
F=json.load(open(B/'india/watersheds.json'))['features']; G=[shape(f['geometry']) for f in F]
cell=lambda r,q: box(c['x']+q*c['dx'],c['y']-(r+1)*c['dy'],c['x']+(q+1)*c['dx'],c['y']-r*c['dy'])
groups=collections.defaultdict(list)
for r,q in P: groups[tuple(i for i,g in enumerate(G) if g.intersects(cell(r,q)))].append((r,q))
print(len(P),'pixels in',len(groups),'groups'); t=[c['dx'],0,c['x'],0,-c['dy'],c['y']]
for g,px in sorted(groups.items(),key=lambda x:-len(x[1]))[:int(sys.argv[1])]:
    pts=ee.FeatureCollection([ee.Feature(ee.Geometry.Point([c['x']+(q+.5)*c['dx'],c['y']-(r+.5)*c['dy']]),{'n':n}) for n,(r,q) in enumerate(px)])
    fs=[ee.Feature(ee.Geometry(F[i]['geometry'],None,False)) for i in g]
    one=[tu.generate_terrain_classified_raster(f) for f in fs]
    col=ee.ImageCollection(one); im=col.mosaic().rename('mosaic').toFloat()
    im=im.addBands(col.reduce(ee.Reducer.lastNonNull()).rename('last').toFloat())
    for i,o in zip(g,one): im=im.addBands(o.rename(f'w{i}').toFloat()).addBands(o.mask().rename(f'm{i}').toFloat())
    out=im.unmask(-1).reduceRegions(pts,ee.Reducer.first(),crs='EPSG:4326',crsTransform=t).getInfo()['features']
    print('group',g,len(px))
    for f in out: print('   ',{a:round(b,3) for a,b in sorted(f['properties'].items()) if a!='n'})
