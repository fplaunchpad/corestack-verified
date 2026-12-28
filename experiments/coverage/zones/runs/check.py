import pathlib; HERE=pathlib.Path(__file__).resolve().parent; ROOT=HERE.parents[3]
exec(open(HERE/'geom.py').read().split("print('valid")[0])
import rule,random
def parts(g): return [[list(r.coords)[:-1] for r in [p.exterior,*p.interiors]] for p in (g.geoms if g.geom_type=='MultiPolygon' else [g])]
z_=C(m); mx=0
for g,x,y in zip(m.geometry,z_.centroid_lon,z_.centroid_lat):
    c=rule.shape_centre(parts(g)); mx=max(mx,abs(float(c[0])-x),abs(float(c[1])-y))
print('watershed centres, largest difference in degrees',mx)
mx=ma=0; bad=0; E=b.to_crs(AREA).geometry.area.to_numpy()/1e4
for g,e in zip(b.geometry,E):
    c=rule.shape_centre(parts(g)); q=g.centroid; mx=max(mx,abs(float(c[0])-q.x),abs(float(c[1])-q.y)); ar=rule.shape_area(parts(g))/1e8; ma=max(ma,abs(ar/e-1))
print('body centres',mx,'area relative to EPSG:6933',ma)
# published water body of the pixels: centre and area of regions
Z=np.load(ROOT/'native/build/zones/maps.npz'); 
R=z['build_zoi_rings'](b); n=0; e=0
for a_,r_,za in zip(b.area_ored,R.zoi,R.zoi_area):
    q=rule.radius(rule.stored(repr(a_)),'second'); e=max(e,abs(q/1000-r_)); n+=abs(rule.zone_area(q)/100-za)>.0001
print('radius: largest difference m',e,'zone areas that differ in the second decimal',n,len(b))
# membership of points: rule against UTM ring and against geodesic
rng=random.Random(3); dis=t2=0
for _ in range(3000):
    i=rng.randrange(len(b)); q=b.geometry.iloc[i].centroid; r_=R.zoi.iloc[i]; an=rng.uniform(0,360); dd=r_*rng.uniform(.9,1.1); lo,la,_=G.fwd(q.x,q.y,an,dd)
    rr=rule.radius(rule.stored(repr(float(b.area_ored.iloc[i]))),'second'); inn=rule.in_zone((lo,la),(rule.nano(rule.fr(q.x)),rule.nano(rule.fr(q.y))),rr)
    if inn!=(dd<=r_): dis+=1; t2=max(t2,abs(dd-r_))
print('points that differ from geodesic',dis,'farthest from the border m',t2)
# touching and distance against shapely, small whole coordinates
def rp():
    x,y=rng.randrange(8),rng.randrange(8); return box(x,y,x+rng.randrange(1,5),y+rng.randrange(1,5))
bad=0
for _ in range(3000):
    g=rp() if rng.random()<.5 else Polygon([(rng.randrange(9),rng.randrange(9)) for _ in range(5)])
    if not g.is_valid or g.area==0: continue
    if rng.random()<.3 and g.buffer(-1).area>0 and g.buffer(-1).geom_type=='Polygon' and g.equals(g.envelope) : g=Polygon(g.exterior.coords,[g.buffer(-1,join_style=2).exterior.coords] if g.buffer(-1,join_style=2).area>0 else [])
    l=LineString([(rng.randrange(9),rng.randrange(9)) for _ in range(3)])
    rule_scale=rule.scale; rule.scale=lambda lat:(1000,1000)
    v=rule.dist2_line(parts(g),[list(l.coords)],(rule.F(0),rule.F(0))); rule.scale=rule_scale
    if (v==0)!=g.intersects(l) or abs(float(v)**.5/1000-g.distance(l))>1e-9: bad+=1
print('touch and distance against shapely, wrong',bad)
# haversine on a sphere against the ellipsoid
h=pull('utilities/gee_utils.py',['get_distance_between_two_lan_long'],np=np)['get_distance_between_two_lan_long']
for lat in (8,13.5,28,37):
    o=[]
    for t in range(0,360,15):
        lo,la,_=G.fwd(77,lat,t,1500); o.append(float(h(77,lat,lo,la))-1500)
    print('sphere, 1500 m at',lat,'%.2f %.2f'%(min(o),max(o)))
