import pathlib; HERE=pathlib.Path(__file__).resolve().parent; ROOT=HERE.parents[3]
exec(open(HERE/'geom.py').read().split("print('valid")[0])
o=b.max_stream_order; q=b.max_catchment_area
print('order impossible for catchment',(q.round(2)<(2.0**(o-1))*0.09).sum(),'order>=5 and <1 ha',((o>=5)&(q<1)).sum(), (o>=5).sum()); print(q[(o>=5)&(q<1)].describe())
print(b.loc[(o==6)&(q<0.1),['UID','area_ored','max_stream_order','max_catchment_area']].head(4))
# catchment smaller than the body itself
print('catchment < body',(q<b.area_ored*.9).sum())
# scores
yrs=["17-18","18-19","19-20","20-21","21-22","22-23","23-24"]; more=yrs+["24-25","25-26"]
def score(r,y=yrs):
    for p in ('krz','kr','k'):
        v=[r[f'{p}_{t}'] for t in y]; i=int(np.argmax(v))
        if v[i]>0: return p,v[i],y[i]
    return 'k',v[0],y[0]
s=[score(r) for _,r in b.iterrows()]; import collections
print('group',collections.Counter(x[0] for x in s)); 
top=max(x[1] for x in s); T=[x for x in s if x[1]>=top-1e-9]; print('top',top,len(T),collections.Counter((x[0],x[2]) for x in T))
print('zero in all 7 years',sum(x[1]==0 for x in s))
# the wettest by area*krz agreement
s2=[score(r,more) for _,r in b.iterrows()]; print('year differs with nine years',sum(x[2]!=y[2] for x,y in zip(s,s2)))
# a body with little zaid water in one year against much kharif+rabi in another
n=0
for (_,r),x in zip(b.iterrows(),s):
    if x[0]=='krz':
        kk=r['k_'+x[2]]; kb=max(r['k_'+t] for t in yrs); n+=kk<kb/2
print('zaid year has less than half the kharif share of the best',n)
# farthest vertex, first part against all
def far(g,first):
    ps=list(g.geoms) if g.geom_type=='MultiPolygon' else [g]
    x,y=g.centroid.coords[0]; kx,ky=k(y); best=(0,None)
    for p in ps[:1] if first else ps:
        for v in p.exterior.coords:
            d=math.hypot((v[0]-x)*kx,(v[1]-y)*ky)
            if d>best[0]: best=(d,v)
    return best
d=[(far(g,True)[0],far(g,False)[0]) for g in b.geometry]; d=np.array(d); w=d[:,1]>d[:,0]+1e-6; print('first part misses the farthest',w.sum(),'of multi',(b.geom_type=='MultiPolygon').sum(),'largest miss m',(d[:,1]-d[:,0]).max(), 'ratio',(d[w,0]/d[w,1]).min())
# degrees versus metres for the farthest
print('farthest: median, max',np.median(d[:,1]),d[:,1].max())
# project functions: edges
for name,g in (('zero area',Polygon([(77,13),(77.001,13),(77,13)])),('line',LineString([(77,13),(77.001,13)])),('bow tie',Polygon([(77,13),(77.001,13.001),(77.001,13),(77,13.001)])),('uneven bow',Polygon([(77,13),(77.002,13.001),(77.002,13),(77,13.0005)]))):
    t=gpd.GeoDataFrame({'area_ored':[None],'UID':['1']},geometry=[g],crs=4326); r=z['build_zoi_rings'](t); print(name,r.zoi.tolist(),r.zoi_area.tolist(),r.geometry.centroid.iloc[0].wkt,g.centroid.wkt)
for v in ('N/A','0.5','0',-1,None,'nan','1,2','inf',0,1e-9):
    t=gpd.GeoDataFrame({'area_ored':pd.Series([v],dtype=object),'UID':['1']},geometry=[box(77,13,77.001,13.001)],crs=4326)
    try: r=z['build_zoi_rings'](t); print(repr(v),r.zoi.tolist(),r.zoi_area.tolist())
    except Exception as e: print(repr(v),repr(e)[:150])
try: z['build_zoi_rings'](gpd.GeoDataFrame({'area_ored':[1.]},geometry=[Polygon()],crs=4326)); 
except Exception as e: print('only an empty shape:',type(e).__name__,e)
# clip: body that only touches the tehsil
import os,logging,tempfile
cl=pull('computing/surface_water_bodies/clip_swb_local.py',['_clip_gdf'],os=os,gpd=gpd,logger=logging.getLogger(),BaseGeometry=object)['_clip_gdf']
p=tempfile.mkdtemp()+'/x.gpkg'
gpd.GeoDataFrame({'UID':['touch','corner','in'],'area_ored':[10.,10.,1.]},geometry=[box(76.99,13.0,77.0,13.001),box(76.999,12.999,77,13),box(77.001,13.001,77.002,13.002)],crs=4326).to_file(p)
r=cl(p,box(77,13,77.01,13.01)); print(r.geom_type.tolist(),z['build_zoi_rings'](r)[['UID','zoi','zoi_area']])
