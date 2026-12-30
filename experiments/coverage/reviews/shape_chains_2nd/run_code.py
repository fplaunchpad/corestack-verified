import ast,subprocess,sys,signal
signal.alarm(120)
import numpy as np,pandas as pd,geopandas as gpd,shapely
from shapely.geometry import Point,Polygon,MultiPolygon,box
from types import SimpleNamespace as NS
R='/Users/kc/corestack-verified/.tools/core-stack-backend'
def load(f,names,env):
    src=subprocess.check_output(['git','-C',R,'show','800ff992:'+f],text=True)
    for n in ast.parse(src).body:
        if getattr(n,'name',None) in names:
            exec(compile(ast.Module([n],[]),f,'exec'),env)
    return env
class L:
    def info(*a,**k):pass
E=dict(np=np,pd=pd,gpd=gpd,MIN_WATERSHED_AREA_HA=400.0)
load('computing/local_compute_helper.py',['validate_geometry','get_watershed_areas_in_hectares','filter_large_watersheds'],E)
def big(polys,stored=None):
    d={'uid':list(range(1,len(polys)+1))}
    if stored is not None:d['area_in_ha']=stored
    g=E['validate_geometry'](gpd.GeoDataFrame(d,geometry=polys,crs=4326))
    r=E['filter_large_watersheds'](g);return list(zip(r.uid,r.area if False else r['area']))
u=0.03339604927709
L_=box(78,13.5,78.0334,13.51);T=box(78,13.5,78.0668,13.51);sm=box(78,13.5,78.01,13.51)
print('2.2',big([L_,T,T],[401,400,None]),'none stored',big([sm,T]))
print('2.3',big([None,Polygon(),T],[900,900,None]))
f8=Polygon([(78,13.5),(78.02,13.51),(78.02,13.5),(78,13.51)])
g=E['validate_geometry'](gpd.GeoDataFrame({'uid':[1]},geometry=[f8],crs=4326));print('2.6',g.to_crs(6933).area.iloc[0]*1e4,'full',11977464660)
print('2.7',big([MultiPolygon([T,T])]))
print('text areas',big([T,T,T],['450','n/a','inf']))
line=Polygon([(78,13.5),(78.1,13.5),(78.05,13.5)])
print('no-area w/ stored',big([line,T],[900,None]))
D=dict(np=np,pd=pd,gpd=gpd,Point=Point,logger=L)
objs={}
class Q(list):
    def exclude(s,**k):return s
def model(k):
    return NS(objects=NS(filter=lambda plan_id:Q(objs[k])))
D.update(ODK_well=model('w'),ODK_waterbody=model('w'),to_utf8=str)
load('dpr/gen_dpr.py',['get_mws_uid_for_settlement_gdf','get_all_wells_with_mws','get_all_waterbodies_with_mws'],D)
load('dpr/get_dpr_sectionwise_data.py',['get_section_b_data','get_mws_table_data'],D)
D['get_settlement_coordinates_for_plan']=lambda i:objs['s']
plan=NS(id=1,village_name='v',gram_panchayat='g',tehsil_soi=NS(tehsil_name='t'),district_soi=NS(district_name='d'),state_soi=NS(state_name='s'))
def village(ws,ss,wells):
    fc={'features':[{'type':'Feature','properties':{'uid':u},'geometry':shapely.geometry.mapping(p)} for u,p in ws]}
    objs['s']=[(f's{i}',y,x) for i,(x,y) in enumerate(ss)]
    objs['w']=[NS(longitude=x,latitude=y) for x,y in wells]
    try:d,sm_,gdf=D['get_section_b_data'](plan,0,fc)
    except Exception as e:return 'STOP '+repr(e)[:120]
    un=sorted({i['mws_id'] for i in sm_})
    try:w=[a[1] for a in D['get_all_wells_with_mws'](plan,un,gdf)]
    except Exception as e:w='STOP '+repr(e)[:100]
    return [(i['settlement'],i['mws_id']) for i in sm_],d['village_coordinates'],D['get_mws_table_data'](un,gdf),w
W=[('1',box(0,0,10,10)),('2',box(10,0,20,10)),('3',box(20,0,30,10))]
print('3.1',village(W,[(5,5),(25,5),(50,50)],[(15,5),(5,5),(25,1)]))
print('no position',village(W,[(5,5),(None,None)],[]))
print('nan position',village(W,[(5,5),(float('nan'),float('nan'))],[]))
print('well no pos',village(W,[(5,5)],[(None,None)]))
print('3.2',village(W,[(10,5),(30,5)],[(10,5),(30,5),(0,5)]))
print('3.4',village([('1',W[0][1]),('4',box(5,0,11,10))],[(1,5),(10.5,5)],[]))
print('3.4b both first',village([('1',W[0][1]),('4',box(5,0,11,10))],[(1,5),(7,5)],[(7,5)]))
print('3.6',village([('7',Polygon([(40,0),(42,0),(40,0),(40,0)])),('1',W[0][1])],[(41,0),(5,5)],[(41,0)]))
print('3.7',village([('1',W[0][1]),('1',box(20,0,30,20))],[(5,5)],[]))
print('order',village([('10_2',W[0][1]),('100_1',W[1][1])],[(5,5),(15,5)],[]))
print('two lines, other between',village([('1',box(0,0,2,2)),('2',W[0][1]),('1',box(4,4,6,6))],[(5,5)],[]))
print('eight as a chosen',village([('1',Polygon([(0,0),(10,10),(10,0),(0,10)]))],[(8,5)],[(8,5)]))
print('eight with neighbour',village([('1',Polygon([(0,0),(10,10),(10,0),(0,10)])),('2',box(10,0,20,10))],[(8,5),(15,5)],[(8,5)]))
print('hole sticking out etc',village([('1',Polygon(box(0,0,10,10).exterior,[box(2,2,4,4).exterior]))],[(3,3),(5,5),(2,3)],[]))
