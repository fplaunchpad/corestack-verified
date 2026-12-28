import pathlib; HERE=pathlib.Path(__file__).resolve().parent; ROOT=HERE.parents[3]
exec(open(HERE/'geom.py').read().split("b=gpd.read_file")[0])
import logging,pyogrio,tempfile; from pathlib import Path
n=['resolve_indexed_path','read_vector_in_bounds','_padded_bounds','_load_reference','_nearest_match','add_waterbody_type_flag','add_on_drainage_flag','_require_file','INDEXED_SUFFIXES']
t=pull('computing/surface_water_bodies/swb3_local.py',n,Path=Path,gpd=gpd,pd=pd,pyogrio=pyogrio,logger=logging.getLogger(),PAN_INDIA_RIVER_PATH='',PAN_INDIA_CANAL_PATH='',PAN_INDIA_DRAINAGE_LINES_GPKG_PATH='',DEFAULT_WATERBODY_TYPE_BUFFER_M=500)
D=tempfile.mkdtemp()
def ln(y,x0=77.,x1=77.02): return LineString([(x0,y),(x1,y)])
kx,ky=k(13.001)
def run(rivers,canals,bodies=None,buffer=500):
    p=D+'/r.gpkg';q=D+'/c.gpkg'
    for f,rows,c in ((p,rivers,['rivname','objectid','ripcode']),(q,canals,['canname','cancode','prjname'])):
        Path(f).unlink(missing_ok=True)
        if rows is not None: gpd.GeoDataFrame([dict(zip(c,r[:3])) for r in rows],columns=c,geometry=[r[3] for r in rows],crs=4326).astype({x:object for x in c}).to_file(f,engine='pyogrio')
    g=gpd.GeoDataFrame({'UID':['b']},geometry=[box(77.01,13,77.011,13.001)],crs=4326) if bodies is None else bodies
    r=t['add_waterbody_type_flag'](g,p,q,buffer); return r.drop(columns='geometry').to_dict('records')
far=lambda m:13.001+m/ky
print('named at 100',run([('Pennar',1,'R1',ln(far(100)))],[('C','c1','p',ln(far(50)))])[0])
print('nearest river has only ripcode, canal at 300',run([(None,None,'R9',ln(far(100)))],[('C','c1','p',ln(far(300)))])[0])
print('nearest without name, named at 200',run([(None,None,'R9',ln(far(100))),('Pennar',1,'R1',ln(far(200)))],[('C','c1','p',ln(far(300)))])[0])
print('only code in river layer, no canal near',run([(None,None,'R9',ln(far(100)))],[('C','c1','p',ln(13.2))])[0]['waterbody_type'])
for m in (499.5,499.75,499.9,500.1,500.25,501): print(m,run([('P',1,'R1',ln(far(m)))],[('C','c1','p',ln(13.2))])[0]['waterbody_type'],end='; ')
print()
print('no river file, canal far',run(None,[('C','c1','p',ln(13.2))])[0]); print('neither',run(None,None)[0])
# project-wide use: bodies in one UTM zone
for lon in (77.,72.,90.):
    b2=gpd.GeoDataFrame({'UID':['a','b']},geometry=[box(77.01,13,77.011,13.001),box(lon,13,lon+.001,13.001)],crs=4326); e=b2.estimate_utm_crs(); ln2=gpd.GeoSeries([LineString([(lon,far(495)),(lon+.001,far(495))]),b2.geometry[1]],crs=4326).to_crs(e); print(lon,e.to_epsg(),'495 m becomes',ln2.iloc[0].distance(ln2.iloc[1]))
# drainage: touch, hole
hole=Polygon(box(77,13,77.003,13.003).exterior.coords,[box(77.001,13.001,77.002,13.002).exterior.coords])
q=D+'/d.gpkg'; 
gg=gpd.GeoDataFrame({'n':['touch corner','line in hole','cross','away']},geometry=[box(77.01,13,77.011,13.001),hole,box(77.02,13,77.021,13.001),box(77.03,13,77.031,13.001)],crs=4326)
gpd.GeoDataFrame({'i':[1,2,3]},geometry=[LineString([(77.011,13.001),(77.012,13.002)]),LineString([(77.0012,13.0015),(77.0018,13.0015)]),LineString([(77.019,13.0005),(77.022,13.0005)])],crs=4326).to_file(q)
print(t['add_on_drainage_flag'](gg,q)[['n','on_drainage_line']].values.tolist())
w=pull('computing/zoi_layers/zoi.py',['_resolve_zoi_time_window'],datetime=__import__('datetime').datetime)['_resolve_zoi_time_window']
for a in (dict(start_year=2017,end_year=2024),dict(start_date='2017-07-01',end_date='2017-07-01'),dict(start_date='2018-06-30',end_date='2018-07-01'),dict(start_date='2017-7-1',end_date='2018-6-30'),dict(start_date='2020-01-01',end_year=2018),dict(start_date='2019-07-01',end_date='2020-06-30',start_year=2015,end_year=2016),dict(start_year=2017),dict(start_year=2018,end_year=2017),dict(start_year=0,end_year=0),dict(start_date='2019-02-29',end_date='2020-06-30')):
    try: print(a,w(**a))
    except Exception as e: print(a,type(e).__name__,e)
