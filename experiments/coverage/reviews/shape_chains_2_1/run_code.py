"""CoRE Stack's two functions at 800ff992, taken by name out of the file, on small cases of section 4."""
import ast, subprocess, sys, io, re, logging, types
from datetime import datetime
import pandas as pd, geopandas as gpd
from shapely.geometry import Point
src=subprocess.run(['git','-C','/Users/kc/corestack-verified/.tools/core-stack-backend','show','800ff992:stats_generator/utils.py'],capture_output=True,text=True).stdout
want={'create_excel_for_nrega_assets','create_excel_village_nrega_assets','fetch_village_asset_count'}
t=ast.parse(src); t.body=[n for n in t.body if isinstance(n,ast.FunctionDef) and n.name in want]
class KEY(dict):
    def __missing__(self,k): return k
g=dict(pd=pd,gpd=gpd,Point=Point,datetime=datetime,logger=logging.getLogger('x'),EXCEL_SHEET_BY_KEY=KEY()); logging.disable(50)
exec(compile(t,'utils','exec'),g)
def box(w,s,e,n): return {'type':'Polygon','coordinates':[[(w,s),(e,s),(e,n),(w,n),(w,s)]]}
def feat(geo,**p): return {'type':'Feature','geometry':geo,'properties':p}
def pt(p): return None if p is None else {'type':'Point','coordinates':p}
def show(df):
    out={}
    for r in df.to_dict('records'):
        k=r.get('mws_id',(r.get('vill_id'),r.get('vill_name'))); out.setdefault(k,{}).update({c:v for c,v in r.items() if '_count_' in c and v})
    return out
def run(regs,works,years=(2019,2021)):
    w=[feat(pt(p),creation_t=s,WorkCatego=k) for p,s,k in works]
    b=io.BytesIO(); res=[]
    try:
        with pd.ExcelWriter(b,engine='openpyxl') as wr:
            pd.DataFrame([1]).to_excel(wr,sheet_name='z'); r=g['create_excel_for_nrega_assets']({'features':w},{'features':[feat(o,uid=n) for n,o in regs]},'',wr,*years)
        s=pd.read_excel(b,sheet_name=None); res.append(show(s['nrega_annual']) if 'nrega_annual' in s else 'no sheet')
    except Exception as e: res.append(f'{type(e).__name__}: {e}')
    class L:
        def village_gdf(self): return gpd.GeoDataFrame.from_features([feat(o,vill_ID=n,vill_name=f'v{n}') for n,o in regs],crs='EPSG:4326')
        def fetch(self,*a): return {'features':w}
    b=io.BytesIO()
    try:
        with pd.ExcelWriter(b,engine='openpyxl') as wr: g['fetch_village_asset_count']('s','d','b',wr,'',*years,layer_source=L())
        res.append(show(pd.read_excel(b)))
    except Exception as e: res.append(f'{type(e).__name__}: {e}')
    return res
A,B=(1,box(0,0,10,10)),(2,box(10,0,20,10)); T='05-07-2019 12:00:00'
for name,regs,works in [
 ('inside, first year',[A,B],[((5,5),T,'Plantation')]),
 ('on a side',[A,B],[((10,5),T,'Plantation')]),
 ('last year',[A],[((5,5),'2021-07-05 12:00:00','Plantation')]),
 ('no clock',[A],[((5,5),'2019-07-05','Plantation')]),
 ('kind 2, one blank',[A],[((5,5),T,'Agri Impact - HH, Community')]),
 ('kind 2, two blanks',[A],[((5,5),T,'Agri Impact - HH,  Community')]),
 ('kind 0',[A],[((5,5),T,'Un Identified')]),
 ('no stamp',[A],[((5,5),T,'Plantation'),((5,5),None,'Plantation')]),
 ('no stamp, outside',[A],[((5,5),T,'Plantation'),((50,5),None,'Plantation')]),
 ('no kind',[A],[((5,5),T,None)]),
 ('no position',[A],[((5,5),T,'Plantation'),(None,T,'Plantation')]),
 ('two regions',[A,(2,box(0,0,8,8))],[((5,5),T,'Plantation')]),
 ('one number in two equal lines',[A,A],[((5,5),T,'Plantation')]),
 ('one number in two lines apart',[A,(1,box(20,0,30,10))],[((5,5),T,'Plantation'),((25,5),T,'Plantation')]),
 ('two digits 69',[A],[((5,5),'05-07-69 12:00:00','Plantation')]),
 ('blank stamp',[A],[((5,5),T,'Plantation'),((5,5),'','Plantation')]),
 ('T without Z',[A],[((5,5),'2019-07-05T12:00:00','Plantation')]),
 ('no work in region 2',[A,B],[((5,5),T,'Plantation')]),
]: print(name,'|| watersheds',*run(regs,works)[:1],'|| villages',run(regs,works)[1])
