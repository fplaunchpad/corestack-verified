"""CoRE Stack's own functions on the cases of shown.py, with the stand-ins of native/build/pipelines/B-scout/harness.py. No network: requests is a stand-in."""
import sys,os,logging,importlib,warnings,io,contextlib; warnings.filterwarnings('ignore')
R=os.environ['REPO']; S=os.path.dirname(os.path.abspath(__file__))+'/tmp/book/'; sys.path.insert(0,R+'/native/build/pipelines/B-scout')
import harness, pandas as pd
os.makedirs(S+'S/D',exist_ok=True); U,I,G=harness.load(S); harness.stub('environ'); T=importlib.import_module('dpr.gen_tehsil_report'); T.DATA_DIR_TEMP=S; G.DATA_DIR_TEMP=S; logging.disable(50); nan=float('nan'); n=0
def book(**sh):
    global n; n+=1
    with pd.ExcelWriter(S+f'S/D/d_b{n}.xlsx',engine='openpyxl') as w:
        for k,v in sh.items(): pd.DataFrame(v).to_excel(w,sheet_name=k,index=False)
    return 'S','D',f'b{n}'
yr=lambda i:f'{2017+i}-{2018+i}'
def water(rows): return [dict(UID=u,**{f'{c}_area_in_ha_{yr(i)}':y[j] for j,c in enumerate(('kharif','rabi','zaid','total')) for i,y in enumerate(ys)}) for u,ys in rows]
def dr(uids,Y): return [dict(UID=u,**{f'{c}_{2017+i}':0 for c in('Mild','Moderate','Severe') for i in range(Y)}) for u in uids]
print('311'); 
for c in(None,'Saline','Safe'):
    b=book(croppingIntensity_annual=[dict(UID='1_1',sum_area_in_ha=10)],soge_vector=[dict(UID='1_1',class_name=c)],hydrological_annual=[dict(UID='1_1',**{f'G_in_mm_{yr(i)}':v for i,v in enumerate((5,4,3,2,1))})]); r=T.get_agri_water_stress_data(*b); print('  ',c,r['mws_pattern'],r['total_area'],r['total_all_area'])
b=book(croppingIntensity_annual=[dict(UID='1_1',sum_area_in_ha=10)],soge_vector=[dict(UID='1_1',class_name_2025='Critical')],hydrological_annual=[dict(UID='1_1',**{f'G_in_mm_{yr(i)}':v for i,v in enumerate((5,4,3,2,1))})]); print('   Critical, with the column class_name_2025 that the sheet has',T.get_agri_water_stress_data(*b))
print('306 the latest year is all 0, the year before 50 of 1000 ha')
b=book(surfaceWaterBodies_annual=water([('1_1',[(50,20,5,50),(0,0,0,0)])]),croppingDrought_kharif=dr(['1_1'],2),mws_intersect_swb=[dict(UID='1_1')],croppingIntensity_annual=[dict(UID='1_1',area_in_ha=1000)])
with contextlib.redirect_stdout(io.StringIO()): r=G.get_surface_Water_bodies_data(*b,'1_1')
print('  ',r[0][:160],'|',r[4])
print('306 zaid of one watershed blank in one year, both at risk')
fall=lambda k,f:[(k*(9-i)*2,k*(9-i)//2,1,k*(9-i)*2) for i in range(6)]
a,c=fall(1,0),fall(3,0); a[0]=(18,1,nan,18)
b=book(surfaceWaterBodies_annual=water([('1_1',a),('1_2',c)]),croppingIntensity_annual=[dict(UID=u,sum_area_in_ha=10) for u in('1_1','1_2')]); r,t=T.get_agri_water_irrigation_data(*b); print('  ',r['mws_pattern'],{k:v[yr(0)] for k,v in t.items()},'over both watersheds rabi is',round(100*(a[0][1]+c[0][1])/(a[0][3]+c[0][3]),2))
print('307 changes 5, 5, 5, blank, 5, 5')
v=(5,5,5,nan,5,5); b=book(hydrological_annual=[dict(UID='1_1',**{f'DeltaG_in_mm_{yr(i)}':x for i,x in enumerate(v)},**{f'G_in_mm_{yr(i)}':x for i,x in enumerate(v)},**{f'{p}_in_mm_{yr(i)}':1 for p in('Precipitation','RunOff','ET') for i in range(6)})],croppingDrought_kharif=dr(['1_1'],6),hydrological_seasonal=[dict(UID='1_1',**{f'delta g_{s}_in_mm_{yr(i)}':1 for s in('kharif','rabi','zaid') for i in range(6)})])
r=G.get_water_balance_data(*b,'1_1'); print('  ',r[0],r[4],r[1][:150])
print('300 farmland 20 percent of the plains')
def land(desc,kh,non): 
    o=[dict(UID='1_1',area_in_ha=1000,plain_area_percent=50,ridge_area_percent=5,slopy_area_percent=20,valley_area_percent=5,hill_slope_area_percent=20,terrain_description=desc)]
    p=[dict(UID='1_1',area_in_ha=1000,forests_area_percent=0,shrub_scrubs_area_percent=0,barren_area_percent=0,single_kharif_area_percent=kh,single_non_kharif_area_percent=non,double_cropping_area_percent=0,triple_cropping_area_percent=0)]
    return 'checkdams' in G.get_terrain_data(*book(terrain=o,terrain_lulc_plain=p),'1_1')[0]
for d in('Mostly Plains','Mostly Hills and Valleys','Broad Sloppy and Hilly'): print('  ',d,'advice:',land(d,20,0))
print('   Mostly Plains, 10 percent kharif alone and 10 percent another single crop, advice:',land('Mostly Plains',10,10))
