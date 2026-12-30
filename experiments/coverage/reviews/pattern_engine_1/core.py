import ast, json, subprocess, logging, pandas as pd, pymannkendall as mk
import pathlib; CODE=pathlib.Path(__file__).resolve().parents[4]/'.tools/core-stack-backend'; show=lambda f: subprocess.run(['git','-C',str(CODE),'show','800ff992:'+f],capture_output=True,text=True,check=True).stdout
J=json.loads(show('dpr/utils/block_patterns.json')); src=show('dpr/gen_tehsil_report.py'); fn=[n for n in ast.parse(src).body if isinstance(n,ast.FunctionDef) and n.name=='get_pattern_intensity'][0]; book={}
g=dict(pd=pd,mk=mk,json=json,logger=logging.getLogger('x'),DATA_DIR_TEMP='',load_block_patterns=lambda:J,read_sheet=lambda f,s:book[s].copy()); exec(ast.get_source_segment(src,fn),g); eng=g['get_pattern_intensity']
nan=float('nan'); K=[c for c in J['Socio-economic'][1]['values'][0]['column'][1:]]
def base(ids=('a','b')):
    n=len(ids); D=pd.DataFrame; book.clear(); Y=range(2017,2022); yr=lambda b,v:{f'{b}{y}':[v]*n for y in Y}
    book.update(croppingIntensity_annual=D({'UID':ids}),soge_vector=D({'UID':ids,'class_name':['Safe']*n}),hydrological_annual=D({'UID':ids,**{f'G_in_mm_{y}':[-y]*n for y in Y}}),croppingDrought_kharif=D({'UID':ids,**yr('Moderate_in_weeks_',0),**yr('Severe_in_weeks_',0),**yr('drysp_unit_4_weeks_',0)}),surfaceWaterBodies_annual=D({'UID':ids,**{f'total_area_in_ha_{y}':[3000.-y]*n for y in Y},**{f'rabi_area_in_ha_{y}':[3000.-y]*n for y in Y}}),
     change_detection_degradation=D({'UID':ids,'farm_to_barren_area_in_ha':[0]*n,'farm_to_scrub_land_area_in_ha':[0]*n}),change_detection_cropintensity=D({'UID':ids,'total_change_crop_intensity_area_in_ha':[0]*n}),change_detection_deforestation=D({'UID':ids,'total_deforestation_area_in_ha':[0]*n}),mining=D({'UID':[]}),
     mws_intersect_villages=D({'MWS UID':ids,'Village IDs':['[1]']*n}),social_economic_indicator=D({'village_id':[1,2],'SC_percent':[0,0],'ST_percent':[0,0],'total_population':[5,5]}),nrega_annual=D({'mws_id':ids,**{f'{k}{y}':[50.]*n for k in K for y in (2017,2018)}}))
def go(t):
    r=eng('S','D','b'); print(t,'->',r['mws_active_patterns'],r['active_patterns'],r['village_active_patterns'])
if __name__=='__main__':
    base(); go('nothing')
    base(); d=book['nrega_annual']; d.loc[0,[c for c in d if c!='mws_id']]=nan; go('works of a all blank')
    base(); book['soge_vector'].loc[0,'class_name']='Saline'; go('class Saline')
    base(); book['soge_vector'].loc[0,'class_name']='safe '; go('class "safe "')
    base(); book['change_detection_deforestation']=pd.DataFrame({'UID':['z'],'total_deforestation_area_in_ha':[60]}); go('trees lost in a watershed that is not in the sheet of cropping intensity')
    base(); book['social_economic_indicator']=pd.DataFrame({'village_id':[1,1],'SC_percent':[20,0],'ST_percent':[40,0],'total_population':[5,5]}); go('two lines for village 1 that differ, first high')
    base(); book['mws_intersect_villages']['Village IDs']=['[0]','[0]']; book['social_economic_indicator']=pd.DataFrame({'village_id':[0],'SC_percent':[20],'ST_percent':[40],'total_population':[5]}); go('village 0')
    base(); book['change_detection_deforestation']=pd.DataFrame({'UID':['a','a'],'total_deforestation_area_in_ha':[60,0]}); go('two lines for a that differ')
    from fractions import Fraction as Q; import random; R=random.Random(1); n=0; ex=[]
    base()
    for _ in range(400000):
        k=R.choice((5,6,7)); w=[R.randint(1,300) for _ in range(k)]; r=[R.randint(0,x) for x in w[:-1]]; last=(Q(3*k,10)-sum(Q(a,b) for a,b in zip(r,w)))
        if 0<=last<=1 and last.denominator<=5000:
            w[-1]=last.denominator; r.append(last.numerator); f=[a/b*100 for a,b in zip(r,w)]; n+=1
            if sum(f)/k<30 and k==5: ex.append((r,w))
    print('means of shares that are exactly 30 percent:',n,'and below it in the code',len(ex),ex[:2])
    ex=[e for e in ex if list(e[1])==sorted(e[1],reverse=True) and len(set(e[1]))==5] or ex
    s=book['surfaceWaterBodies_annual']
    for i,y in enumerate(range(2017,2022)): s[f'total_area_in_ha_{y}']=[ex[0][1][i]]*2; s[f'rabi_area_in_ha_{y}']=[ex[0][0][i]]*2
    print(ex[0]); go('share exactly 30')
    base(); s=book['hydrological_annual']; book['soge_vector'].loc[0,'class_name']='Critical'; book['hydrological_annual']=s[['UID']+[f'G_in_mm_{y}' for y in (2021,2020,2019,2018,2017)]]; go('Critical, falling, the years stand in the sheet from the last to the first'); 
    base(); book['soge_vector'].loc[0,'class_name']='Critical'; go('Critical, falling, years in order')
