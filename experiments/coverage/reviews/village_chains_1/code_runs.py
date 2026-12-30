"""The functions of CoRE Stack that rule_1.md cites, cut out of their files at 800ff992 and run on small tables."""
import ast,sys,logging,pathlib
import pandas as pd, numpy as np
C=pathlib.Path(__file__).parent/'csb'; nan=float('nan')
def take(f,names,**g):
    s=(C/f).read_text(); t=ast.parse(s); d=dict(pd=pd,np=np,logger=logging.getLogger('x'),**g)
    for n in t.body:
        if isinstance(n,(ast.FunctionDef,ast.Assign)) and (getattr(n,'name',None) in names or isinstance(n,ast.Assign) and any(getattr(x,'id',None) in names for x in n.targets)): exec(compile(ast.Module([n],[]),f,'exec'),d)
    return d
V=take('gen_village_report.py',['_cluster_to_color','_cluster_label','_safe_cluster','_build_raw_params','_format_raw_param','get_irrigation_Infra','get_all_villages_irrigation_infra','_color_to_score','SECTION_RAW_PARAMS','get_education_institutions','get_ecological_climate_resiliance','get_all_villages_ecological_climate_resiliance','get_all_villages_irrigation_infrastructure','get_health_and_wash'],DATA_DIR_TEMP='')
print([k for k in V if k.startswith('get')])
fac=lambda **k: pd.DataFrame([dict(village_id='1',**k)])
S=dict(school_primary_distance_in_km=.5,school_upper_primary_distance_in_km=1.2,school_secondary_distance_in_km=nan,school_higher_secondary_distance_in_km=3.,college_distance_in_km=9.,universities_distance_in_km=9.)
print('schools .5 1.2 blank; 3:',V['get_education_institutions']('s','d','b','1',fac(**S)))
S['school_higher_secondary_distance_in_km']=S['college_distance_in_km']=S['universities_distance_in_km']=nan;S['school_secondary_distance_in_km']=1.
print('no higher:',V['get_education_institutions']('s','d','b','1',fac(**S)))
A=pd.DataFrame([dict(village_id='1',agriculture_organic_farming_cat_value=.5,agriculture_organic_farming_cat_cluster='LOW',agriculture_irrigation_watershed_cat_value=nan,agriculture_irrigation_watershed_cat_cluster=nan)])
N=pd.DataFrame([dict(vill_id='1',vill_name='a',Plantations_count_2020=400,Plantations_count_2021=nan)])
r=V['get_ecological_climate_resiliance']('s','d','b','1',A.copy(),N.copy()); print('works 400, blank, organic .5: total',r['data'][2],r['data'][3],'score',r['composite_score'])
A2=A.copy();A2['agriculture_organic_farming_cat_value']=nan
r=V['get_ecological_climate_resiliance']('s','d','b','1',A2,N.fillna(0)); print('organic blank: score',r.get('composite_score'))
r=V['get_ecological_climate_resiliance']('s','d','b','1',A.copy(),pd.DataFrame(columns=['vill_id'])); print('no layer of works: total',r['data'][2],r['data'][3],'score',r['composite_score'])
print('map, no name and blank index',V['get_all_villages_irrigation_infra']('s','d','b',A.copy()));r=V['get_irrigation_Infra']('s','d','b','1',A.copy());print('text, the same:',{k:r[k] for k in r if k!='raw_params'})
# the pattern of castes: villages of a watershed with a neighbour that passes
T=take('gen_tehsil_report.py',['get_socio_economic_caste_data','get_socio_economic_nrega_data'],DATA_DIR_TEMP='')
soc=pd.DataFrame(dict(village_id=[11,12],SC_percent=[18.,5.],ST_percent=[34.,5.],total_population_count=[100,100])); lst=pd.DataFrame({'MWS UID':['1'],'Village IDs':['[11, 12]']})
ner=pd.DataFrame({'mws_id':['1'],'Community assets_count_2020':[nan]})
T['read_sheet']=lambda p,s:{'social_economic_indicator':soc,'mws_intersect_villages':lst,'nrega_annual':ner}[s].copy()
print('caste, 11 passes and 12 not, one watershed:',T['get_socio_economic_caste_data']('s','d','b')[0])
print('works, all blank:',T['get_socio_economic_nrega_data']('s','d','b')[0])
D=take('get_dpr_sectionwise_data.py',['get_well_summary_data','get_waterbody_summary_data'],defaultdict=__import__('collections').defaultdict,sort_key=lambda s:(s=="NA",s.lower() if s!="NA" else ""),translate_choice=lambda a,b,c,d:c)
from types import SimpleNamespace as W
w=[(W(beneficiary_settlement=s,water_structure_type=t,household_benefitted=h),0) for s,t,h in (('Asha','Pond',1),('asha','Dam',2),('Asha','Dam',None))]
print(D['get_waterbody_summary_data'](w,None,None))
