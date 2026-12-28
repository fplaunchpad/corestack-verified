import sys,datetime,json; sys.path.insert(0,os.environ['TOOLS']+'/../experiments/coverage/farms/runs')
from project import et,convert
ts=lambda y,m,d: int(datetime.datetime(y,m,d,tzinfo=datetime.timezone.utc).timestamp())
def meta(i,when,preds,sure=.9,area=4000):
    p=dict(alu_type='field',capture_timestamp_sec=when,class_confidence=sure,area_sq_m=area)
    if preds: p['monitoring_prediction']=[dict(crop_1=c,conf_1=s,start_timestamp_sec=ts(*a),end_timestamp_sec=ts(*b)) for c,s,a,b in preds]
    return dict(farm_uid=i,plus_code=i,cell_token='c',alu_type='field',geometry_geojson='{}',properties_json=json.dumps(p))
def table(rec):
    m=et._drop_duplicate_farm_ids(et._build_metadata_geodataframe(rec),label='metadata')
    return et._build_crop_year_table(m)[['farm_id','year','crop1','conf1','crop_start_date','crop_end_date']].values.tolist()
def show(t,rec):
    print(t); [print('   ',r) for r in table(rec) or ['no line at all']]
show('cane every calendar year, cut in the first half of January',[meta('A',1,[('SUGARCANE',.9,(2019,1,10),(2020,1,5)),('SUGARCANE',.9,(2020,1,6),(2020,12,28)),('SUGARCANE',.9,(2020,12,30),(2021,12,30)),('SUGARCANE',.9,(2022,1,2),(2022,12,28))])])
show('rice every kharif, an April crop beside it',[meta('B',1,[('RICE',.95,(2019,7,10),(2019,10,25)),('SUGARCANE',.5,(2019,11,10),(2020,11,20)),('RICE',.95,(2021,7,10),(2021,10,25))])])
show('summer crop 1 March to 15 July, then rice from 20 July',[meta('C',1,[('JUTE',.9,(2020,3,1),(2020,7,15)),('RICE',.95,(2019,7,20),(2019,11,10)),('RICE',.95,(2020,7,20),(2020,11,10))])])
old=[('RICE',.95,(2021,7,5),(2021,11,1)),('RICE',.95,(2022,7,5),(2022,11,1))]
show('one record with crops',[meta('D',ts(2023,1,1),old)])
show('and a newer record of the same field without predictions',[meta('D',ts(2023,1,1),old),meta('D',ts(2024,1,1),None,.3,300)])
show('and a newer record with the last year only',[meta('D',ts(2023,1,1),old),meta('D',ts(2024,1,1),[('MAIZE',.6,(2023,7,5),(2023,10,1))],.3,300)])
