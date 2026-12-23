"""Reproduce the window sensitivity analysis with the upstream workbook writer."""
import json, sys, tempfile
from pathlib import Path
import pandas as pd
import pymannkendall as mk
import compare
compare.load(Path(sys.argv[1]))
with tempfile.TemporaryDirectory() as d:
    f=Path(d)/'sample.xlsx'
    with pd.ExcelWriter(f,engine='openpyxl') as w:
        compare.create_excel_crop_inten(json.loads(Path(sys.argv[2]).read_text()),None,w,2017,2025)
    df=pd.read_excel(f).set_index('UID').filter(like='cropping_intensity_unit_less')
a=pd.read_csv('sensitivity.csv').set_index('uid')
for k in [6,9]:
    col='slope_2017_22' if k==6 else 'slope_2017_25'
    results=[mk.original_test(row[:k].tolist()) for row in df.to_numpy()]
    assert max(abs(a.loc[uid,col]-r.slope) for uid,r in zip(df.index,results,strict=True))<1e-12
    print(k,'annual columns', [(uid,r.trend) for uid,r in zip(df.index,results) if r.trend!='no trend'])
    a.loc[df.index,'MK_'+str(k)]=[r.trend for r in results]
print('Changed labels:',(a.MK_6!=a.MK_9).sum())
a.to_csv('checked-trends.csv')
