import os
import sys,ast,subprocess
O=sys.argv[1]+'/'; sys.dont_write_bytecode=True
sys.path.insert(0,os.environ['TOOLS']+'/../native/build/pipelines/B-scout')
from unittest.mock import MagicMock
import importlib
for m in ('scipy','scipy.stats','pymannkendall'):
    try: importlib.import_module(m)
    except ImportError: sys.modules[m]=MagicMock(); print('stand-in for',m)
import harness
U,I,G=harness.load(O+'out/'); L=harness.layers(); r,log=harness.indicators(U,I,L,'real',out=O+'out/')
P={f['properties']['uid']:f['properties'] for f in L['crop']['features']}
rows=[]
for u,x in r.items():
    p=P[u];A=p['area_in_ha'];y=[sum(p[f'{k}_cropped_area_{t}'] for k in('single','doubly','triply')) for t in range(2017,2026)]
    q=lambda v:round(v*10**8)
    line=' '.join(map(str,[6,1,0,1,1,9,1,1,1,1,q(A),*map(q,y),1,1,1,q(p['total_cropable_area_ever_hydroyear_2017_2025'])]))
    rows.append((u,A,x['lulc_crop_percent'],x['cropping_area'],100*sum(y)/9/A,100*y[-1]/A,line))
open(O+'q.txt','w').write('\n'.join(r[-1] for r in rows)+'\n')
b=O+'base/native/build/report_indicators/report_indicators'
print(subprocess.run([b,O+'q.txt',O+'a.txt'],capture_output=True,text=True).stdout)
A=[l.split() for l in open(O+'a.txt')]
for w,a in sorted(zip(rows,A),key=lambda t:t[0][4]-t[0][2])[:4]: print(w[0],'ha',round(w[1]),'CoRE Stack crop %',w[2],'mean of years',round(w[4],2),'2025',round(w[5],2),'| Vox',a)
import statistics as s
print('median',s.median(w[2] for w in rows),s.median(w[4] for w in rows),'>=50 pct by code but <50 in the mean year',sum(w[2]>=50>w[4] for w in rows),'>=70',sum(w[2]>=70>w[4] for w in rows),len(rows))
