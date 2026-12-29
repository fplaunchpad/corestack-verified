import os
import sys,types; sys.path.insert(0,os.environ['REPO']+'/.tools/core-stack-backend/utilities/scripts/antyodaya')
k=types.ModuleType("sklearn.cluster"); k.MiniBatchKMeans=None; sys.modules["sklearn"]=types.ModuleType("sklearn"); sys.modules["sklearn.cluster"]=k
import pandas as pd
import antyodaya_cluster_analysis as a
df=pd.DataFrame({'village':['asked, 3 of 10 anaemic','asked, none of 10','nobody asked (blank)'],'anaemic':[3,0,None],'pregnant':[10,10,None],'served':[6,10,None]})
print(df.village.tolist()); print('1 - anaemic/pregnant',a.ratio_score(df,dict(numerator='anaemic',denominator='pregnant',invert=True))); print('served/pregnant',a.ratio_score(df,dict(numerator='served',denominator='pregnant')))
