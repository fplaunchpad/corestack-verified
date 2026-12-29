import os
import json,subprocess,numpy as np,pathlib
B=pathlib.Path(os.environ['REPO']+'/native/build'); D=B/'whole/data'; I=B/'inputs'
subprocess.run(['b_whole/run',D/'pixels','-',I,'1','chin.json'],check=True,stdout=subprocess.DEVNULL)
new=json.load(open('chin.json')); old=json.load(open(B/'chain.json')); J=json.load(open(D/'pixels.json')); raw=np.memmap(D/'pixels.bin',np.uint8,'r')
K=np.zeros(256,bool); K[[8,10,11]]=True; G=np.zeros(256,bool); G[1:14]=True
n=bad=gaps=figs=diff=px=0; s13=np.zeros(256,int)
for w in J['windows']:
    g=np.array(w['ground'],dtype=np.int64); h,W=len(g),w['width']; a=raw[w['at']:w['at']+9*h*W].reshape(9,h,W); ins=(a!=254); assert (ins==ins[0]).all()
    s13+=np.bincount(a[ins],minlength=256); A=np.repeat(g[:,None],W,1); px+=int(ins[0].sum())
    eight=ins[0]&G[a[:8]].all(0)
    for j in range(9):
        c=eight&G[a[j]]; mine=[8*int(A[c&K[a[j]]].sum()),sum(int(A[c&K[a[k]]].sum()) for k in range(8)),int(A[c].sum()),int(A[ins[0]].sum())]
        # the older rule: areas of whole classes, missing with a gap
        kh=[int(A[ins[0]&K[a[k]]].sum()) if G[a[k][ins[0]]].all() else None for k in range(9)]
        before=[8*kh[j],sum(kh[:8])] if None not in kh else [-1,-1]
        n+=1; gaps+=mine[2]!=mine[3]; bad+=(new[w['uid']]['compared'][j]!=mine)+(before!=mine[:2])
        x,y=new[w['uid']]['drought'][j],old[w['uid']]['drought'][j]
        p=x['labels']+x['windows']+[x['onset'],x['spell']]; q=y['labels']+y['windows']+[y['onset'],y['drySpell']]; figs+=len(p); diff+=sum(u!=v for u,v in zip(p,q,strict=True))
print(n,'seasons',px,'pixels; seasons with less common land:',gaps,'; areas that differ from mine or the older rule:',bad,';',figs,'drought figures,',diff,'differ from the finished pipeline')
print('values of the pixels inside:',{i:int(v) for i,v in enumerate(s13) if v})
