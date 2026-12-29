"""Chintamani with made-up clouds in 2019: the north third of each watershed, or all but the south fiftieth, has no data in that one map."""
import json,subprocess,numpy as np,pathlib,shutil,os
B=pathlib.Path(os.environ['REPO']+'/native/build'); D=B/'whole/data'; I=B/'inputs'
full=json.load(open('chin.json')); J=json.load(open(D/'pixels.json')); src=np.fromfile(D/'pixels.bin',np.uint8); lev=lambda s,u: 0 if s<0 or u<=0 else 2 if 4*s<=3*u else 1 if 20*s<17*u else 0
for share in (1/3,.98):
    raw=src.copy()
    for w in J['windows']:
        h,W=len(w['ground']),w['width']; a=raw[w['at']:w['at']+9*h*W].reshape(9,h,W); ins=a[2]!=254; k=ins.ravel().cumsum().reshape(h,W); a[2][ins&(k<=share*ins.sum())]=0
    raw.tofile('cl.bin'); shutil.copy(D/'pixels.json','cl.json')
    subprocess.run(['b_whole/run','cl','-',I,'1','cl_out.json'],check=True,stdout=subprocess.DEVNULL); new=json.load(open('cl_out.json'))
    L=up=n=wk=sev=0; big=0
    for u in full:
        for j in range(9):
            a,b=full[u]['compared'][j],new[u]['compared'][j]; n+=1; x,y=lev(*a[:2]),lev(*b[:2]); L+=x!=y; up+=y>x
            p,q=full[u]['drought'][j]['labels'],new[u]['drought'][j]['labels']; wk+=sum(s!=t for s,t in zip(p,q)); sev+=sum(t==3!=s for s,t in zip(p,q)); big=max(big,abs(100*a[0]/a[1]-100*b[0]/b[1]))
    print(f'{share:.2f} of the land without data in 2019 alone: level of the area sown changes in {L} of {n} seasons (worse in {up}), weekly class in {wk} weeks, {sev} of them newly severe; largest change of the share {big:.0f} points')
os.remove('cl.bin'); os.remove('cl.json'); os.remove('cl_out.json')
