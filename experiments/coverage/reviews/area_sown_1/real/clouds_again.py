"""What one cloudy year does to the level of the area sown in the other seasons. Chintamani with made-up gaps."""
import json,numpy as np,pathlib
B=pathlib.Path('native/build/whole/data'); J=json.load(open(B/'pixels.json')); src=np.fromfile(B/'pixels.bin',np.uint8)
lev=lambda s,u:0 if u<=0 else 2 if 4*s<=3*u else 1 if 20*s<17*u else 0
W=[]
for w in J['windows']:
    h,n=len(w['ground']),w['width']
    if h and n: W.append((src[w['at']:w['at']+9*h*n].reshape(9,h,n),np.array(w['ground'],float)[:,None]*np.ones((1,n)),w['uid']))
def levels(a,g):
    ok=(a>=1)&(a<=13); kh=np.isin(a,(8,10,11)); e=ok[:8].all(0); o=[]
    for j in range(9):
        c=e&ok[j]; o.append((lev(8*(g*(c&kh[j])).sum(),sum((g*(c&kh[k])).sum() for k in range(8))) if c.any() else 0))
    return o
full=[levels(a,g) for a,g,_ in W]; print(len(W),'watersheds, seasons with a level above 0:',sum(x>0 for l in full for x in l))
def cloud(year,share,north=True,seed=None):
    d=other=0
    for (a,g,_),f in zip(W,full):
        b=a.copy(); ins=b[year]!=254; k=(ins if north else ins[::-1]).ravel().cumsum().reshape(ins.shape); k=k if north else k[::-1]
        if seed is None: m=ins&(k<=share*ins.sum())
        else: m=ins&(np.random.default_rng(seed).random(ins.shape)<share)
        b[year][m]=0; l=levels(b,g); d+=sum(x!=y for x,y in zip(l,f)); other+=sum(x!=y for i,(x,y) in enumerate(zip(l,f)) if i!=year)
    return d,other
for y in range(9): print(2017+y,'north third',cloud(y,1/3))
print('2019 south third',cloud(2,1/3,False),'a random third of the pixels',cloud(2,1/3,seed=1),'north 98 percent',cloud(2,.98))
