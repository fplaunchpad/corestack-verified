import json,random,pathlib,numpy as np
D=pathlib.Path('native/build/whole/data'); J=json.load(open(D/'pixels.json')); raw=np.fromfile(D/'pixels.bin',np.uint8); W=[]
for w in J['windows']:
    g=np.array(w['ground'],dtype=object); h,c=len(g),w['width']; W.append((raw[w['at']:w['at']+9*h*c].reshape(9,h,c),np.array(w['ground'],np.int64)))
def level(num,den): return 0 if den==0 else 2 if 100*num<=75*den else 1 if 100*num<85*den else 0
def levels(a,g):
    data=(a>=1)&(a<=13); eight=data[:8].all(0); out=[]
    for j in range(9):
        common=eight&data[j]; s=lambda y:int((((a[y]==8)|(a[y]==10)|(a[y]==11))&common).sum(1)@g); out.append(level(8*s(j),sum(s(y) for y in range(8))))
    return out
base=[levels(a,g) for a,g in W]
other=worse=n=0
for a,g in W:
    s=[int(((a[y]==8)|(a[y]==10)|(a[y]==11)).sum(1)@g) for y in range(8)]; T=sum(s)
    for j in range(8): x=level(8*s[j],T); y=level(7*s[j],T-s[j]); n+=1; other+=x!=y; worse+=y>x
print('own usual area left out:',other,'of',n,'worse',worse)
r=np.random.default_rng(20261229); c=[]
for t in range(12):
    k=0
    for (a,g),b in zip(W,base):
        a=a.copy(); a[2][(r.random(a[2].shape)<1/3)&(a[2]!=15)]=0; k+=sum(x!=y for x,y in zip(levels(a,g),b))
    c.append(k)
print('scattered third, 12 draws:',sorted(c))
