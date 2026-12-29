import random,subprocess,importlib.util,sys,time
O=sys.path[0]; s=importlib.util.spec_from_file_location('mine',O+'/mine.py'); m=importlib.util.module_from_spec(s); s.loader.exec_module(m)
B=O+'/base/native/build/images/images'; r=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); G=10**9; D=86400000; few=lambda *l:r.choice(l); H=5*10**8
S=lambda:few((1,1),(2,1),(1,2),(1,3),(100000,1),(1,100000),(3,2),(99999,100000),(r.randint(1,10**5),r.randint(1,10**5)))
def edge(lo,hi): return few(lo,hi,lo+1,hi-1,r.randint(lo,hi),r.randint(lo,hi))
def q(k):
    if k==1:
        w=r.randint(0,3); z=few(-720,840,0,330,edge(-721,841))
        if w==0: a,b=sorted((edge(0,84005),edge(0,84005))); return [1,0,a,b,0,0,0,z]
        if w==1: return [1,1,few(1970,2199,2100,2000,1999,2099,r.randint(1970,2199)),r.randint(1,12),few(1,2,3,14,r.randint(1,40),r.randint(1,1001)),0,0,z]
        if w==2: return [1,2,few(1969,1970,2198,2199,1999,2000,2099,2100,r.randint(1970,2199)),0,0,0,0,z]
        a=few(0,84005,84000,r.randint(0,84005)); return [1,3,a,min(84006,a+few(0,1,364,365,r.randint(0,900))),edge(1,366),edge(1,366),few(0,1,2),z]
    if k in(2,4):
        z=few(-720,840,0,330,r.randint(-720,840)); a=few(0,1,100,84000,r.randint(0,84005)); b=min(84005,a+few(0,1,2,14)); L=[]
        for _ in range(r.randint(0,14)):
            t=(few(a,b,a,b,a+1)*D-z*60000)+few(0,-1,1,few(0,1)*D,r.randint(-D,D)); t=min(max(0,t),10**13)
            if L and r.random()<.3: t=r.choice(L)[0]
            L.append((t,None if r.random()<.2 else few(0,255,1,254,7,r.randint(0,255)) if k==4 else few(-1,0,-10**12,r.randint(-G,G))))
        if k==2: return [2,a,b,z,len(L)]+[v for x in L for v in x]
        return [4,a,b,z,few(0,1,1,2),len(L)]+[v for x in L for v in x]
    if k==3:
        n=few(0,1,2,3,4,10,19,20,21,39,40,41,60,64,65,99,100,101,200,r.randint(0,300)); sz=few(1,2,5,1000,G); base=few(0,0,G-sz,-G+sz)
        v=[None if r.random()<few(0,.1) else max(-G,min(G,base+r.randint(-sz,sz))) for _ in range(n)]
        lim=few((0,0,0),(0,0,0),(1,2*(r.choice(v) or 0)+few(-1,0,1) if v else 0,0),(2,few(-2*G,2*G,2*base+r.randint(-2*sz,2*sz)) if abs(base)<1 or 1 else 0,r.randint(0,3)),(2,None,r.randint(1,3)))
        return [3,few(0,1,2,3,4,4,4),few(0,50,95,100,5,1,99,25,r.randint(0,100)),*lim,few(0,1),few(0,1),few(0,1),*S(),n]+v
    if k==5:
        w=few((0,)+tuple(sorted((r.randint(0,60),r.randint(0,60)))),(0,83950,84005),(1,few(1970,2199,2100,2024,2000),r.randint(1,12)))
        A=w[1] if w[0]==0 else m.ms(w[1],w[2]); d=max(0,A-r.randint(0,12)); L=[]
        for _ in range(r.randint(0,8)):
            s=few(8,5,6,7,1,r.randint(1,8)); 
            if d>84005: break
            L.append((d,None if r.random()<.15 else few(10**6,-10**6,1,-1,r.randint(-10**6,10**6)),s)); d+=s+few(0,0,0,1,3)
        return [5,*w,few(0,1),few(0,1),few(1,8,23,28,29,30,31,366,r.randint(1,40)),*S(),len(L)]+[v for x in L for v in x]
    if k==6: return [6,few(0,1),few(None,0,G,-1,edge(0,G),r.randint(0,5)),few(None,0,G,-1,edge(0,G),r.randint(0,5))]
    if k==7:
        if r.random()<.5: # pythagorean and neighbours
            a,b=r.randint(1,15000),r.randint(1,15000); u,v=a*a-b*b,2*a*b; u+=few(0,0,1,-1); v+=few(0,0,1,-1); return [7,max(-H,min(H,few(-1,1)*u)),max(-H,min(H,few(-1,1)*v))]
        return [7,few(None,edge(-H,H),0),edge(-H,H)]
    if k==8: a,b=sorted((edge(-G,G),edge(-G,G))); return [8,a,b,few(None,a,b,a-1,b+1,edge(-G,G))]
    n=r.randint(1,14); d=few(0,r.randint(0,80000)); L=[]
    x=few(0,400,120,16,45,r.randint(0,400)); mk=few(0,1)
    for _ in range(n): L.append((d,None if r.random()<.5 else few(G,-G,1,0,-1,r.randint(-G,G)),r.randint(0,10)*mk)); d+=few(1,16,14,max(1,x),x+1,max(1,x-1),r.randint(1,130))
    L=[y for y in L if y[0]<=84005]; me=few(0,1); y=few(0,1) if me else few(0,400,45,120,r.randint(0,400))
    return [9,me,x,y,mk,few(0,10,3,r.randint(0,10))*mk,*S(),len(L)]+[v for z in L for v in z]
Q=[]
for i in range(N):
    l=q(i%9+1)
    if r.random()<.1: j=r.randrange(len(l)); l[j]=few(None,(l[j] or 0)+1,(l[j] or 0)-1,-(l[j] or 0))
    Q.append(' '.join('M' if v is None else str(v) for v in l))
open(O+'/f.in','w').write('\n'.join(Q)+'\n'); subprocess.run([B,O+'/f.in',O+'/f.out'],check=True,stdout=subprocess.DEVNULL); g=open(O+'/f.out').read().split('\n')[:-1]
bad=[(a,b,m.ans(a)) for a,b in zip(Q,g) if m.ans(a)!=b]; from collections import Counter
print(len(g),len(bad),Counter((a[0],b.split()[0]) for a,b in zip(Q,g)).most_common(40)); [print(x) for x in bad[:5]]
