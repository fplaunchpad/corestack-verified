"""My own reading of sections 2 and 3, integers only, on hard questions; own.py SEED COUNT"""
import random,struct,subprocess,sys,os,math,collections
O=os.environ['O']; EXE=O+'/base/native/build/image_areas/image_areas'; M=-10**18; T=10**13; A=O+'/tmp/oa%d'%os.getpid(); B=A+'o'
def ask(l):
    open(A,'wb').write(struct.pack('<%dq'%len(l),*l)); p=subprocess.run([EXE,A,B],capture_output=True); assert p.returncode==0,p
    return [None if x=='-' else int(x) for x in open(B).read().split('\n')[:-1]]
near=lambda p,q:(2*p+q)//(2*q)
def g(n,lists,w,c,ims,lo,hi,least,a,b):
    W=sum(w); o=[0,n,W,sum(x for x,k in zip(w,c) if k==M)]; tail=[]
    for L in lists:
        mem=[i for i in range(n) if L is None or (c[i]!=M and c[i] in L)]; S=0
        for i in mem: S+=w[i]
        o+=[len(mem),S,None if n==0 else near(10**6*S,W)]
        for im in ims:
            k=K=Qs=0
            for i in mem:
                if im[i]!=M and not im[i]<lo and not im[i]>hi: k+=1;K+=w[i];Qs+=w[i]*im[i]
            r=1 if n==0 else 2 if mem==[] else 3 if k==0 else 4 if K*10**6<least*S else 0
            tail+=[near(Qs*a,K*b) if r==0 else None,r,k,K,near(10**6*K,S) if mem else None]
    return o+tail
def rings(P,R,want,px,py,h,kx,ky,inner,step):
    o=[0]
    for x,y,c,z in P:
        e=(x-px)*kx; n=(y-py)*ky; D=e*e+n*n; k=0
        if D>(inner*10**9)**2:
            lo,hi=0,R+1            # linear scan by radii would do; count circles passed
            k=sum(D>((inner+j*step)*10**9)**2 for j in range(R+1)) if R<40 else None
            if k is None:
                q=math.isqrt(D-1)+1; k=-(-(q-inner*10**9)//(step*10**9))
            if k>R: k=0
        elif inner==0 and D==0: k=1
        if k and ((c!=M and c not in want) or (z!=M and h!=M and z>=h)): k=0
        elif k and M in (c,z,h): k=None
        o.append(k)
    return o
def main(seed,count):
    r=random.Random(seed); st=collections.Counter(); bad=0
    for it in range(count):
        if it%2==0:
            mode=r.choice(['half','big','least','wide'])
            n=r.choice([0,1,2,3,5,9,40]); G=r.randrange(1,7)
            cl=[r.choice([0,1,2,255,254,M,M]) for _ in range(n)]
            L=[None if r.random()<.25 else [r.choice([0,1,2,254,255,77]) for _ in range(r.choice([1,2,3,256]))] for _ in range(G)]
            Tn=r.choice([0,1,2,5]); w=[r.choice([10**12,10**12-1,10**12-r.randrange(9),1,2,3]) for _ in range(n)]
            v=lambda:M if r.random()<.2 else r.choice([T,-T,T-1,1-T,r.randrange(-T,T+1),0,-1,1])
            lo,hi,least,a,b=-T,T,0,1,1
            if mode=='half': w=[1]*n; b=r.choice([2,2,4,10**12]); a=r.choice([1,1,5]); v=lambda:M if r.random()<.1 else (r.randrange(-9,10) if b<9 else r.choice([-1,1,3,-3])*5*10**11+r.choice([0,0,0,1,-1]))
            if mode=='big': a=r.choice([10**9,10**9-1,1]); b=r.choice([1,10**12,10**12-1])
            ims=[[v() for _ in range(n)] for _ in range(Tn)]
            if r.random()<.1 and ims: ims[0]=[M]*n
            if mode=='wide': lo,hi=sorted(r.choice([T,-T,0,-1,1,T-1,1-T]) for _ in range(2))
            if mode=='least' and n:
                # the share exactly at least
                k=r.randrange(1,10**6); f=r.randrange(1,10**6); w=[k*f,(10**6-k)*f]; n=2; cl=[1,1]; L=[None,[1],[2]][:r.randrange(1,4)]; G=len(L); ims=[[5,M],[M,7],[M,M]]; Tn=3; least=r.choice([k,k+1,k-1,10**6-k])
            want=g(n,L,w,cl,ims,lo,hi,least,a,b)
            q=[1,n,G,Tn,lo,hi,least,a,b,*[-1 if x is None else len(x) for x in L],*[e for x in L for e in x or []],*w,*cl,*[x for i in ims for x in i]]
            for x in want[4+3*G+1::5]: st['reason %s'%x]+=1
        else:
            R=r.choice([1,2,29,254,255]); inner=r.choice([0,0,1,50_000,10**7]); step=r.choice([1,50_000,10**7,10**7-1])
            kx=r.choice([1,112*10**6,10**8,r.randrange(1,112*10**6)]); ky=r.choice([1,112*10**6,10**8,110_600_000])
            px=r.choice([0,18*10**10,-18*10**10,18*10**10-5,r.randrange(-18*10**10,18*10**10)]); py=r.choice([0,6*10**10,-6*10**10,r.randrange(-6*10**10,6*10**10)])
            P=[]
            for _ in range(r.randrange(0,25)):
                rad=(inner+r.randrange(0,R+2)*step)*10**9; m=r.random()
                if m<.5: x=px+r.choice([1,-1])*(rad//kx+r.choice([0,0,1,-1])); y=py
                elif m<.8: x=px; y=py+r.choice([1,-1])*(rad//ky+r.choice([0,1]))
                elif m<.9: x,y=px,py
                else: x,y=r.choice([18*10**10,-18*10**10]),r.choice([6*10**10,-6*10**10,py])
                if kx==ky and m<.2: u=rad//kx//5; x,y=px+3*u,py-4*u
                x=max(-18*10**10,min(18*10**10,x)); y=max(-6*10**10,min(6*10**10,y))
                P.append((x,y,r.choice([8,8,9,3,0,255,M]),r.choice([0,-5,999,1000,1001,M,-10**5,10**6])))
            h=r.choice([1000,1000,M,-10**5,10**6,0]); want_=[r.choice([8,9,0,255]) for _ in range(r.choice([1,2,256]))]
            want=rings(P,R,set(want_),px,py,h,kx,ky,inner,step); q=[2,len(P),R,len(want_),px,py,h,kx,ky,inner,step,*want_,*[p[j] for j in range(4) for p in P]]
            for x in want[1:]: st['ring M' if x is None else 'ring 0' if x==0 else 'ring last' if x==R else 'ring']+=1
        got=ask(q)
        if got!=want: bad+=1; print('DIFF',q[:40],got[:20],want[:20])
    print(seed,count,'bad',bad,dict(st)); os.remove(A); os.remove(B)
main(int(sys.argv[1]),int(sys.argv[2]))
