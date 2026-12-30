import time,subprocess,sys
L=open('slow1.txt').read().splitlines(); print(len(L),'questions')
# one outline of a given height in strips
def q(n,k=1): 
    h=n*10**13; y0=-60*10**15; return '2 2 0 %d '%k+' '.join('1 1 3 0 %d %d %d 0 %d'%(y0,10**15,y0+h,y0+h) for _ in range(k))+' %d '%k+' '.join('M' for _ in range(k))
for n in (100,1000,2000,4000,12000):
    open('s.in','w').write(q(n)+'\n'); t=time.time(); r=subprocess.run(['perl','-e','alarm 60; exec @ARGV','./prog','s.in','s.out'],capture_output=True); print('triangle over',n,'strips',round(time.time()-t,2),'s',r.returncode,flush=True)
