import os
# Real SRTM of Chintamani (pipelines/E/elevation.tif), the 114 real watersheds: heights and clart through the proved program.
import sys, json, struct, subprocess, math, numpy as np, rasterio
from rasterio import features
R=sys.argv[1]; T=sys.argv[2]; P=os.environ['REPO']+'/native/build/pipelines/'
D=json.load(open(P+'B/drought.chik_ballapur_chintamani_drought.json'))['features']
def heights(name):
    with rasterio.open(P+'E/'+name+'.tif') as r: a=r.read(1).astype(float); t=r.transform
    h,w=a.shape; lat=[t.f+(k+.5)*t.e for k in range(h)]
    def m(p): p=math.radians(p); return 111132.92-559.82*math.cos(2*p)+1.175*math.cos(4*p), 111412.84*math.cos(p)-93.5*math.cos(3*p)
    e=[round(m(p)[1]*t.a*1000) for p in lat]; s=[round(m(p)[0]*-t.e*1000) for p in lat]
    z=np.where(a<-1000,-1000000,np.round(a*100)).astype('<i4')
    open(T+'/h.in','wb').write(struct.pack('<6q',h,w,h,h,h,w)+np.array(e,'<i8').tobytes()+np.array(s,'<i8').tobytes()+z.tobytes())
    print(name, subprocess.run([R,'heights',T+'/h.in',T+'/h.out'],capture_output=True,text=True).stdout.strip())
    b=np.fromfile(T+'/h.out','u1').reshape(h*w,32); return b,h,w,t,e,s
def big(b): return sum(b[:,k].astype(float)*256.0**k for k in range(16))
def clart(b,reg,pot,top=None,fill=0):
    n=len(b); rec=np.zeros((n,34),'u1'); rec[:,0]=reg; rec[:,1]=pot; rec[:,2:]=b
    open(T+'/c.in','wb').write(struct.pack('<4q',fill,0 if top is None else 1,top or 0,n)+rec.tobytes())
    r=subprocess.run([R,'clart',T+'/c.in',T+'/c.out'],capture_output=True,text=True).stdout.strip(); assert r=='done',r
    return np.fromfile(T+'/c.out','u1')
if __name__=='__main__':
    from collections import Counter
    for name in ('elevation','fabdem'):
        b,h,w,t,e,s=heights(name); num,den=big(b[:,:16]),big(b[:,16:]); 
        with np.errstate(all='ignore'): sl=100*np.sqrt(num/den)
        ha=(np.array(e)*np.array(s)/1e10)[:,None].repeat(w,1).ravel()
        ids=features.rasterize(((f['geometry'],k+1) for k,f in enumerate(D)),(h,w),transform=t).ravel(); reg=ids>0
        m=np.nanmax(sl[reg]); print(name,'steepest %.1f%%'%m,'20%% of it %.1f'%(m/5),'region ha %.0f'%ha[reg].sum(), 'percentiles',np.nanpercentile(sl[reg],[50,90,99,99.9]).round(1))
        c=clart(b,reg,np.ones(len(b),'u1')); print(' own, potential 1 everywhere, ha:',{k:round(ha[(c==k)&reg].sum()) for k in np.unique(c[reg])})
        for lim in (15,20,30,40,50): print('  slope above %d%% and class 1: %.0f ha of %.0f'%(lim,ha[reg&(sl>lim)&(c==1)].sum(),ha[reg&(sl>lim)].sum()))
        k=np.where(reg)[0][np.nanargmax(sl[reg])]; print(' steepest pixel row, col, watershed',divmod(k,w),D[ids[k]-1]['properties']['uid'])
        order=np.argsort(-np.where(reg,np.nan_to_num(sl),0))[:10]; print(' ten steepest',sl[order].round(0))
        u=ids[k]; c2=clart(b,reg&(ids!=u),np.ones(len(b),'u1')); r2=reg&(ids!=u); print(' without that watershed: steepest %.1f'%np.nanmax(sl[r2]),'changed ha %.0f'%ha[r2&(c!=c2)].sum(),Counter(zip(c[r2&(c!=c2)].tolist(),c2[r2&(c!=c2)].tolist())))
        # watershed after watershed as a region of its own
        own=np.zeros(len(b),'u1'); 
        for g in range(1,len(D)+1):
            q=ids==g; mm=np.nanmax(sl[q]); own[q]=np.where(sl[q]>.3*mm,5,np.where(sl[q]>=.25*mm,4,np.where(sl[q]<=.2*mm,1,0)))
        print(' each watershed as its own region: ha that change class %.0f (%.1f%%)'%(ha[reg&(own!=c)].sum(),100*ha[reg&(own!=c)].sum()/ha[reg].sum()))
        swb=json.load(open(P+'A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features']
        wa=features.rasterize(((f['geometry'],1) for f in swb),(h,w),transform=t).ravel()>0
        print(' water bodies: ha %.0f, class 1 of them %.0f'%(ha[wa&reg].sum(),ha[wa&reg&(c==1)].sum()))
