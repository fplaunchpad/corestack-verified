import struct, zlib, numpy as np
def read(p):
    b=open(p,'rb').read(); e='<' if b[:2]==b'II' else '>'; o=struct.unpack(e+'I',b[4:8])[0]; n=struct.unpack(e+'H',b[o:o+2])[0]; T={}
    sz={1:1,2:1,3:2,4:4,5:8,6:1,8:2,9:4,11:4,12:8,16:8}; fm={1:'B',3:'H',4:'I',8:'h',9:'i',11:'f',12:'d',16:'Q'}
    for i in range(n):
        a=o+2+12*i; tag,ty,c=struct.unpack(e+'HHI',b[a:a+8]); s=sz[ty]*c; q=a+8 if s<=4 else struct.unpack(e+'I',b[a+8:a+12])[0]
        T[tag]=b[q:q+s] if ty in(2,5) else struct.unpack(e+str(c)+fm[ty],b[q:q+s])
    w,h=T[256][0],T[257][0]; bits=T[258][0]; sf=T.get(339,(1,))[0]; comp=T[259][0]; pred=T.get(317,(1,))[0]; spp=T.get(277,(1,))[0]
    dt=np.dtype(e+{1:'u',2:'i',3:'f'}[sf]+str(bits//8)); assert comp in(1,8,32946) and spp==1,(comp,spp)
    if 322 in T: tw,th,off,cnt=T[322][0],T[323][0],T[324],T[325]
    else: tw,th,off,cnt=w,T.get(278,(h,))[0],T[273],T[279]
    out=np.zeros((h,w),dt); across=-(-w//tw)
    for i,(q,c) in enumerate(zip(off,cnt)):
        d=b[q:q+c]; d=d if comp==1 else zlib.decompress(d); r,k=i//across*th,i%across*tw; hh=th if 322 in T else min(th,h-r)
        if pred==3:
            x=np.frombuffer(d,'u1').reshape(hh,tw*bits//8).copy(); x=np.cumsum(x,1,dtype='u1'); x=x.reshape(hh,bits//8,tw).transpose(0,2,1)[:,:,::-1].copy().view('<f'+str(bits//8))[:,:,0]
        else:
            x=np.frombuffer(d,dt).reshape(hh,tw)
            if pred==2: x=np.cumsum(x,1,dtype=dt)
        out[r:r+hh,k:k+tw]=x[:h-r,:w-k]
    if 34264 in T: m=T[34264]; T[33550]=(m[0],-m[5],0); T[33922]=(0,0,0,m[3],m[7],0)
    return out,T
