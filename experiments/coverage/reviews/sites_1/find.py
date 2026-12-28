import os
# a direction between 1.000 and 1.038 * 10^-9 of a degree from a half step near 45 degrees, for L1
from fractions import Fraction as F
exec(open(os.environ['OUT']+'/aspect.py').read().split("rng=random")[0])
def tan(deg):
    t=deg*PI/180; w=t; t=Dc(1) if abs(deg-45)<1 else t
    for _ in range(9): t=t-(atan(t)-w)*(1+t*t)
    return t
out=[]
for k in range(44900,45100):
    for sg in (1,-1):
        h=(Dc(k)+Dc('0.5'))/1000; v=h+sg*Dc('1.02e-9'); q=F(tan(v)).limit_denominator(540000); x,y=q.numerator,q.denominator
        d=abs(ang(x,y)-h)
        if Dc('1.001e-9')<=d<Dc('1.035e-9') and x<=540000: out.append((x,y,k,sg,str(d)[:8]+str(d)[-5:]))
print(len(out),out[:4])
import struct,subprocess,sys
prog=sys.argv[1]
for x,y,k,sg,d in out[:12]:
    M=-10**18; l=[7,2,2,2,2,2,2,1000,1000,1000,1000, 540000,540000-x, 540000+y,M]
    l=[7,2,2,2,2,2,2,1000,1000,1000,1000, y,y-x,2*y if False else 2*y,M]
    open(D+'tmp/f','wb').write(struct.pack('<%dq'%len(l),*l)); subprocess.run([prog,D+'tmp/f',D+'tmp/g'],capture_output=True); o=open(D+'tmp/g','rb').read()
    print(x,y,'distance',d,'given',o[2:3],'sector',o[2] if len(o)>3 else o,'sure',o[3] if len(o)>3 else '','aspect',struct.unpack('<I',o[4:8])[0] if len(o)>8 else '')
