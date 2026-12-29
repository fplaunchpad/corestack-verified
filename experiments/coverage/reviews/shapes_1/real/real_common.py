import json, math, subprocess, os
from decimal import Decimal
P=os.environ['REPO']+'/native/build/pipelines/'
SWB=P+'A/swb.surface_waterbodies_chik_ballapur_chintamani.json'
MWS=P+'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'
VIL=P+'C/panchayat_boundaries.chik_ballapur_chintamani.json'
HERE=os.path.dirname(os.path.abspath(__file__)); EXE=HERE+'/../base/native/build/shapes/shapes'
def load(p): return json.load(open(p))['features']
def parts(g): return [g['coordinates']] if g['type']=='Polygon' else g['coordinates']
def u(v): return int(Decimal(repr(v))*10**15)
def ring(r):
    r=[(u(p[0]),u(p[1])) for p in r]; return r[:-1] if len(r)>1 and r[0]==r[-1] else r   # GeoJSON repeats the first corner
def outline(g): return [[ring(r) for r in p] for p in parts(g)]
def w_outline(o):
    out=[len(o)]
    for p in o:
        out.append(len(p))
        for r in p:
            out.append(len(r))
            for c in r: out+=c
    return out
def text(s): return [-1] if s is None else [len(s)]+[ord(c) for c in s]
def scale(lat):
    a=6378137.0; e2=0.0066943799901413165; f=math.radians(lat); s=1-e2*math.sin(f)**2
    return round(1000*math.radians(1)*a*math.cos(f)/math.sqrt(s)), round(1000*math.radians(1)*a*(1-e2)/s**1.5)
def lat0(o): ys=[c[1] for p in o for r in p for c in r]; return (min(ys)+max(ys))/2e15
def ask(lines, exe=EXE, tag='q'):
    a,b=f'{HERE}/{tag}.in',f'{HERE}/{tag}.out'
    with open(a,'w') as f:
        for l in lines: f.write(' '.join(map(str,l))+'\n')
    r=subprocess.run([exe,a,b],capture_output=True,text=True); assert r.returncode==0,r
    return [list(map(int,l.split())) for l in open(b)]
