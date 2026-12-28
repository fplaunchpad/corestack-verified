import os
import ast,struct,subprocess,numpy as np
D=os.environ['OUT']+'/'
src=open(os.environ['REPO']+'/.tools/core-stack-backend/computing/soil_type/soil_type_local.py').read()
ns={'np':np}
for n in ast.parse(src).body:
    if isinstance(n,ast.FunctionDef) and n.name=='_aggregate_values' or isinstance(n,ast.Assign) and getattr(n.targets[0],'id','').isupper():
        try: exec(compile(ast.Module([n],[]),'s','exec'),ns)
        except Exception: pass
sp={s['column']:s for s in ns['SOIL_PROPERTY_SPECS']}; A=ns['_aggregate_values']
print('project: 299 pixels without soil, one of pH 8.4:',A([0]*299+[8.4],sp['topsoil_ph']),'; texture',A([0]*299+[1],sp['topsoil_texture']))
def ask(l):
    open(D+'tmp/i','wb').write(struct.pack('<%dq'%len(l),*l)); subprocess.run([D+'base/native/build/sites/sites',D+'tmp/i',D+'tmp/o'],capture_output=True); return open(D+'tmp/o').read().split('\n')
n=[0]*12; n[3]=300; n[8]=300
print('program 3:',ask([3,0,0,*n,*[0]*299,8400000,*[0]*299,1]))
F=10**18
def way(k):  # k: pixels for sector 0..7, flat
    v=[s for s in range(8) for _ in range(k[s])]+[F]*k[8]; n=[0]*22; n[18]=len(v); return ask([5,0,*n,*v,*[1]*len(v)])[32:34]
for k in ([34,18,3,4,25,12,14,34,0],[3,4,7,3,0,0,0,8,0],[24,24,0,0,28,0,0,24,0],[0,0,0,0,1,0,0,0,99]): print('direction of',k,way(k))
n=[0]*22; n[14]=100; v=[0]*99+[1]; n[15]=100; w=[13]*28+[1]*24+[3]*24+[5]*24
print('site: 1 of 100 pixels has a topsoil; subsoil 28 sand, 72 kinds of clay',[x for x in ask([5,0,*n,*v,*[1]*100,*w,*[1]*100])[29:33]])
