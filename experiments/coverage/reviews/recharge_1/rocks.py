import os
# Likely names (Geological Survey style rocks, CGWB style aquifers; made up, factors too) through the program and through CoRE Stack's own two functions.
import ast, re, subprocess, sys
R,T=sys.argv[1:3]
src=ast.parse(open(os.environ['REPO']+'/.tools/core-stack-backend/computing/clart/lithology.py').read()); env={'re':re}
for n in ast.walk(src):
    if isinstance(n,ast.FunctionDef) and n.name in('split','word_wise_matching'): exec(compile(ast.Module([n],[]),'x','exec'),env)
W=env['word_wise_matching']
AQ=[('Banded Gneissic Complex','Banded Gneissic Complex','Archaean',500),('Granite','Acidic Rocks (Granite, Syenite, Rhyolite etc.)','Proterozoic',500),('Schist','Schist','Archaean',400),('Basalt','Basic Rocks (Basalt)','Mesozoic to Cenozoic',1300),('Intrusive','Basic Rocks (Dolerite, Anorthosite etc.)','Proterozoic',400),('Alluvium','Younger Alluvium (Clay/Silt/Sand/Calcareous concretions)','Quaternary',2200),('Sandstone','Sandstone with Shale','Upper Palaeozoic',1200)]
def text(t): return [-1] if t is None else [len(t),*map(ord,t)]
def ours(g,n,a,how,sk,on):
    l=[4,how,sk,on,*text(g),*text(n),*text(a),len(AQ)]
    for p,m,ag,f in AQ: l+=[*text(p),*text(m),*text(ag),f]
    l+=[len(AQ),*range(1,len(AQ)+1)]; open(T+'/r.in','w').write(' '.join(map(str,l))+'\n'); subprocess.run([R,T+'/r.in',T+'/r.out'],capture_output=True); return list(map(int,open(T+'/r.out').read().split()))[1:]
def code(g,n,a):
    best=(0,0)
    for k,(p,m,ag,f) in enumerate(AQ,1):
        s=[W(p,g),W(m,n),W(p,n),W(m,g),W(ag,a)]
        if sum(s[:4]) and sum(s)>best[1]: best=(k,sum(s))
    return best
for g,n,a in [('PENINSULAR GNEISSIC COMPLEX','GRANITE GNEISS','ARCHAEAN'),('DHARWAR','META-BASALT','ARCHAEAN'),('DHARWAR','METABASALT','ARCHAEAN'),('CLOSEPET GRANITE','PINK GRANITE','PROTEROZOIC'),('ALKALINE COMPLEX','SYENITE','PROTEROZOIC'),('BASIC INTRUSIVES','DOLERITE DYKE','PROTEROZOIC'),('CHITRADURGA','QUARTZITE WITH IRON ORE','ARCHAEAN'),('CHITRADURGA','CLAY SCHIST','ARCHAEAN'),('ULTRAMAFIC ROCKS','PERIDOTITE','ARCHAEAN'),('LATERITE','SAND AND CLAY DERIVED SOIL','CENOZOIC')]:
    x,y=ours(g,n,a,0,1,1),ours(g,n,a,1,0,0); nm=lambda k:AQ[k-1][0] if k else '-'
    print(f'{g} / {n}: recommended {nm(x[0])} score {x[1]} class {x[2]} open {x[3]}; code {nm(y[0])} {y[1]} class {y[2]}', 'CoRE Stack itself', code(g,n,a)==tuple(y[:2]))
