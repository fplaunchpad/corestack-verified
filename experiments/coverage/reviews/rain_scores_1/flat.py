import pathlib,subprocess,ast,warnings,numpy as np,random
from scipy.special import gammainc,ndtri
s=subprocess.run(['git','-C',str(pathlib.Path(__file__).resolve().parents[4]/'.tools/core-stack-backend'),'show','800ff992:computing/drought/local/rainfall.py'],capture_output=True,text=True,check=True).stdout
g=dict(np=np,warnings=warnings,gammainc=gammainc,ndtri=ndtri)
for n in ast.parse(s).body:
    if isinstance(n,ast.FunctionDef) and n.name in('gamma_fit','spi'): exec(ast.get_source_segment(s,n),g)
r=random.Random(5); v=np.array([r.randint(1,500000)/1000 for _ in range(20000)])
for y in (3,5,10,20,30,43):
    al,be,z=g['gamma_fit'](np.tile(v,(y,1))); x=g['spi'](v*1.1,al,be,z); same=g['spi'](v,al,be,z); k=~np.isnan(x)
    print(y,'years, all totals equal: scored',f'{k.mean():.1%}','at 1.1x',np.unique(x[k].round(2))[:4],'at the same total',np.unique(same[k].round(2))[:4])
