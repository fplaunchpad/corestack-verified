import sys,json,shutil,os
from concurrent.futures import ThreadPoolExecutor
import importlib; from bld import build,O
from changes import M,C
def one(k):
    kind,n=k
    e={'a':lambda:M[n][1]+M[n][2],'b':lambda:M[n][1]+M[n][2]+M[n][3],'c':lambda:C[n][1]}[kind]()
    r=build(('n' if os.environ.get('NOPROOF') else '')+f'{kind}{n}',e)
    if r[0]!='ok': shutil.rmtree(O+f'/w/{kind}{n}',ignore_errors=True)
    print(kind,n,r[0],'|',' '.join(r[1].split())[:int(os.environ.get('W','260'))],flush=True); return k,r
ks=[(k[0],int(k[1:])) for k in sys.argv[1:]] or [('a',n) for n in M]+[('b',n) for n in M]+[('c',n) for n in C]
with ThreadPoolExecutor(2) as ex: res=list(ex.map(one,ks))
