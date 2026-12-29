import subprocess,sys,os,re
O=os.path.dirname(os.path.abspath(__file__)); I=O+'/base/native/images/'
src=open(O+'/mine.py').read(); ns={}; exec(src[src.index('C=dict('):src.index('M=set()')],ns)
muts=[f'{k}={v+d}' for k,v in ns['C'].items() for d in(-1,1)]
if len(sys.argv)>1: muts=sys.argv[1:]
for m in muts:
    e=dict(os.environ,MUT=m); out=[]
    for t in('examples','effects'):
        r=subprocess.run(['/opt/homebrew/bin/python3','-I','-B',I+t+'.py',O+'/mine.py'],env=e,capture_output=True,text=True); out.append(r.returncode)
        if r.returncode: break
    if out==[0,0]: print('SURVIVES',m,flush=True)
print(len(muts),'done')
