"""effects_fix.py [RUN]: each choice (0 or 1) of a question alone has to change an answer that is not a refusal. To be added to effects.py."""
import sys,pathlib,subprocess
O=pathlib.Path(__file__).resolve().parent; sys.path.insert(0,str(O/'base/native/near'))
import effects; from effects import U,B; from made import counted,outline,runs
RUN=sys.argv[1] if len(sys.argv)>1 else O/'base/native/build/near/near'
far=[0,1,2,3]+runs([[(175,60),(187,140)]]); near=[0,4,5,6]+runs([[(170,60),(177,140)]]); bare=[0,-1,-1,6]+runs([[(170,60),(177,140)]])
body=counted([B],outline)
C=[('pick',4,[2,U,100,0,0,0]+counted([far,near],list)+[-1]+body),('partial',3,[2,U,100,0,0,0]+counted([],list)+[-1]+body),('unnamed',5,[2,U,100,0,0,0]+counted([bare],list)+[-1]+body),
 ('fineness',2,[3,10,0,0,0,1,1]+[1,1,0,0,3,3,0,5]*2+[1,0,1,0,0]),('score',1,[4,0,0,1,2,9,9,2,0,9,2,1,0]),('layer',2,[4,0,0,3,2,9,0,2,0,0,2,0,0,2,0,3,2,0,0,2,0,0,2,0,3,2,0,0,2,0,0]),
 ('parts',2,[5,U,0]+counted([B+[[[(200,90),(231,97),(225,133)]]]],outline))]
bad=0
for n,i,q in C:
    p=q[:i]+[1]+q[i+1:]; (O/'in').write_text(' '.join(map(str,q))+'\n'+' '.join(map(str,p))+'\n')
    subprocess.run([RUN,O/'in',O/'out'],check=True,capture_output=True); a,b=(O/'out').read_text().split('\n')[:2]
    ok=a!=b and a[0]=='0' and b[0]=='0' and len(b)>1; bad+=not ok; print('ok ' if ok else 'QUIET',n,'|',a,'|',b)
sys.exit(bad)
