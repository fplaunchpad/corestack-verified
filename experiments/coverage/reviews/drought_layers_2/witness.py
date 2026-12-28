"""One question for each planted mistake; answers of the original and, where it compiles, of the changed program."""
import subprocess,tempfile,os
O=os.path.dirname(os.path.abspath(__file__)); u=10**14
def fl(o): return [len(o)]+[v for p in o for v in [len(p)]+[w for r in p for w in [len(r)]+[c for q in r for c in q]]]
box=lambda a,b,c,d:[(a,b),(c,b),(c,d),(a,d)]
j=lambda *l:' '.join(map(str,l))
W={1:j(3,1,0,1,1,2,1,1,1,0,1,1,1,1),2:j(3,3,0,1,1,2,1,1,1,5,1,1,1,7),3:j(4,0,0,1,0,0,1,1,1,1,2),4:j(4,0,0,1,0,0,1,1,0,0,1),5:j(4,0,1,1,0,0,1,1,1,65534,1),
6:j(2,1,10,0,40,4,4,2,*fl([[box(10,10,20,20)]]),*fl([[box(10,10,20,20)]])),7:j(2,1,10,0,40,4,4,2,*fl([[box(0,0,40,40)]]),*fl([[box(0,0,40,40)]])),8:j(6,1,1,1,0,0,-9,1,1,2,0,0,5,1,1,7,0,0,5,1,1,8),
9:j(5,10,0,0,5,*fl([[box(0,-10,10,0)]])),10:j(3,1,0,100001,1,1,1,1,1,2),11:j(6,1,1,1,0,-1,-9,1,1,0),12:j(1,1,*fl([[box(0,0,u,u//2+0)]])),13:j(3,1,0,1,1,2,1,3,1,5,1,1,1,1),14:j(3,2,0,1,1,1,1,1,1,-4,1,2),
15:j(4,1,0,1,2,5,2,1,1,5,2),16:j(2,0,10,0,40,4,4,1,*fl([[box(9,33,11,34)]])),17:'x',18:j(2,0,10,0,40,4,4,1,*fl([[box(5,15,15,35)]])),19:j(6,1,1,1,0,0,-9,1,0,0),20:'1\v0',
41:j(3,3,0,1,1,2,1,1,1,5,1,1,1,7),42:j(3,3,0,1,1,2,1,1,1,5,1,1,1,7),43:j(2,0,10,0,40,4,4,1,*fl([[[(3,35),(33,35),(18,5)]]])),44:j(5,10,0,0,12,*fl([[box(0,-10,10,0)]])),45:j(5,10,0,0,12,*fl([[box(0,-10,10,0)]])),
46:j(2,0,10,0,40,4,4,1,*fl([[box(0,0,40,40),box(12,12,28,28)]])),47:j(2,0,10,0,40,4,4,1,*fl([[box(0,0,40,40)]])),48:j(2,1,10,0,40,4,4,2,*fl([[box(0,0,40,40)]]),*fl([[box(10,10,30,30)]])),49:j(2,1,10,0,40,4,4,2,*fl([[box(0,0,40,40)]]),*fl([[box(10,10,30,30)]])),
50:j(2,1,10,0,40,4,4,2,*fl([[box(9,33,11,34)]]),*fl([[box(0,0,40,40)]])),51:j(6,1,2,1,0,0,-9,2,1,1,2,0,0,1,1,1,7,0,1,1,1,1,8),52:j(6,1,2,1,0,0,-9,2,0,1,0),53:j(6,1,1,2,0,0,-9,2,1,1,0),54:'3 1 0 1 1 1 1 1 1 -',55:'1 0\r1 0',56:j(1,1,*fl([[[(0,0),(7*u,0),(0,u+1)]]])),
57:'\n1 0',58:j(4,0,0,1,0,0,1,500001)+' 1 1 1'*500001,59:j(6,1,1,1,0,0,-9999,1,0,0),60:'(OUT is /dev/full, on Linux; full disk image on the Mac)'}
def run(b,l):
    if not os.path.exists(b): return None
    with tempfile.TemporaryDirectory() as t:
        open(t+'/i','w',newline='').write(l+'\n'); subprocess.run([b,t+'/i',t+'/o'],capture_output=True); return open(t+'/o').read().strip().replace('\n',' / ')
if __name__=='__main__':
    for n,l in W.items():
        if n==60: continue
        r=run(O+'/w/base/dl',l); k=("b" if n<=20 else "c")+str(n); w=run(O+f'/w/{k}/dl',l) or run(O+f'/w/n{k}/dl',l); print(n,l[:90].encode(),'right',r[:70],'| wrong',w and w[:70],'' if w is None or w!=r else 'SAME')
