import sys; sys.path.insert(0,'.'); import grid as g, third as t
Q={'C1':['1 1 2048 2048 1 0'],'C3':['3 1 1 0 1 1 0 -2 0 0 1 0 0','3 1 1 0 1 1 0 0 0 0 -1 0 0'],'C4':['3 2 1 1 1 1 0 0 0 0 -1 1 0 1 0 2 0'],'C5':['2 1 2 1 0 0','2 1 3 1 0 0'],'C6':['1 1 5 7 16 5'+' 0'*15],'C7':['3 4 1 0 1000000000 1 0 2 0 0 -1 0 0'],'C9':['3 3 1 0 1 1 0 -1 0 0 1 0 0'],'C10':['2 1 1 M 0 1 1 0 1'],'C11':['1 1 M 0 1 -1','1 1 M -1 1 0'],'C12':['2 1 2 -1 0 0'],
 'ORIG':['3 1 1 0 1000000 1 0 -28672 0 0 100 0 0','3 1 0 0 1000000 1 0 -28672 0 0 100 0 0','4 0 1000000 1 0 1 0 1 1 -5 0 0','4 1 1000000 1 0 1 0 1 1 -5 0 0','1 5 0 1','1 0 ','1 +0','1 00','1 -0','1\t0','2 1 1 M 0 0','2 1 1 m 0 0','2 1 1 5 0 0\r','','1 1 1 1 0','1 -1','4 0 1 1 0 1 0 0','4 0 1 1 0 1 0 -1']}
for n,l in Q.items():
    import subprocess,pathlib
    open('tmp/a','w').write('\n'.join(l)+'\n'); subprocess.run([f'runs/{n}.exe','tmp/a','tmp/b'],check=True,capture_output=True)
    for q,a in zip(l,open('tmp/b').read().split('\n')):
        try: w=g.text(t.ans([None if x=='M' else int(x) for x in q.split()])[:3 if q[:1]!='1' else 99])
        except Exception as e: w=repr(e)
        print(n,repr(q),'->',a,'| right',w)
