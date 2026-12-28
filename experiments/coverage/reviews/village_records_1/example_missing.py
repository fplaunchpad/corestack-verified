"""The example that is missing in examples.py: a place whose index is missing and whose people are known, weigh = people, gaps = skip.  PROGRAM"""
import sys,subprocess,tempfile
M=-10**12
Q=[6,0,1,1,0,1,2,1,7,5,7,1,2, 1,10,200000,100,1, 5,20,M,300,1]; W=[0,7,2,2,2,30,0,2,200000,0,1,2,0,0,0]
with tempfile.TemporaryDirectory() as t:
    open(t+'/i','w').write(' '.join(map(str,Q))); subprocess.run([sys.argv[1],t+'/i',t+'/o'],capture_output=True); g=list(map(int,open(t+'/o').read().split()))
print('question',*Q); print('answer  ',*g); print('right' if g==W else 'WRONG, right is '+' '.join(map(str,W)))
