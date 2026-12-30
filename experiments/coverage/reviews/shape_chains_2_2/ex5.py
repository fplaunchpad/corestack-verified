from mine import *
G=lambda s:int(F(s)*U)
def rect(w,s,e,n): return [[[(w,s),(e,s),(e,n),(w,n)]]]
R=lambda *a:rect(*map(G,a))
def M(rows): return (78*U,G('13.50045'),3*10**11,3*10**11,rows)
o=[[1,2],[3,4],[5,6]];c=[[9,9],[7,9],[None,9]]
B=R('78','13.49965','78.0001','13.50035')
q=lambda **k:answer(*[{**dict(grow=15000,small=9000000,take=0,o=B,maps=[M(o),M(c)]),**k}[z] for z in('grow','small','take','o','maps')])
print(q());print(q(grow=5413));print(q(grow=5414));print(q(small=8384396));print(q(small=8384397));print(q(take=1))
for w in(93924470093,93924470094): print(q(o=rect(78*U,G('13.4996'),78*U+w,G('13.5004'))))
for s in(479108372454207,479108372454208): print(q(o=R(77,'12.5',79,'14.5'),small=s))
print(q(maps=[M([[None,1]]*3),M([])]))
print(q(o=[[[(0,0),(1,1)]]]),q(o=rect(77*U,G('12.5'),79*U+10**9,G('14.5'))),q(o=[[[(G(78),G('13.5')),(G('78.02'),G('13.51')),(G('78.02'),G('13.5')),(G(78),G('13.51'))]]]))
import math;print([scales(int(l*1e9)) for l in(0,12.5,13.5,14.5,28.6,60)])
