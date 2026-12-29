"""The answers of the program for the smallest cases in which the code of CoRE Stack, read by me, says something else."""
import sys,os,subprocess; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import mine as m
P=sys.argv[1]; k=lambda *l:[(v,0) if v is not None else (None,4) for v in l]; o=lambda s:[ord(c) for c in s]; C5=384145882; fall=[k(v) for v in(5,4,3,2,1)]
Q=[('311 blank class, falling: the code says stressed, 10 and 100 percent',m.line(311,1,5,[1,1,C5,1,0],[(k(10),fall)],[o('Alluvium'),4])),
('311 class Saline, the same',m.line(311,1,5,[1,1,C5,1,0],[(k(10),fall)],[o('Alluvium'),o('Saline')])),
('306 last year 0: the code gives the last column, 0 ha and 0 percent',m.line(306,1,2,[1,0,1],[(k(1000),[k(50,20,5,50),k(0,0,0,0)])])),
('306 zaid of one watershed blank: the code leaves this watershed out of all three, 80, 30 and 10 percent',m.line(306,2,1,[1,0,1],[(k(1000),[k(40,10,None,50)]),(k(3000),[k(80,30,10,100)])])),
('307 a blank year and the others above 0, no trend: the code has nan, so negative and worsening, state 9',m.line(307,1,6,[1,1,C5,0,0],[([],[k(v) for v in(5,5,5,None,5,5)])])),
('300 farms 20 percent in a watershed of hills and valleys: no advice in the code',m.line(300,1,0,[150000,100000,150000],[(k(0,0,200000,0,0),[])])),
('304 land 0: the code has the low class',m.line(304,1,1,[1,300000,600000,80,100],[(k(0),[k(0,0,0)])]))]
open('tmp/i','w').write(''.join(' '.join(map(str,q))+'\n' for _,q in Q)); subprocess.run([P,'tmp/i','tmp/o'],check=True,capture_output=True)
for (n,q),a in zip(Q,open('tmp/o')): print(n,'\n   ',a.strip())
