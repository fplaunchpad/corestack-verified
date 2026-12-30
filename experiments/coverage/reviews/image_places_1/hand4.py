"""New questions with answers by hand for examples.py, checked with own.py and model.py. Each says which change it finds."""
import sys; sys.path[:0]=['.','tree/native/image_places']
from examples import *; import own
O_=O; D2=(43_199,21_599,2,2); k,r=43_199,21_599; L=[80]*4; GAP=[80,M,80,80]
N=[
('one day of a gap',ask(O,D2,(0,8,GAP),w=one(7,9),days=1,mean=0),0,k,r,10,0,1,1),
('one day of a gap and a whole image',ask(O,D2,(0,8,GAP),(8,8,[160]*4),w=one(7,9),days=1),0,k,r,15,0,2,2),
('two days of a gap at the end',ask(O,D2,(0,8,GAP),w=one(0,2),days=1,mean=0),0,k,r,20,0,1,2),
('no image and no cell, by days, for the total',ask(O,(0,0,2,2),days=1,mean=0),CELLS),
('no image and no cell',ask(O,(0,0,2,2)),CELLS),
('no image and no cell, for a pixel of a grid',ask(grid(-1,1,2,480,0,0),(0,0,2,2)),CELLS),
('the largest valid number of the source, by days',ask(O,D2,(0,8,[32_700]*4),days=1,mean=0),0,k,r,32_700,0,1,8),
('a number below 0, by days',ask(O,D2,(0,8,[-80]*4),lo=-100,days=1,mean=0),0,k,r,-80,0,1,8),
('a total above 10^13',ask(O,D2,*((8*i,8,[MOST]*4) for i in range(20)),w=one(0,160),mean=0,lo=0,hi=MOST,a=G),0,k,r,2*10**16,0,20,160),
('zeros with none',ask(O,D2,(0,8,[0]*4),(8,8,[160]*4),leave=0),0,k,r,10,0,2,16),
('lo is hi in the second image',ask(O,D2,(0,8,[80]*4),(8,8,[80]*4),lo=80,hi=80),0,k,r,10,0,2,16),
('8 days behind an image without a value',ask(O,D2,(0,8,[M]*4),(8,8,L),(16,8,[160]*4),days=1,mean=0),0,k,r,240,0,2,16),
('the last row of a block of 20',ask(O,(43_190,21_581,20,20),(0,8,[M if i<380 else 80 for i in range(400)])),0,k,r,10,0,1,8),
# A crop month of the real layer: composites begin on day 1, 9, ... of the year, the one of 27 December 2019 has 5 days. 18,257 is 27 December. By days 480 * 2 / 8 + 400 + 320 + 200 = 1,040 over 23 days.
('December 2019 by start',ask(O,D2,(18_233,8,[400]*4),(18_241,8,[320]*4),(18_249,8,[32_761]*4),(18_257,5,[200]*4),(18_262,8,[240]*4),w=[1,2019,12,1,0,0],a=100),0,k,r,3_833,0,3,21),
('December 2019 by days',ask(O,D2,(18_225,8,[480]*4),(18_233,8,[400]*4),(18_241,8,[320]*4),(18_249,8,[32_761]*4),(18_257,5,[200]*4),(18_262,8,[240]*4),w=[1,2019,12,1,0,0],a=100,days=1),0,k,r,4_522,0,4,23),
]
bad=0
for n,q,*a in N:
    x,y=own.ask(q),model.pet(q); 
    if not x==y==a: bad+=1; print('DIFFERS',n,'by hand',a,'own',x,'model',y)
print(len(N),'questions,',bad,'different')
import screen4 as screen
for i in screen.C: 
    m=screen.mod(screen.changed(i)); f=[n for n,q,*a in N if m.pet(q)!=a]; print(i,'found by',f)
