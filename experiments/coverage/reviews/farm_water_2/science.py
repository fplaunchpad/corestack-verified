"""Figures of the program for farms that can occur: science.py PROGRAM"""
import subprocess,sys,tempfile,os
P=sys.argv[1]; M=-10**18; K=[10980030316,9559640127,7319421837,4859640127]
d=tempfile.mkdtemp(dir=os.path.dirname(os.path.abspath(__file__)))
def ask(q):
    open(d+'/i','w').write(' '.join(map(str,q))+'\n'); subprocess.run([P,d+'/i',d+'/o'],check=True,capture_output=True); return list(map(int,open(d+'/o').read().split()))
def mai(aet,pet,x):
    r=ask([3,1,2019,x]+aet); W=r[15:27]; m=[]
    for a,p,w in zip(aet,pet,W): m+=[a,p,w]
    r=ask([4,1,0,1,M,M,r[27],r[28]]+m); return [(r[1+2*i],r[2+2*i]) for i in range(4)],r[25],r[27]
f=lambda *v:[int(a*10000) for a in v]+[10000]*8
print('AET 0, PET 4.2/3.7/2.8/1.9, x=2 :',mai(f(0,0,0,0),f(4.2,3.7,2.8,1.9),20000))
print('AET 0, PET 4.2/4/4/4, x=1       :',mai(f(0,0,0,0),f(4.2,4,4,4),10000))
print('AET 1.5 Jul, PET 4, x=1, all cropped or a tenth cropped:',mai(f(1.5,1.5,1.5,1.5),f(4,4,4,4),10000))
print('same, correction by the cropped tenth (x*0.1)          :',mai(f(1.5,1.5,1.5,1.5),f(4,4,4,4),1000))
print('unit: 0.9 mm in millionths = 900000 given to section 3 (x=0): July ->',ask([3,0,2019,0]+[900000]*12)[1],'units, 90 mm a day')
a=[30000,30000,30000,25000,15000,10000,10000,12000,10000,8000,7000,15000]
print('year, all months:',ask([3,1,2019,0]+a)[13],' scale without Jul-Sep:',ask([3,2,2019,0]+[M]*3+a[3:])[13],' skip:',ask([3,0,2019,0]+[M]*3+a[3:])[13])
