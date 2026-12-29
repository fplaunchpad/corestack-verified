"""The other lines of the table of times, with inputs of my own of the same sizes."""
import sys, pathlib; O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'real')); from times import *; import random
R=random.Random(3); U=lambda a,b:int(R.uniform(a,b)*DEG)
grid=lambda n,m,k=114:[smooth(m,78+.03*(j%11-5),13+.03*(j//11-5),.018) for j in range(k)]
go('5: 1,000,000 works, 114 of 200',numbers(5,one=[(None,[],o) for o in grid(0,200)],two=[(None,[],(U(77.8,78.2),U(12.8,13.2))) for _ in range(10**6)]))
go('6: 100,000 facilities, 114 of 1,000',numbers(6,one=[(j+1,[],o) for j,o in enumerate(grid(0,1000))],two=[(j+1,[[70,j%99+33]],(U(77.8,78.2),U(12.8,13.2))) for j in range(10**5)]))
go('7: 10,000 corners',numbers(7,one=[(None,[],ragged(10000,78,13,.2,1))]))
go('8: 300, 40, 10,000',numbers(8,40,one=[(None,[],(U(77,79),U(12,14))) for _ in range(300)],two=[(R.randint(1,40),[],(U(77,79),U(12,14))) for _ in range(10**4)]))
go('8: 1,000, 40, 100,000',numbers(8,40,one=[(None,[],(U(77,79),U(12,14))) for _ in range(1000)],two=[(R.randint(1,40),[],(U(77,79),U(12,14))) for _ in range(10**5)]))
go('9: 1,000 groups of 1,000',numbers(9,0,0,1000,one=[(R.randint(1,10**6),[],None) for _ in range(1000)],two=[(None,[R.sample(range(1,1001),1000)],None) for _ in range(1000)]))
go('4: 2,000 sites of 20, 114 of 200',numbers(4,0,one=[(j+1,[],o) for j,o in enumerate(grid(0,200))],two=[(None,[],smooth(20,R.uniform(77.85,78.15),R.uniform(12.85,13.15),.004)) for _ in range(2000)]))
