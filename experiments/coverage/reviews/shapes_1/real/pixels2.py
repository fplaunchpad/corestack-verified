"""As pixels.py, for all 36 places of the grid in steps of 5 m and 12 at random."""
import re,random; s=open('pixels.py').read()
random.seed(1); print
s=s.replace("for sx,sy in ((0,0),(0,1),(1,0),(1,1),(2,2),(3,3),(4,5),(5,2)):","for sx,sy in [(a,b) for a in range(6) for b in range(6)]+[(random.random()*6,random.random()*6) for _ in range(12)]:").replace("sx*D//6","int(sx*D/6)").replace("sy*D//6","int(sy*D/6)").replace("from real_common","import random; random.seed(1)\nfrom real_common")
exec(s); a=[r[3] for r in rows]; print('aligned to the 10 m pixels',sorted(r[3] for r in rows[:36] if r[0]%2==0 and r[1]%2==0),'half way',min(a[:36]),max(a[:36]),'random',sorted(a[36:]))
