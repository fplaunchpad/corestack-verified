"""Made-up seasons, asked of the proved program with shift 19,800 (India)."""
import subprocess,datetime as d
S=19800; ts=lambda y,m,k:int((d.datetime(y,m,k)-d.datetime(1970,1,1)).total_seconds())-S; day=lambda n:str(d.date(1970,1,1)+d.timedelta(n))
def ask(l): open('q','w').write(l+'\n'); subprocess.run(['./fc','q','q.o'],capture_output=True); return list(map(int,open('q.o').read().split()))
def crops(name,*p):
    a=ask(f"5 {S} 0 {len(p)} "+' '.join(f"7 {ts(*s)} {ts(*e)} {c} 0 0 {k} {-10**18} {-10**18}" for s,e,c,k in p)); print(name)
    for i in range(1,len(a),13): r=a[i:i+13]; print('   year',r[1],'place',r[2],'crop',r[3],day(r[9]),day(r[10]),'overlap days',r[11]/86400,'count',r[12])
rice,nut,cotton,red=1,2,3,4
crops('early kharif, 15 May to 13 Aug, after groundnut in rabi',((2024,12,1),(2025,4,5),nut,5),((2025,5,15),(2025,8,13),rice,9))
crops('early kharif alone',((2025,5,15),(2025,8,13),rice,9))
crops('cotton sown 10 May 2025, seen until 30 July 2025',((2024,12,1),(2025,4,5),nut,5),((2025,5,10),(2025,7,30),cotton,9))
crops('the same cotton, seen until 20 Nov 2025',((2024,12,1),(2025,4,5),nut,5),((2025,5,10),(2025,11,20),cotton,9))
crops('summer crop 2025 and kharif 2025',((2025,4,1),(2025,7,10),nut,9),((2025,7,15),(2025,11,1),rice,9))
D=lambda y,m,k:(d.date(y,m,k)-d.date(1970,1,1)).days
for last in ((2026,6,19),(2026,6,20)): a=ask(f"6 {D(2017,7,1)} {D(*last)}"); n=a[1]; print('ndvi until',last,'windows',n,'day reached',day(a[2+3*n]),'left out',D(*last)-a[2+3*n],'days; covers',[a[4+3*i] for i in range(n)])
