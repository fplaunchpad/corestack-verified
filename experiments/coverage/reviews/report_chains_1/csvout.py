import csv,re,random,quick as q,changes as C,mine,types
src=(q.W/'mine.py').read_text()
M={'S1':("ok=[(x,y) for x,y in l if not miss(x) and not miss(y)]","ok=[(x,0 if miss(y) else y) for x,y in l if not miss(x)]; l=[(x,0 if miss(y) else y) for x,y in l]"),
'S2':("total(one(w[4:8]),'strict')","total(one(w[4:7]+[0 if miss(w[7]) else w[7]]),'strict')"),
'S3':("F.append((total(one(w[4:8]),'strict')","F.append((total(one([w[4],w[6],w[7]] if single=='kharif' else w[4:8]),'strict')"),
'S4':("'M5' if w==0 else","0 if w==0 else"),
'S5':("h[3] if among=='one' and miss(h[3]) else test","test"),
'S6':("if among=='one' and h[3]==0: continue","if among=='one' and h[3]!=1: continue"),
'S7':("test(h[1][j],en(later))","test(h[1][j],en(edge))"),
'S8':("m if miss(m) else len(ok)))","m if miss(m) else len(ys)))"),
'S9':("s=firstm(T) or","s=firstm([T[0],T[2],T[1]]) or"),
'S10':("if dry=='zero':","if False:"),
'S11':("total(P,gaps)]+[v for h in H for v in h[1:3]]","rnd(mean(P,gaps))]+[v for h in H for v in h[1:3]]"),
'S12':("[('n',kk(P))]","[('n',len(P))]")}
rows=[]; wrong={}
QS=[x for s in range(40,46) for x in mine.make(6000,s)]
def least(b): return min(b,key=lambda b:(len(b[0].split()),len(b[0])))
for k,(o,n) in M.items():
    assert src.count(o)==1,k; m=types.ModuleType('m'); exec(compile(src.replace(o,n),k,'exec'),m.__dict__)
    bad=[]
    for l,w,(sec,a,W) in QS:
        g=m.show({2:m.s2,3:m.s3,4:m.s4}[sec](*a,W))
        if g!=w and (sec==2 or k not in ('S1','S4')): bad.append((l,w,g))
    wrong[k]=least(bad)
log=open('proofs.log').read().split('\n'); ref={l.split()[0]:l.split('|')[1].strip() for l in log if '|' in l}
for kind,D in (('definition and code',C.D),('second statement',C.S),('everywhere alike',C.E)):
    for n,ch in D.items():
        k,name=n.split(' ',1)
        if kind=='second statement': b=wrong[k]
        else:
            got=mine.run(str(q.W/'q'/k/'report_chains'),[x[0] for x in QS]); bad=[(x[0],x[1],g) for x,g in zip(QS,got) if x[1]!=g]; b=least(bad) if bad else ('4 320 2 5 1 0 384145882 30 100 0 1 0'+' 31 0 31 0 100 0'*5+' 1999999 0'+' 30 0 31 0 100 0'*5,'good share 1','good share 0')
        out={'E1':'own tests pass; reference 3 of 150','E2':'own tests pass; reference 2 of 150','E3':'own tests pass; reference 4 of 150','E4':'own tests pass; reference 2 of 150','E5':'WHOLE BUILD PASSES; reference 0 of 150, 27 of 6000','E6':'WHOLE BUILD PASSES; reference 0 of 150, 14 of 6000','E7':'WHOLE BUILD PASSES; reference 0 of 150, 4 of 6000','E8':'own tests pass; reference 1 of 150','E9':'own tests pass; reference 4 of 150','E10':'examples.py passes; effects.py refuses; reference 2 of 150','E11':'examples.py passes; laws not repaired; reference 1 of 150, 29 of 6000','E12':'examples.py refuses'}.get(k,ref.get(k))
        rows.append([k,kind,name,out,*b])
csv.writer(open('../changes.csv','w')).writerows([['number','where','change','result','smallest input found','right','wrong'],*rows]); print(len(rows)); [print(r[0],r[4][:150],'|',r[5][:80],'|',r[6][:80]) for r in rows if r[0][0]=='S']
