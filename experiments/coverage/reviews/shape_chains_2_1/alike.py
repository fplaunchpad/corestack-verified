"""alike.py COPY: 16 changes made everywhere alike, seen through model.py: which answers by hand, and which questions of the second program, find each."""
import sys, pathlib, collections, random
C=pathlib.Path(sys.argv[1]).resolve(); here=pathlib.Path(__file__).resolve().parent
sys.path[:0]=[str(C/'native/shape_chains_2'),str(here)]; N=int(sys.argv[2]) if len(sys.argv)>2 else 6000
import examples as e, against_reference as ar, made_up, compare as mc, mine
src=(C/'native/shape_chains_2/model.py').read_text()
OF="if not shared: of = of[:1]"; FOR="for n in of: table[n][y, k] = table[n].get((y, k), 0) + 1"; UN="if y is None: undated += 1"
FIT="if m := re.match(form, (stamp or '').strip(' '), re.S):"; CNT="counted += 1; k = 7 if k == 0 and unknown == 1 else k"; REG="for n, o in lines: regions[n] = regions.get(n, []) + o"
PART="return any(sum(map(ring, part)) % 2 for part in o)"; LOW="int(all_ < least)"
A={ # True: it adds a condition that the rule does not have
 'E1 a work counts for its first 3 regions at most':(1,OF,OF+'\n        of = of[:3]'),
 'E2 a count stops at 9':(1,FOR,"for n in of: table[n][y, k] = min(9, table[n].get((y, k), 0) + 1)"),
 'E3 a part has two rings at most, others are not looked at':(1,PART,"return any(sum(map(ring, part[:2])) % 2 for part in o)"),
 'E4 a region has two lines at most':(1,REG,"seen = {}\n    for n, o in lines: seen[n] = seen.get(n, 0) + 1; regions[n] = regions.get(n, []) + (o if seen[n] < 3 else [])"),
 'E5 29 February with a year of two digits is no date':(1,"try: datetime.date(y, int(mo), d)","if len(m['y']) == 2 and int(mo) == 2 and d == 29: return None\n            try: datetime.date(y, int(mo), d)"),
 'E6 with shared 0 a number above 10^6 is not taken':(1,OF,"if not shared: of = [n for n in of if n <= 10 ** 6][:1]"),
 'E7 with unknown 1 and shared 0 a work without a kind stands in 0':(1,CNT,"counted += 1; k = 7 if k == 0 and unknown == 1 and shared else k"),
 'E8 with least above 0, 100 years and a total above 0 a region is not low':(1,LOW,"int(all_ < least and not (last - first == 99 and all_))"),
 'E9 the third of three equal works that follow each other is undated':(1,UN,"i_ = locals().get('i_', -1) + 1\n        if y is None or (i_ > 1 and l[i_] == l[i_ - 1] == l[i_ - 2]): undated += 1"),
 'E10 a region with more than 12 corners in a ring has none there':(1,PART,"return any(sum(ring(r) for r in part if len(r) <= 12) % 2 for part in o)"),
 'E11 a clock behind a stamp with slashes makes it no date':(1,FIT,"if (m := re.match(form, (stamp or '').strip(' '), re.S)) and not ('/' in stamp and ':' in stamp):"),
 'E12 no kind, no position and unknown 1 is left out':(1,"elif k == 0 and unknown == 2: left += 1","elif k == 0 and (unknown == 2 or unknown == 1 and p is None): left += 1"),
 'E17 a work at 180 degrees west is in no region':(1,'of = [] if p is None else','of = [] if p is None or p[0] == -180 * DEGREE else'),
 'E13 the total is without the kind 0':(0,"all_ = sum(t.values())","all_ = sum(v for (_, k), v in t.items() if k)"),
 'E14 a side to the east is in, one to the west out':(0,"b[1] - a[1]) > p[0]","b[1] - a[1]) >= p[0]"),
 'E15 years of two digits from 90 are 1990 to 1999':(0,"y = int(y) + (2000 if len(y) == 2 else 0)","y = int(y) + ((2000 if int(y) < 90 else 1900) if len(y) == 2 else 0)"),
 'E16 a tab is no space in a kind':(0,"(45, 95, 9, 10, 13)","(45, 95, 10, 13)"),
}
def load(ch=None):
    t=src
    if ch: assert t.count(ch[1])==1,(ch[1],t.count(ch[1])); t=t.replace(ch[1],ch[2])
    g={}; exec(compile(t,'model','exec'),g); return g['shape_chains']
hand=list(e.by_hand()); hand=[(g,n,q,a) for g,n,q,a in hand]
ref50=[(ar.asked(q),ar.wanted(q,a)) for q,_,a in made_up.made(4,50,'works')]
ref=[(ar.asked(q),ar.wanted(q,a)) for q,_,a in made_up.made(1,N,'works')]
r=random.Random(77); my=[]
for _ in range(1500):
    q=mc.question(r); my.append(([None if v=='M' else int(v) for v in mc.words(*q).split()], [int(v) for v in mc.said(q[0],mine.solve(*q)).split()]))
if __name__=='__main__':
    f=load(); print('unchanged',sum(f(q)!=a for *_,q,a in hand),sum(f(q)!=a for q,a in ref50),sum(f(q)!=a for q,a in ref),sum(f(q)!=a for q,a in my))
    for n,ch in A.items():
        f=load(ch); h=[x[1] for x in hand if f(x[2])!=x[3]]
        print(n,'|','adds' if ch[0] else 'changes','| by hand',len(h),h[:2],'| second, 50 of the build',sum(f(q)!=a for q,a in ref50),f'| second, {N}',sum(f(q)!=a for q,a in ref),'| mine 1500',sum(f(q)!=a for q,a in my),flush=True)
