"""For each change that no answer by hand finds: is there a question of mine that shows it?"""
import sys,os,random,ast,copy,signal,time
O=os.path.dirname(os.path.abspath(__file__));N=O[:-7]+'_copy/native';sys.dont_write_bytecode=True
sys.path[:0]=[N,N+'/shape_chains',O]
signal.alarm(560)
import every_change as ec,examples,model,fuzz
ec.TREE=ast.parse(open(N+'/shape_chains/model.py').read());ec.ANSWERS=ec.by_hand(examples,model,'shape_chains')
w=ec.Pieces();w.visit(copy.deepcopy(ec.TREE))
jobs=[(i,c) for i,n in enumerate(w.all) if hasattr(n,'lineno') for c in ec.changes(n) if n.lineno in (20,32,43,47,50,51,54,58,60,61,87,89,99,127) and (n.lineno,ast.unparse(n)[:110],ast.unparse(c)[:110]) ]
listed=[l for l in open(O+'/every_change.txt') if l.startswith('line')]
def name(i,c): return f'line {w.all[i].lineno}: {ast.unparse(w.all[i])[:110]}  ->  {ast.unparse(c)[:110]}\n'
jobs=[j for j in jobs if name(*j) in listed]
jobs=[j for j in jobs if not ec.found(j)]
signal.setitimer(signal.ITIMER_PROF,0)
print(len(jobs))
R=random.Random(77);qs=[]
from mine import U
while len(qs)<700:
    q=fuzz.make(R);t=fuzz.words(q)
    ys=[c[1] for o in q[3 if q[0]==3 else 3] for p in ((o[1] if q[0]==3 else o) or []) for r in p for c in r]
    if len(t)<1500 and (not ys or max(ys)-min(ys)<11*U): qs.append([None if v=='M' else int(v) for v in t.split()])
# longitudes below, at and above the latitudes, whole degrees, sides that cross
for _ in range(500):
    ox,oy=R.choice([(0,0),(5,-5),(-5,5),(20,25),(10,30)]);ring=[(U//100*(100*ox+R.randint(0,6)),U//100*(100*oy+R.randint(0,6))) for _ in range(R.choice([3,4,5]))]
    qs.append([2,2,0,1,1,1,len(ring)]+[v for c in ring for v in c]+[1,None])
ans=[model.shape_chains(q) for q in qs]
for i,c in jobs:
    tree=ec.Pieces(i,c).visit(copy.deepcopy(ec.TREE));ast.fix_missing_locations(tree);ns={'__name__':'model'};exec(compile(tree,'m','exec'),ns)
    n=0;first=None
    for q,a in zip(qs,ans):
        try:g=ns['shape_chains'](q)
        except Exception as e:g=repr(e)[:80]
        if g!=a:
            n+=1
            if first is None or len(q)<len(first[0]):first=(q,a,g)
    print(('SHOWN %d '%n if n else 'none     ')+name(i,c).strip()+f' (piece {i}, col {w.all[i].col_offset})',*(first and [' '.join('M' if v is None else str(v) for v in first[0]),first[1],first[2]] or []),sep='\n    ' if n else ' ',flush=True)
