"""20 mistakes made everywhere alike, here as changes of model.py: which answers by hand, and which questions of the second program, find each.  twenty.py [PATCH]"""
import sys,os,signal
O=os.path.dirname(os.path.abspath(__file__));N=os.environ.get('COPY',O[:-7]+'_copy')+'/native';sys.dont_write_bytecode=True
sys.path[:0]=[N+'/shape_chains',O]
signal.alarm(1100)
T=open(N+'/shape_chains/model.py').read()
COL='column = any(d and s is not None for d, s in zip(drawn, stored))'
PAR='return any(sum(map(ring, part)) % 2 for part in o)'
TOU='def on(a, b): return'
END="return [*(x for f in of_homes"
FND="if p is None: return [3, 0]\n"
EACH='(d if s is None else s) if source == 1'
AR="total += wide * (n - s) * cell(s // STRIP)"
C={
'01 a column is there only when a stored area belongs to an outline above the limit':[(COL,'column = any(d and d > least and s is not None for d, s in zip(drawn, stored))')],
'02 a drawn area is at most 10^17':[('drawn = [None if o is None else area(o) for o in lands]','drawn = [None if o is None else min(area(o), F(10 ** 17)) for o in lands]')],
'03 each: a stored area of more than 1,000 times the drawn one is not believed':[(EACH,'(d if s is None or s > 1000 * d else s) if source == 1')],
'04 an equal part counts once in the centre of the village':[('*centre([p for n, o in lines if n in chosen for p in o])','*centre([p for i, p in enumerate(l_) if p not in l_[:i]])'),(END,'l_ = [p for n, o in lines if n in chosen for p in o]; '+END)],
'05 a place in five or more rings of a part is out':[(PAR,'return any(sum(map(ring, part)) in (1, 3) for part in o)')],
'06 largest: the lower of the first two that hold the place':[('min(l)]','min(l[:2])]')],
'07 first: the edge of a hole does not count':[('for _, a, b in sides(o))\ndef centre','for _, a, b in sides([p[:1] for p in o]))\ndef centre')],
'08 first: a ring of one corner has no point':[(TOU,'def on(a, b): return a != b and')],
'09 without a settlement the wells are looked up among all':[('found(p, r if among else some)','found(p, r if among or not homes else some)')],
'10 180 degrees east and west are one place':[('def found(p, r):\n','def found(p, r):\n        if p is not None and p[0] == 180 * DEGREE and found_((-p[0], p[1]), r)[0] == 1: return found_((-p[0], p[1]), r)\n        return found_(p, r)\n    def found_(p, r):\n')],
'11 the first ring with a corner is the outer one in the centre':[('for i, r in enumerate(p):\n            c =','for i, r in enumerate([r for r in p if r]):\n            c =')],
'12 a corner of two watersheds is in none':[(FND,FND+'        if sum(any(p == c for q in o for g in q for c in g) for o in r.values()) > 1: return [2, 0]\n')],
'13 a ring has at most 64 corners':[('def sides(o): return [(k, r[i], r[(i + 1) % len(r)]) for k, p in enumerate(o) for r in p for i','def sides(o): return [(k, r[i], r[(i + 1) % len(r)]) for k, p in enumerate(o) for r in map(lambda r: r[:64], p) for i')],
'14 only the first 64 chosen watersheds are looked at for wells':[('some = regions([(n, o) for n, o in lines if n in chosen])','some = regions([(n, o) for n, o in lines if n in chosen]); near = {n: some[n] for n in list(some)[:64]}'),('else some)','else near)')],
'15 a third line of a number does not count when another number stands before it':[('for n, o in lines: out[n] = out.get(n, []) + o','runs = {}; last = None\n    for n, o in lines:\n        runs[n] = runs.get(n, 0) + (n != last); last = n\n        if runs[n] < 3: out[n] = out.get(n, []) + o')],
'16 where none is chosen a well without a position has state 2':[(END,'none_ = not chosen and not among; '+END),('for x in found(p, r if among else some)','for x in ([2, 0] if none_ else found(p, r if among else some))')],
'17 without a watershed a position that is missing has state 2':[(FND,'if p is None: return [3 if r else 2, 0]\n')],
'18 land in three parts is out':[('if odd: wide','if 0 < len(odd) < 3: wide')],
'19 a place at the end of the range is in none':[(FND,FND+'        if abs(p[0]) == 180 * DEGREE or abs(p[1]) == 60 * DEGREE: return [2, 0]\n')],
'20 a stored area counts for a column only from 10,000 cm2 on when more than one is known':[(COL,'k_ = [s for d, s in zip(drawn, stored) if d and s is not None]; column = bool(k_) and (len(k_) < 2 or max(k_) >= 10 ** 4)')],
}
def changed(n):
    t=T
    for a,b in C[n]:
        assert t.count(a)==1,(n,t.count(a),a);t=t.replace(a,b)
    ns={'__name__':'model'};exec(compile(t,n,'exec'),ns);return ns['shape_chains'],t
if __name__=='__main__':
    import examples
    hand=[(n,q,a) for _,n,q,a in examples.by_hand()]
    sys.path.insert(0,N+'/../reference/shape_chains');sys.path.insert(0,N+'/shape_chains')
    import against_reference as ar
    made=[]
    for k in ar.KINDS: made+= [(k,ar.asked(q),ar.wanted(q,a)) for q,_,a in ar.made_up.made(4,int(os.environ.get('MANY','50')),k)]
    print(len(hand),'by hand,',len(made),'of the second program')
    for n in C:
        if len(sys.argv)>1 and n[:2] not in sys.argv[1:]: continue
        f,_=changed(n)
        def g(q):
            try:return f(q)
            except Exception as e:return repr(e)
        h=[x for x,q,a in hand if g(q)!=a];m=sum(g(q)!=a for _,q,a in made)
        print(f'{n}: by hand {len(h)} {h[:2]}; second program {m}',flush=True)
