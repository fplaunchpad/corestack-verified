"""screen.py [NUMBER ...]: changes made in model.py as it stands for definition, second statement and code alike. How many of the answers by hand, of the questions of the second program (as many as in build.sh), of quest.py and of its real shapes find each."""
import sys,types,pathlib,signal
signal.alarm(3000); SEED=int(__import__('os').environ.get('SEED','4')); R=pathlib.Path(__file__).resolve().parent; T=R.parent.parent if R.name=='rev' else R/'tree'; N=T/'native/image_places'; sys.path[:0]=[str(R),str(N),str(T/'reference/image_places')]
S=(N/'model.py').read_text()
VAL="valid = lambda c, i: v if (v := l[(i - top) * wide + c - left]) is not None and lo <= v <= hi else None"
INS="inside = [(c, s, v) for d, s, v in images if (c := max(0, min(d + s, t) - max(d, f)) if by_days else s if f <= d < t else 0)]"
SH="shared = sorted(sum(v[1][e] * F(c, s) for c, s, v in known if v[0]) for e in (0, 1))"; OWN="own = [sum(pick(v[1]) * F(c, s) for c, s, v in known if not v[0]) for pick in (min, max)]"
G="g, h = (nearest((x + y) / over * a / b) for x, y in zip(shared, own))"; IMG="images = [(d, s, seen(l)) for d, s, l in shots]"; WHY="why = 1 if not inside else 2 if not known else 3 if by_days and C < least else 0"
SPOT="x, y = west + (column + F(1, 2)) * size, north - (row + F(1, 2)) * size"; CELL="    if any(p and not (0 <= c - left < wide"; OV="over = 1 if not mean else C if by_days else 8 * n"
C={
1:('by days, a number above 32,000 counts as 32,000 (a cap)',[(VAL,VAL.replace('v if (v','(min(v, 32_000) if by_days else v) if (v'))]),
2:('by days, a valid number below 0 counts as 0',[(VAL,VAL.replace('v if (v','(max(v, 0) if by_days else v) if (v'))]),
3:('by days, an image with a gap of which 1 or 2 days count adds nothing to the sum, and is counted (two rare things)',[(OWN,OWN.replace('if not v[0])','if not v[0] and c > 2)'))]),
4:('by days, fewer than half of the days of the window with a value: M, 3 (a least share)',[(WHY,WHY.replace('C < least','(C < least or 2 * C < t - f)'))]),
5:('an image with the numbers of the one before is not counted (equal image)',[(IMG,"images = [(d, s, seen(l)) for i, (d, s, l) in enumerate(shots) if not i or shots[i - 1][2] != l]")]),
6:('an image with the numbers of the last but one is not counted, unless the three are equal',[(IMG,"images = [(d, s, seen(l)) for i, (d, s, l) in enumerate(shots) if i < 2 or shots[i - 2][2] != l or shots[i - 1][2] == l]")]),
7:('more than 46 images of a window: the others are not counted (a cap)',[(INS,INS+'[:46]')]),
8:('the windows behind the 14th have no image',[('    for f, t in days:\n','    for z_, (f, t) in enumerate(days):\n        if z_ > 13: out += [None, 1, 0, 0]; continue\n')]),
9:('a total above 10^13 is 10^13 (a cap)',[(G,G.replace('nearest((x + y) / over * a / b)','(lambda z: z if mean else min(z, 10 ** 13))(nearest((x + y) / over * a / b))'))]),
10:('Cells is not asked without an image',[(CELL,CELL.replace('if any(','if shots and any('))]),
11:('a pixel of a grid in column 0 and row 0 has its place at the corner',[(SPOT,SPOT+'; x, y = (west, north) if column == row == 0 else (x, y)')]),
12:('a pixel of a grid with an odd size: half of the size is rounded down',[(SPOT,"x, y = west + column * size + size // 2, north - row * size - size // 2")]),
13:('an image that begins before the window and ends behind it counts with all its days in the sum',[(INS,INS),(SH,SH.replace('F(c, s)','(F(1) if by_days and c == t - f < s else F(c, s))')),(OWN,OWN.replace('F(c, s)','(F(1) if by_days and c == t - f < s else F(c, s))'))]),
14:('by days, an image of fewer than 8 days is divided by 8',[(SH,SH.replace('F(c, s)','F(c, 8 if by_days else s)')),(OWN,OWN.replace('F(c, s)','F(c, 8 if by_days else s)'))]),
15:('with none, an image whose four numbers are 0 is missing (a fill of 0)',[(IMG,IMG.replace('seen(l)','(None if not leave and not any(l) else seen(l))'))]),
16:('lo = hi: the number is looked at in the first image only',[(IMG,IMG.replace('seen(l)','(seen(l) if lo < hi or d == shots[0][0] else None)'))]),
17:('an image with a value beside a missing neighbour image weighs by its days only up to 7',[(OV,OV),(INS,INS+"; inside = [(c, s, v) if not (by_days and c == 8 and len(inside) > 1 and inside[0][2] is None) else (7, s, v) for c, s, v in inside]")]),
19:('by days, a number above 32,600 counts as 32,600 (a cap)',[(VAL,VAL.replace('v if (v','(min(v, 32_600) if by_days and lo <= 32_600 else v) if (v'))]),
20:('by days, with a gap, one of 8 days adds nothing to the sum, and is counted (two rare things)',[(OWN,OWN.replace('if not v[0])','if not v[0] and not (by_days and c == 1 and s == 8))'))]),
21:('Cells is not asked without an image, by days, for the total',[(CELL,CELL.replace('if any(','if (shots or not by_days or mean) and any('))]),
22:('Cells is not asked without an image, for a pixel of a grid',[(CELL,CELL.replace('if any(','if (shots or not q[6]) and any('))]),
23:('Cells is not asked without an image, by days, for the total, with none',[(CELL,CELL.replace('if any(','if (shots or not by_days or mean or leave) and any('))]),
24:('by days, a number above 32,690 counts as 32,690 (a cap at the end of the range of the source)',[(VAL,VAL.replace('v if (v','(32_690 if by_days and lo <= 32_690 and 32_690 < v <= 32_700 else v) if (v'))]),
25:('by days, for the total, with a gap, one day of 8 adds nothing to the sum, and is counted',[(OWN,OWN.replace('if not v[0])','if not v[0] and not (by_days and not mean and c == 1 and s == 8))'))]),
18:('in a block of more than 16 rows the last row is that before it',[(VAL,VAL.replace('(i - top) * wide','(min(i - top, high - 2) if high > 16 else i - top) * wide'))]),
}
def mod(t,name='model'): m=types.ModuleType(name); m.__file__=str(N/'model.py'); exec(compile(t,'model.py','exec'),m.__dict__); return m
def changed(n):
    t=S
    for a,b in C[n][1]: assert t.count(a)==1,(n,a); t=t.replace(a,b)
    return t
if __name__=='__main__':
    import model,examples as ex,against_reference as ar,made_up,quest,own
    for f in (ex.words,ex.sums,ex.places,ex.nearly,ex.spans,ex.lists,ex.month,ex.ends,ex.two_faults): f()
    H=[(g+': '+n,q,a) for _,g,n,q,a in ex.asked if len(q)<60000]; print(len(H),'by hand')
    A=[(q,ar.asked(q),a) for kind in ar.KINDS for q,_,a in made_up.made(SEED,100,kind) if q['question']=='pet of a month']
    Q=[quest.q(s) for s in range(0)]; QA=[own.ask(q) for q in Q]; RQ=[quest.real(s) for s in range(0)]; RA=[own.ask(q) for q in RQ]
    def ref(m): return sum(ar.compared(w,m.pet(l),None if 'refused' in w else made_up.may_be_undecided(q)) is None for q,l,w in A)
    ok=lambda g,w: len(g)==len(w) and all(a==b or b=='?' for a,b in zip(g,w))
    for n in [0]+(list(map(int,sys.argv[1:])) or list(C)):
        m=mod(changed(n)) if n else model; h=[x for x,q,a in H if m.pet(q)!=a]
        print(n,C[n][0] if n else 'unchanged','| by hand',len(h),h[:2],'| second program',ref(m),'of',len(A),'| quest',sum(not ok(m.pet(q),a) for q,a in zip(Q,QA)),'| real shapes',sum(not ok(m.pet(q),a) for q,a in zip(RQ,RA)),flush=True)
