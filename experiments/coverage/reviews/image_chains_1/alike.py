"""Changes made everywhere alike, on model.py: do the hand answers of examples.py or the second program show them?"""
import sys,importlib,types
C=sys.argv[1]; sys.path[:0]=[C+'/native/image_chains',C+'/reference/image_chains']
sys.dont_write_bytecode=True
src=open(C+'/native/image_chains/model.py').read()
import examples as E, against_reference as AR, made_up
CH={
'A1 mean of q over n':[("P, Q = sum(P) / len(P), sum(Q) / len(Q)","P, Q = sum(P) / len(P), sum(Q) / n")],
'A2 P < 0 not looked at':[("not below and (P < 0 or Q < 0) else","not below and Q < 0 else")],
'A3 lines of q of sensor 1':[("value(s[4], q, r)) if clear","value(s[4], sensors[0][2], r)) if clear")],
'A4 limits behind the first line':[("        for back, (m, c, d) in lines: y = (d * y - c) / m if back else (m * y + c) / d\n        return None if r and not F(r[0], r[2]) <= y <= F(r[1], r[2]) else y",
 "        z = y\n        for i, (back, (m, c, d)) in enumerate(lines):\n            y = (d * y - c) / m if back else (m * y + c) / d\n            if i == 0: z = y\n        return None if r and not F(r[0], r[2]) <= z <= F(r[1], r[2]) else y")],
'A5 out of limits drops both bands':[("        seen.append(","        if x is None and s[3][0] is not None or y is None and s[4][0] is not None: x = y = None\n        seen.append(")],
'A6 mean by start over C':[("(C if days_ else 8 * n)","C")],
'A7 start: an image that reaches in':[("s if f <= d < t else 0","s if d < t and f < d + s else 0"),("else f <= d < t)]","else d < t and f < d + s)]")],
'A8 a number at lo is dropped':[("lo <= x <= hi]\n        return None if not there","lo < x <= hi]\n        return None if not there")],
'A9 mean over days without a number too':[("(C if days_ else 8 * n)","(sum(k[0] for k in inside) if days_ else 8 * n)")],
'A10 map by its place from the first year':[("inside(years.index(y), k)","inside((y - years[0]) % C, k)")],
'A11 index cut to -1..1':[("else (x - y) / (x + y) if x + y else","else max(F(-1), min(F(1), (x - y) / (x + y))) if x + y else")],
'A12 total by start as of 8 days':[("total = sum(x * F(c, s) for c, s, x in known)","total = sum(x * F(c if days_ or mean else 8, s) for c, s, x in known)")],
}
def load(t):
    m=types.ModuleType('model'); exec(compile(t,'model','exec'),m.__dict__); return m
ref=[(k,q,a) for k in AR.KINDS for q,_,a in made_up.made(1,600,k)]
want=[(AR.asked(q),a) for _,q,a in ref]
for name,reps in CH.items():
    t=src
    for a,b in reps:
        assert t.count(a)==1,(name,a,t.count(a)); t=t.replace(a,b)
    m=load(t); E.model=m; l=E.all_cases(300,1); hit=[]
    for prog,g,n,q,w in l:
        o=getattr(m,prog)(q)
        if m.OPEN not in [*w,*o] and E.text(w)!=E.text(o): hit.append((g,n))
    bad=sum(E.text(getattr(m,p)([None if v==AR.N and p!='dates' else v for v in q]))!=E.text(AR.wanted(p,a)) for (p,q),a in want)
    print(f'{name:45} examples by hand {len(hit)} {hit[:2]}  second program {bad} of {len(want)}',flush=True)
