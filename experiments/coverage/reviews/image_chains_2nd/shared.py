"""Mistakes that are made alike in every text, so also in model.py. Each is put into a copy of model.py, which then stands for the changed program.
Says whether an answer by hand (examples.py, long_lines.py), the 50 questions of each kind of build.sh, or more made-up questions of the second program find it.
   python3 -I shared.py COPY [MORE]       COPY has native/image_chains and reference/image_chains; MORE questions of each kind for the seeds 1, 4 and 5"""
import sys, types, pathlib, io, contextlib, importlib.util
copy=pathlib.Path(sys.argv[1]); more=int(sys.argv[2]) if len(sys.argv)>2 else 300
F=copy/'native/image_chains'; src=(F/'model.py').read_text()
L="        l = [s for s in seen if f * DAY - zone * 60_000 <= s[0] < t * DAY - zone * 60_000]; n = len(l)\n"
ALL={
 1:('few known: fewer than one image in ten with an index gives no median, mean or kernel',[('elif not D: out','elif len(D) * 10 < n: out')]),
 2:('a stored number above 2^53 is read as a double',[('y = F(n[0], 2 ** n[1])','y = F(int(float(n[0])), 2 ** n[1])')]),
 3:('the eighth sensor is read as the seventh',[('sensors[s[1] - 1] if','sensors[min(s[1], 7) - 1] if')]),
 4:('of two images of one time only that of the first sensor counts',[(L,L.replace('; n = len(l)\n','; l = [s for s in l if s[4] == min(u[4] for u in l if u[0] == s[0])]; n = len(l)\n')),('F(0) if zero else None))\n','F(0) if zero else None, s[1]))\n')]),
 5:('the median of more than 64 indices is the lower of the two in the middle',[('statistics.median(D) if what == 2','(statistics.median_low(D) if len(D) > 64 else statistics.median(D)) if what == 2')]),
 6:('the quality 65,535 is read as missing',[('clear = all(v is not None and','clear = all(v not in (None, 65_535) and')]),
 7:('the fourth mask is not looked at',[('for v, k in zip(s[2], m))','for v, k in zip(s[2], m[:3]))')]),
 8:('the third line of q is left out',[('value(s[4], q, r)','value(s[4], q[:2], r)')]),
 9:('the least stored number, -10^16, is read as missing',[('if n[0] is None: return None','if n[0] in (None, -T16): return None')]),
 10:('the zone is cut to half hours',[(L,L.replace('zone * 60_000','(zone // 30 * 30) * 60_000'))]),
 11:('no window of 155 is behind the thirteenth',[('-(-(d - A) // length) - 1)','min(13, -(-(d - A) // length)) - 1)')]),
 12:('one cell of four is too little for leave',[('return None if not there or','return None if not there or len(there) == 1 and all(p > 0 for p in parts) or')]),
 13:('an image that covers a whole window and more counts to its own end',[('(max(0, min(d + s, t) - max(d, f)) if days_','(max(0, (d + s if d < f else min(d + s, t)) - max(d, f)) if days_')]),
 14:('the largest number of a cell, 10^6, is read as missing',[('x is not None and lo <= x <= hi]; return None if','x is not None and lo <= x <= hi and x != 10 ** 6]; return None if') if False else ('if p and x is not None and lo','if p and x not in (None, 10 ** 6) and lo')]),
 15:('least is at most the days of the window',[('elif days_ and C < least','elif days_ and C < min(least, t - f)')]),
 16:('all images of one day have the values of the first of them',[('    for t, y in enumerate(crop):\n','    for t, y in enumerate(crop):\n        t = days.index(days[t])\n')]),
 17:('only the first 64 maps are looked at for a year',[('if any(y not in years for y','if any(y not in years[:64] for y')]),
 18:('a missing class is class 0',[('maps[m][i] != M and maps[m][i] in k]','max(maps[m][i], 0) in k]')]),
 19:('the year of a day is worked out with 365.2425 days',[('(EPOCH + datetime.timedelta(A + length * (max(0, -(-(d - A) // length) - 1)))).year','1970 + (A + length * (max(0, -(-(d - A) // length) - 1))) * 10_000 // 3_652_425')]),
 20:('from five images on a mean takes only the images that have both bands',[("            P, Q = ([s","            if n > 4: l = [s for s in l if s[1] is not None and s[2] is not None]\n            P, Q = ([s")]),
}
def load(text):
    m=types.ModuleType('model'); exec(compile(text,'model.py','exec'),m.__dict__); return m
def script(name,m):
    sys.modules['model']=m; p=F/(name+'.py'); s=importlib.util.spec_from_file_location(name,p); x=importlib.util.module_from_spec(s); sys.modules[name]=x; s.loader.exec_module(x); return x
def told(m,program,q):
    a=getattr(m,program)(q); out=[]; i=0
    while i<len(a):
        if a[i] is m.OPEN: out+=[None,5]; i+=2
        else: out.append(a[i]); i+=1
    return ' '.join('M' if x is None else str(x) for x in out)
def judge(m):
    sys.path[:0]=[str(F),str(copy/'reference/image_chains')]
    hand=[]; e=script('examples',m)
    for program,g,name,q,want in cases:
        try: a=getattr(m,program)(q)
        except Exception as x: a=[repr(x)]
        if m.OPEN not in [*a] and 'OPEN' not in want and ' '.join('M' if x is None else str(x) for x in a)!=' '.join('M' if x is None else str(x) for x in want): hand.append(f'{program} {g}: {name}')
    for program,q,want in longs:
        if getattr(m,program)(q)!=want: hand.append(f'long {program}')
    return hand
def second(m,seed,count):
    r=script('against_reference',m); r.answers=lambda f,p,qs,w:[told(m,p,q) for q in qs]; o=io.StringIO(); old=sys.argv; sys.argv=['x',str(seed),str(count)]
    with contextlib.redirect_stdout(o):
        try: r.main()
        except SystemExit: pass
    sys.argv=old; return o.getvalue().strip().split('\n')[-1]
def main():
    global cases,longs
    sys.path[:0]=[str(F),str(copy/'reference/image_chains')]; good=load(src); e=script('examples',good)
    cases=[]; keep=e.same; e.same=lambda *a:None          # answers that are those of model.py show nothing
    for x in e.all_cases(0): cases.append((*x[:4],['OPEN' if v is good.OPEN else v for v in x[4]]))
    longs=[]; y=script('long_lines',good); y.one=lambda p,n,q,*want,**k: longs.append((p,q,list(want))) if want else None
    for f in (y.values,y.cells,y.dates): f()
    print(len(cases),'answers by hand and',len(longs),'long ones; unchanged:',judge(good)[:3],second(good,4,50),flush=True)
    for k,(name,ch) in ALL.items():
        t=src
        for a,b in ch:
            assert t.count(a)==1,(k,a,t.count(a)); t=t.replace(a,b)
        m=load(t); h=judge(m); s=second(m,4,50); w=[second(m,z,more) for z in (1,4,5)] if s.startswith('0 ') else []
        print(f'{k:2} {name} | by hand: {len(h)} {h[:2]} | build.sh, second program: {s} | more: {w}',flush=True)
if __name__=='__main__': main()
