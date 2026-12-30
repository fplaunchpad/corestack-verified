"""Changes made everywhere alike: model.py stands for all texts. alike.py COPY [NAME]. Which of the answers by hand, the 50 questions of the build and 3,000 others of the second program find each?"""
import sys,os,types,signal,pathlib,random
signal.alarm(580)
C=pathlib.Path(sys.argv[1]); d=C/'native/shape_chains_2'; sys.path[:0]=[str(d),str(C/'reference/shape_chains')]
import examples, model, made_up, against_reference as ar
MAR='margin = grow if area < small else 0'
ONE='of = [] if p is None else [n for n in table if inside(p, regions[n])]; y, k = year(stamp), kind(text)'
A={
 'b1 a value of -999 is missing':[('            for c, v in enumerate(row):\n','            for c, v in enumerate(row):\n                v = None if v == -999 else v\n')],
 'b2 no margin for more than 64 corners':[(MAR,'margin = grow if area < small and sum(len(r) for p in o for r in p) <= 64 else 0')],
 'b3 between 30 and 59 degrees north the scales are those of 30':[('return cx, cy, *scales(cy)','return cx, cy, *scales(30 * 10 ** 9 if 30 * 10 ** 9 < cy < 59 * 10 ** 9 else cy)')],
 'b4 a side longer than half a degree has no margin':[('any(distance2(p, *e, kx, ky) <= margin ** 2 for e in all_)','any(distance2(p, *e, kx, ky) <= margin ** 2 for e in all_ if max(abs(e[0][i] - e[1][i]) for i in (0, 1)) <= DEGREE // 2)')],
 'b5 no margin where the body lies on both sides of the equator':[(MAR,'ys_ = [c[1] for p in o for r in p for c in r]; margin = grow if area < small and not min(ys_) < 0 < max(ys_) else 0')],
 'b6 a pixel wider than a tenth of a degree is not taken':[('                if inside(p, o) or','                if dx <= DEGREE // 10 and (inside(p, o)) or dx <= DEGREE // 10 and')],
 'b7 the margin reaches 600 m at most':[('distance2(p, *e, kx, ky) <= margin ** 2','distance2(p, *e, kx, ky) <= min(margin, 600_000) ** 2')],
 'b8 the hole of a later part is not taken from the area':[('for k, p in enumerate(o) for r in p for a, b in edges(r)','for k, p in enumerate(o) for r in (p[:1] if k else p) for a, b in edges(r)')],
 'b9 the hole of a later part does not count for the centre':[('s = -1 if i else 1','s = (-1 if p is o[0] else 0) if i else 1')],
 'b10 a corner alone (or a side from a corner to itself) has no margin':[('any(distance2(p, *e, kx, ky) <= margin ** 2 for e in all_)','any(distance2(p, *e, kx, ky) <= margin ** 2 for e in all_ if e[0] != e[1])')],
 'b11 land in three parts counts twice':[('            if odd: area += (x - last) * (high - low)','            if odd: area += (x - last) * (high - low) * (2 if len(odd) > 2 else 1)')],
 'b12 a pixel is square: high ones are as high as they are wide for touched, when 4 times as high':[('any(enters(*e, west, west + dx, north - dy, north) for e in all_)','any(enters(*e, west, west + dx, north - min(dy, 4 * dx), north) for e in all_)')],
 'b13 a margin is refused to a body of area 0 when it has more than one part':[(MAR,'margin = grow if area < small and (area or len(o) < 2) else 0')],
 'b14 small over 10^16 counts as 10^16':[(MAR,'margin = grow if area < min(small, 10 ** 16) else 0')],
 'b15 a catchment above 10^12 is missing':[('            for c, v in enumerate(row):\n','            for c, v in enumerate(row):\n                v = None if v is not None and len(out) and 10 ** 12 < v < 10 ** 15 else v\n')],
 'b16 the largest of more than 100 columns looks at 100':[('            for c, v in enumerate(row):\n','            for c, v in enumerate(row[:100]):\n')],
 'b17 a hole has no margin when the body has more than one part':[('all_ = [e for p in o for r in p for e in edges(r)]','all_ = [e for p in o for r in (p if touched or len(o) == 1 else p[:1]) for e in edges(r)]')],
 'w1 a work in more than 4 regions counts for 4':[(ONE,ONE.replace('; y,',"[:4]; y,"))],
 'w2 a region of number above 999,999,999 is low never':[('int(all_ < least)','int(all_ < least and n < 10 ** 9)')],
 'w3 a year before 1950 with two digits':[(ONE,ONE+'\n        if y is not None and 2050 <= y and stamp.strip(" ")[-3:-2] == "-": y -= 100')],
 'w4 with unknown 1 and shared 1 a kind 0 on a side goes nowhere, two regions only first':[(ONE,ONE+'\n        if k == 0 and unknown == 1: of = of[:1]')],
 'w5 counts stop at 10,000':[('table[n].get((y, k), 0) + 1','min(10_000, table[n].get((y, k), 0) + 1)')],
 'w6 a position with a longitude of 0 and latitude of 0 is missing':[(ONE,'p = None if p == (0, 0) else p; '+ONE)],
 'w7 least above 1,000 counts as 1,000':[('int(all_ < least)','int(all_ < min(least, 1000))')],
 'w8 a kind of more than 60 characters is none':[(ONE,ONE+'\n        if text and len(text) > 60: k = 0')],
}
hand=[(g+' '+n,q,a) for g,n,q,a in examples.by_hand()]
def ref(seed,count): return [(k,ar.asked(q),ar.wanted(q,a)) for k in ar.KINDS for q,_,a in made_up.made(seed,count,k)]
built=ref(4,50); more=ref(77,3000); src=(d/'model.py').read_text()
for n,ch in A.items():
    if len(sys.argv)>2 and sys.argv[2] not in n: continue
    t=src
    for a,b in ch:
        assert t.count(a)==1,(n,t.count(a)); t=t.replace(a,b)
    m=types.ModuleType('m'); exec(compile(t,n,'exec'),m.__dict__)
    h=[x for x,q,a in hand if m.shape_chains(q)!=a]; b=sum(m.shape_chains(q)!=a for _,q,a in built); w=[q for _,q,a in more if m.shape_chains(q)!=a]
    print(f'{n}: by hand {len(h)} {h[:2]}; build 50+50: {b}; second program {len(w)} of 6000',flush=True)
