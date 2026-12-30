"""20 changes made in model.py as it stands for definition, second statement, code and model alike: which hand-worked examples, which questions of the second program, and which of quest.py differ."""
import sys,importlib.util,pathlib,signal,os
N=pathlib.Path('tree/native/image_chains_2').resolve(); sys.path[:0]=[str(N),str(N.parent.parent/'reference/image_chains_2')]
T=(N/'model.py').read_text()
MEM='for j in range(q[\'side\'] ** 2)]; corner = mean([m for m in members if m is not None])'
DAYL='day = [l for t, l in q[\'weather\'] if t0 - HALF <= t < t0 + HALF]'
ENDV='    return mean(leaves)\ndef month'
L='    l = [(t, value(q, t, v)) for t, v in q[\'scenes\']]; out = [0]'
K='known = [v for v in here if v is not None]'
CO='            if corner is not None: top += part * corner'
FE='        features.append(top / low / G)'
C={
 1:('with leave a corner with fewer than a quarter of its numbers is missing',[(MEM,MEM+"; corner = None if q['leave'] and 4 * sum(m is not None for m in members) < len(members) else corner")]),
 2:('a number known in fewer than a third of the images of the day is missing',[('members = [mean([l[k][c][j] for l in day if l[k][c][j] is not None])','members = [mean(z if 3 * len(z := [l[k][c][j] for l in day if l[k][c][j] is not None]) >= len(day) else [])')]),
 3:('with side > 1 at most 4 images of a day, the first, are taken',[(DAYL,DAYL+"; day = day[:4] if q['side'] > 1 else day")]),
 4:('with side > 1 an image exactly 12 h later belongs too',[(DAYL,DAYL+"; day += [l for t, l in q['weather'] if t == t0 + HALF and q['side'] > 1]")]),
 5:('a scene below 0 counts as 0 beside a scene above 0',[(K,K+'; known = [max(v, F(0)) for v in known] if any(v > 0 for v in known) else known')]),
 6:('with 4 to 30 scenes with a value the lowest and the highest are left out of the mean',[('math.floor(mean(known) *','math.floor(mean(sorted(known)[1:-1] if 4 <= len(known) <= 30 else known) *')]),
 7:('fewer than a fourth of the scenes with a value: M, 2',[('0 if known else 2 if here else 1','0 if known and 4 * len(known) >= len(here) else 2 if here else 1'),('if known else None','if known and 4 * len(known) >= len(here) else None')]),
 8:('three scenes or more that are not in the order of time: the last is not counted',[(L,"    if len(q['scenes']) > 2 and any(a[0] > b[0] for a, b in zip(q['scenes'], q['scenes'][1:])): q['scenes'].pop()\n"+L)]),
 9:('with leave, two corners on a diagonal without a number: the quantity is missing',[(FE,"        z = [part != 0 and all(l[k][c][j] is None for l in day for j in range(q['side'] ** 2)) for c, part in enumerate(((1 - u) * (1 - w), u * (1 - w), (1 - u) * w, u * w))]\n        if z in ([1, 0, 0, 1], [0, 1, 1, 0]): return None\n"+FE)]),
 10:('with leave and side > 1, less than half of the weight has a number: the quantity is missing',[('        if low == 0: return None',"        if low == 0 or (q['side'] > 1 and low < F(1, 2)): return None")]),
 11:('with one window, weather before its first day is left out',[(DAYL,"day = [l for t, l in q['weather'] if t0 - HALF <= t < t0 + HALF and (q['w'][0] != 0 or t >= q['w'][1] * DAY)]")]),
 12:('with three trees or more a tree of one leaf is left out beside one that asks',[('    for t in q[\'trees\']:\n',"    for t in ([x for x in q['trees'] if len(x) > 1] or q['trees']) if len(q['trees']) > 2 else q['trees']:\n")]),
 13:('a quantity below 0 counts as 0, but for the first',[(FE,'        features.append(max(top, F(0)) / low / G if k else top / low / G)')]),
 14:('a scene counts in the first two windows that have it',[('here = [v for s, v in l if f * DAY <= s < t * DAY]','here = [v for s, v in l if f * DAY <= s < t * DAY and sum(x * DAY <= s < y * DAY for x, y in pairs[:pairs.index((f, t))]) < 2]')]),
 15:('a window behind the 14th has no scene',[('    for f, t in pairs:\n','    for i, (f, t) in enumerate(pairs):\n        if i > 13: out += [None, 1, 0, 0]; continue\n')]),
 16:('of 3 to 16 known images the lowest and highest are left out',[('members = [mean([l[k][c][j] for l in day if l[k][c][j] is not None])','members = [mean(z if not 3 <= len(z := [l[k][c][j] for l in day if l[k][c][j] is not None]) <= 16 else sorted(z)[1:-1])')]),
 17:('a scene equal to the one before the last one is not counted (an order)',[(L,"    q['scenes'] = [s for i, s in enumerate(q['scenes']) if i < 2 or s != q['scenes'][i - 2] or s == q['scenes'][i - 1]]\n"+L)]),
 18:('an image serves the first two scenes only',[(L,L.replace('value(q, t, v)',"value(q | {'weather': [x for x in q['weather'] if sum(a - HALF <= x[0] < a + HALF for a, _ in q['scenes'][:i]) < 2]}, t, v)").replace('for t, v in','for i, (t, v) in enumerate(').replace("q['scenes']]; out","q['scenes'])]; out"))]),
 19:('with none a corner needs all of its numbers',[(MEM,MEM+"; corner = None if not q['leave'] and None in members else corner")]),
 20:('with side > 1 the images first need: a number missing in one image of the day is missing',[('members = [mean([l[k][c][j] for l in day if l[k][c][j] is not None])',"members = [mean(z if q['side'] == 1 or len(z := [l[k][c][j] for l in day if l[k][c][j] is not None]) == len(day) else []) if q['side'] > 1 else mean([l[k][c][j] for l in day if l[k][c][j] is not None])")]),
}
def mod(name,text,path):
    s=importlib.util.spec_from_loader(name,None); m=importlib.util.module_from_spec(s); m.__file__=str(path); exec(compile(text,str(path),'exec'),m.__dict__); return m
def mutant(n):
    t=T
    for a,b in C[n][1]:
        assert t.count(a)==1,(n,a,t.count(a)); t=t.replace(a,b)
    return mod('model',t,N/'model.py')
if __name__=='__main__':
    signal.alarm(570)
    ref=mod('model',T,N/'model.py'); import made_up, quest, own
    R=[]
    import against_reference as ar
    for kind in ('trees','refused trees','ends of trees'):
        for q,_,a in made_up.made(1,50,kind): R.append((ar.asked(q),ar.wanted(a,'month')))
    Q=[quest.q(s) for s in range(1200)]; QA=[own.ask(q) for q in Q]
    print('unchanged: reference',sum(ref.month(l)!=w for l,w in R),'quest',sum(ref.month(l)!=w for l,w in zip(Q,QA)),'of',len(R),len(Q),flush=True)
    for n in map(int,sys.argv[1:]) if sys.argv[1:] else C:
        m=mutant(n); sys.modules['model']=m; ex=mod('examples',(N/'examples.py').read_text(),N/'examples.py')
        ex.asked.clear(); ex.words(); ex.worked(); ex.texts(); ex.ends()
        f=[(g,x) for g,x,q,w in ex.asked if len(q)<80000 and m.month(q)!=w]
        r=sum(m.month(l)!=w for l,w in R); z=sum(m.month(l)!=w for l,w in zip(Q,QA))
        print(n,C[n][0],'| by hand:',len(f),f[:2],'| second program (as in build.sh):',r,'| quest.py:',z,flush=True)
