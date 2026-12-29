"""Examples that find changes 21 and 24 to 28: each refusal once for each choice of the arguments. fix.py EXAMPLES_FOLDER PROGRAM ..."""
import subprocess,sys; sys.path.insert(0,sys.argv[1]); import examples as e
O=__import__('os').path.dirname(__import__('os').path.abspath(__file__)); L=[]
M,G,T=None,10**9,10**13
def c(q,w): L.append((e.text(q),str(w)))
lim=({},{'limit2':0},{'other':(0,0)},{'other':(M,2)})
for what in range(5):
    for x in lim:
        c(e.figure(what,[1]*10001,p=50,**x),13)
        for v in(G+1,-G-1): c(e.figure(what,[v],p=50,**x),15)
        c(e.figure(what,[1],0,p=50,**x),17)
for v in([],[M],[1]):
    for x in lim: c(e.figure(4,v,p=101,**x),16); c(e.figure(4,v,p=-1,**x),16); c(e.figure(0,v,1,0,**x),17)
for a,b in((0,1),(5,5)):
    c(e.images(a,b,0,[(1,1)]*100001),13); c(e.images(a,b,0,[(T+1,M)]),14)
    for t in range(3): c(e.classes(t,[(1,1)]*100001,a,b),13); c(e.classes(t,[(T+1,M)],a,b),14); c(e.classes(t,[(1,256)],a,b),18)
for by in(0,1):
    for w in(0,1):
        for win in(e.span(0,9),e.of_month(1970,1)): c(e.month(win,by,w,[(d,1,1) for d in range(1001)]),13); c(e.month(win,by,w,[(1,10**6+1,1)]),15); c(e.month(win,by,w,[(1,-10**6-1,1)]),15); c(e.month(win,by,w,[],0),20); c(e.month(win,by,w,[],367),20); c(e.month(win,by,w,[],b=0),17)
        c(e.month(e.of_month(2199,12),by,w,[]),11)
d=[(k,1) for k in range(1001)]
for f in(lambda l,**k:e.by_mean(9,9,l,**k),lambda l,**k:e.by_line(9,l,0,**k),lambda l,**k:e.by_line(9,l,1,**k)):
    c(f(d),13); c(f([]),13); c(f([(3,1),(3,1)]),21)
    for v in(G+1,-G-1): c(f([(0,v)]),15); c(f([(0,v,2)],least=3),15)
    c(f([(0,M,11)],least=3),22); c(f([(0,1)],b=0),17)
for p in sys.argv[2:]:
    open(O+'/i','w').write(''.join(q+'\n' for q,_ in L)); subprocess.run([p,O+'/i',O+'/o'],check=True,stdout=subprocess.DEVNULL); g=open(O+'/o').read().split('\n'); bad=[(q[:40],a[:30],w) for (q,w),a in zip(L,g) if a!=w]; print(p.split('/')[-1],len(L),'wrong',len(bad),bad[:1])
