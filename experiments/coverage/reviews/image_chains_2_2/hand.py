import signal; signal.alarm(580)
import alike as A, sys
src=open('ex_new.py').read()
def cases(m): sys.modules['model']=m; ex=A.mod('examples',src,A.N/'examples.py'); ex.asked.clear(); ex.second(); return ex.asked
m=A.mod('model',A.T,A.N/'model.py'); l=cases(m); print(len(l),'examples; the model differs in',[(n,w,m.month(q)) for _,n,q,w in l if m.month(q)!=w])
for n in A.C: m=A.mutant(n); print(n,[x for _,x,q,w in l if m.month(q)!=w][:3])
