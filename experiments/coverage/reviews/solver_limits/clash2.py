import collections, importlib.util, os, re, sys
p=os.path.abspath(sys.argv[1]); sys.argv=[p]; sys.path.insert(0,os.path.dirname(p)); sp=importlib.util.spec_from_file_location('b',p); b=importlib.util.module_from_spec(sp)
try: sp.loader.exec_module(b)
except BaseException as e: print('NOT LOADED',p,repr(e)[:150]); raise SystemExit
n=0; bad=0
for t,d in vars(b).items():
    if t.isupper() and isinstance(d,dict) and all(isinstance(k,str) for k in d):
        c=collections.defaultdict(list); n+=len(d)
        for x in d: c[re.sub(r'\W+','_',x)].append(x)
        for v in c.values():
            if len(v)>1: print('CLASH',p.split('native/')[1],t,v); bad+=1
print(p.split('native/')[1],n,'names',bad,'clashes')
