"""Point 3. 1. every list of letters in build.sh and the sources against its comment and against the rule. 2. each letter of each word changed alone in the
model: how many of examples.py change. A change that no example shows could be made alike everywhere."""
import os
import re,sys,pathlib,importlib
O=pathlib.Path(__file__).resolve().parent; D=O/'base/native/village_texts'; sys.path.insert(0,str(D)); import model as md, examples as ex
rule=(O.parent.parent.parent.parent.parent.parent if 0 else pathlib.Path(os.environ['REPO']+'/experiments/coverage/report_texts/rule_2.md')).read_text()
bad=n=0
for f in ('build.sh','words_spec.ml','plain_texts.ml'):
    for m in re.finditer(r'\[ ((?:(?:96Z \+ )?\d+Z(?:; )?)+) \](?: t)? \(\* ([^*]+?) \*\)',(D/f).read_text()):
        w=''.join(chr(eval(x.replace('Z',''))) for x in m[1].split('; ')); n+=1
        if w!=m[2] or '`'+w+'`' not in rule: bad+=1; print('differs',f,repr(w),repr(m[2]))
    for m in re.finditer(r"three_letters l i (\d+)Z (\d+)Z (\d+)Z then (\d+)Z",(D/f).read_text()):
        w=''.join(chr(96+int(m[k])) for k in (1,2,3)); n+=1
        if md.MONTHS[int(m[4])-1]!=w or f'`{w}`' not in rule: bad+=1; print('month',f,w)
    for m in re.finditer(r'(\[ (?:96Z \+ \d+Z(?:; )?|\d\d+Z(?:; )?)+ \])(?! \(\*)',(D/f).read_text()): print('no comment',f,''.join(chr(eval(x.replace('Z',''))) for x in m[1][2:-2].split('; ')))if 0 else None
print(n,'lists,',bad,'differ')
ex.E=[e for e in ex.E if e[1].split()[:1] and e[1].split()[0] in ("3","8","10") and len(e[1])<20000]; print(len(ex.E),"examples of sections 3, 8 and 10")
BASE=[md.model(l) for _,l,_ in ex.E]
def diff(): return sum(md.model(l)!=b for (_,l,_),b in zip(ex.E,BASE))
print('examples whose answer is not that of the model',sum(md.model(l)!=w for _,l,w in ex.E))
silent=0;tried=0
for L in (md.KINDS,md.MONTHS):
    for i,w in enumerate(L[:]):
        for j in range(len(w)):
            for c in ('q',''):
                L[i]=w[:j]+c+w[j+1:]; tried+=1
                if diff()==0: silent+=1; print('no example sees',L[i],'for',w)
        L[i]=w
src=(D/'model.py').read_text()
for old,new in [("'na', 'n/a', 'no data')","'na', 'n/a')"),("'na', 'n/a', 'no data')","'na', 'no data')"),("'na', 'n/a', 'no data')","'n/a', 'no data')"),("'na', 'n/a', 'no data')","'na', 'n/a', 'no data', 'none')"),("'na', 'n/a', 'no data')","'na', 'n/a', 'no data', 'null')"),("'na', 'n/a', 'no data')","'na', 'n/a', 'no data', 'nil')"),("'na', 'n/a', 'no data')","'na', 'n/a', 'no data', 'unknown')"),("'na', 'n/a', 'no data')","'na', 'n/a', 'no data', 'not available')"),("'na', 'n/a', 'no data')","'na', 'n/a', 'no data', '.')"),("'na', 'n/a', 'no data')","'na', 'n/a', 'no data', 'n.a.')"),
  ("t in ('', 'no data') else","t in ('', 'no data', 'na') else"),("t in ('', 'no data') else","t in ('', 'no data', 'none') else"),("t in ('', 'no data') else","t in ('',) else"),
  ("KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 0","KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 7 if k and clean(k)=='un identified' else 0"),
  ("KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 0","KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 3 if k and clean(k)=='plantations' else 0"),
  ("KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 0","KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 7 if k and clean(k)=='others' else 0"),
  ("KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 0","KINDS.index(clean(k)) + 1 if k is not None and clean(k) in KINDS else 4 if k and clean(k)=='irrigation' else 0"),
  ("1900 <= y <= 2200 and","1900 <= y <= 2200 and y!=2000 and"),("1900 <= y <= 2200 and","1900 <= y <= 2200 and y!=1970 and"),("(2000 if len(y) == 2 else 0)","(2000 if len(y) == 2 and y!='69' else 0)")]:
    assert old in src,old; m2={}; s=src.replace(old,new); g={'__name__':'m2'}; exec(compile(s,'m2','exec'),g); k=sum(g['model'](l)!=b for (_,l,_),b in zip(ex.E,BASE)); tried+=1
    if k==0: silent+=1; print('no example sees:',new[:120])
print(tried,'changes,',silent,'not seen')
