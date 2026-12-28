import re,sys,json,pathlib,random
R=pathlib.Path(__file__).resolve().parents[2]; B=pathlib.Path(sys.argv[1]).resolve(); [(B/d).mkdir(parents=True,exist_ok=True) for d in ('key','one','two','three','four')]; N=R/'native/onset/rain'
def bare(t):
    out='';d=0;i=0
    while i<len(t):
        if t.startswith('(*',i) and not t.startswith('(*)',i): d+=1;i+=2;continue
        if d and t.startswith('*)',i): d-=1;i+=2;continue
        if not d: out+=t[i]
        i+=1
    return re.sub(r'\n\s*\n+','\n\n',re.sub(r'[ \t]+\n','\n',out)).strip()+'\n'
read=lambda n: bare((N/n).read_text())
def defs(t,last):
    """top-level and nested definitions, and the statement alone of the theorem [last]"""
    parts=re.split(r'\n(?=\S)','\n'+t); keep=[]; drop=False
    for p in parts:
        s=p.strip()
        if re.match(r'let(\[@inline\])? (rec )?\(\w+ @ total\)',s):
            drop=True
            if last and re.match(r'let (rec )?\(%s @'%last,s): keep.append(re.split(r'\}\s*=\s*\n',p,maxsplit=1)[0]+'}')
        elif re.match(r'(let|type|module|open|and)\b',s): drop=False; keep.append(p)
        elif not drop: keep.append(p)
    return '\n'.join(keep).strip()+'\n'
shared='=== numbers.ml ===\n'+defs(read('numbers.ml'),None)+'\n=== sums.ml ===\n'+defs(read('sums.ml'),None)+'\n=== common_spec.ml ===\n'+read('common_spec.ml')
D={n:read(n) for n in('deviation_spec.ml','older_spec.ml')}
one=shared+''.join(f'\n=== {n} ===\n{t}' for n,t in D.items()); (B/'one/definition.txt').write_text(one)
# second statements; the conditions for an accepted file come from the definition
def upto(t,stop): return t[:t.index(stop)]
heads='\n=== accepted files, deviation ===\n'+upto(D['deviation_spec.ml'],'let[@def] rec week ')+'\n=== accepted files, older ===\n'+upto(D['older_spec.ml'],'let[@def] bin_from')
two=shared+heads+'\n=== common_told.ml ===\n'+defs(read('common_told.ml'),None)+''.join(f'\n=== {n} ===\n'+defs(read(n),'line_told') for n in('deviation_told.ml','older_told.ml')); (B/'two/statement.txt').write_text(two)
rule=(R/'experiments/coverage/drought/rule_1.md').read_text(); sec=lambda n: re.search(rf'\n## {n}\..*?(?=\n## |\Z)',rule,re.S)[0]
s6=sec(6); s6=s6[:s6.index('**Step 1.')]+s6[s6.index('**Step 2.'):]
words='# Rules\n'+sec(1)+sec(4)+sec(5)+s6+sec(7)
words='\n'.join(l for l in words.split('\n') if not l.startswith('>')); io=(N/'README.md').read_text().split('\n')
(B/'three/rule.md').write_text(words); (B/'three/files.md').write_text('\n\n'.join(l for l in io if l.startswith(('IN is','**Deviation','**Older','A refused file'))))
F=[('deviation_spec.ml','if -19Z * q.bottom <= q.top','if -19Z * q.bottom < q.top'),('deviation_spec.ml','(200Z * q.top + q.bottom) / (2Z * q.bottom)','(100Z * q.top) / q.bottom'),
 ('deviation_spec.ml','(strict && m.hole)','m.hole'),('older_spec.ml','(up (52 * j.percent) 100)','(up (51 * j.percent) 100)'),
 ('older_spec.ml','if num b (at + (d + k)) < num b (at + (d + k + 1))','if num b (at + (d + k)) <= num b (at + (d + k + 1))'),('older_spec.ml','(if first < 0 then 0Z else 1Z)','(if i = 18 then 0Z else 1Z)')]
bad=dict(D)
for n,a,z in F: assert bad[n].count(a)==1,(a,bad[n].count(a)); bad[n]=bad[n].replace(a,z)
(B/'four/definition.txt').write_text(shared+''.join(f'\n=== {n} ===\n{t}' for n,t in bad.items())); (B/'four/rule.md').write_text(words); (B/'four/files.md').write_text((B/'three/files.md').read_text())
json.dump(F,open(B/'key/planted.json','w'),indent=1)
# questions
sys.path[:0]=[str(N),str(R/'reference/dry_weeks')]; src=(N/'against_reference.py').read_text().split('\njobs = ')[0]; sys.argv=['x','9','1']; g={'__file__':str(N/'against_reference.py'),'__name__':'q'}; exec(compile(src,'q','exec'),g)
import files; P=files.Program(R/'native/build/onset_rain/onset'); pools={'1.4 deviation':{},'1.6 onset':{}}
for i,(k,c,a) in enumerate(g['made_up'].cases(90210,900)):
    if k not in pools: continue
    nums=g['numbers'](k,c,(i//5)%2)
    if len(nums)>9000: continue
    ans=P(nums); x=ans[0]; key=('refused',x[1]) if isinstance(x,tuple) else (x[1],nums[1],nums[2]) if k=='1.4 deviation' else (x[2],x[3],nums[2],nums[4],nums[5])
    pools[k].setdefault(key,[]).append((nums,ans))
r=random.Random(3); Q=[];A=[]
for k,p in pools.items():
    keys=sorted(p,key=str); r.shuffle(keys); got=0; j=0
    while got<30:
        l=p[keys[j%len(keys)]]; j+=1
        if l: n,a=l.pop(); Q.append((k,n,a)); got+=1
r.shuffle(Q)
def show(n):
    o=[]
    for v in n:
        if o and o[-1][0]==v: o[-1][1]+=1
        else: o.append([v,1])
    return o
for d in('one','two','three'): json.dump([{'id':i,'numbers_as_[value,times]':show(n)} for i,(k,n,a) in enumerate(Q)],open(B/d/'questions.json','w'))
json.dump([{'id':i,'kind':k,'answer':a} for i,(k,n,a) in enumerate(Q)],open(B/'key/answers.json','w'))
import collections; print(collections.Counter((k,str(a[0][:2]) if isinstance(a[0],tuple) else 'answered') for k,n,a in Q))
