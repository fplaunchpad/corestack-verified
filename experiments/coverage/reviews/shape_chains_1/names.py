"""Which file each module name means in a finished folder's own build, and which here."""
import re,pathlib
N=pathlib.Path('copy/native')
cap=lambda s:s[0].upper()+s[1:]
def strip(t):
    while (u:=re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)',' ',t,flags=re.S))!=t: t=u
    return t
here=(N/'shape_chains/order.txt').read_text().split()
def path(e,d): 
    e=re.sub(r'^In_\w+:','',e); return e if '/' in e else d+'/'+e
flat={cap(e.split('/')[-1]):path(e,'shape_chains') for e in here if ':' not in e}
grp={}
for e in here:
    if ':' in e: g,m=e.split(':'); grp.setdefault(g,{})[cap(m.split('/')[-1])]=m
used=[(e.split(':')[0] if ':' in e else None,path(e,'shape_chains')) for e in here if not path(e,'').startswith(('vox/','shape_chains','/'))]
own={}
for d in {p.split('/')[0] for _,p in used}:
    o=N/d/'order.txt'
    if o.exists(): own[d]={cap(re.sub(r'^In_\w+:','',e).split('/')[-1]):path(e,d) for e in o.read_text().split()}
    else: print('no order.txt',d)
bs=(N/'shape_chains/build.sh').read_text(); n=bad=0
for g,p in used:
    if ' '+p+'.ml\n' not in bs: print('no checksum',p)
    d=p.split('/')[0]; t=strip((N/(p+'.ml')).read_text())
    for w in sorted(set(re.findall(r'(?<![\w.])([A-Z]\w*)(?=\.)',t))|set(re.findall(r'\bopen ([A-Z]\w*)',t))):
        h=grp.get(g,{}).get(w) or flat.get(w); o=own.get(d,{}).get(w)
        if h or o:
            n+=1
            if h!=o: bad+=1; print('DIFFERS' if o and h else 'one side',p,w,'own:',o,'here:',h)
print(len(used),'files',n,'names',bad)
print('grouped',sum(':' in e for e in here),'reused',sum('/' in e and 'vox/' not in e for e in here))
