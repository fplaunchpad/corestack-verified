"""full.py KEY: the change KEY of mut.py in a copy of the tag, with the checksums and the words of build.sh changed along, and then build.sh as it is."""
import sys,shutil,subprocess,hashlib,os
K=sys.argv[1]; sys.argv=[sys.argv[0]]
import mut
b=mut.b; name,ch=next((n,c) for n,c in mut.A.items() if n.split()[0]==K); t=b.altered(name,ch)
D=mut.R/f'full_{K}'; assert not D.exists(); D.mkdir()
for x in ('native','reference'): shutil.copytree(mut.TREE/x,D/x,ignore=shutil.ignore_patterns('build','__pycache__'),symlinks=True)
os.symlink('/Users/kc/corestack-verified/.tools',D/'.tools'); H=D/'native/image_chains_2'; B=(H/'build.sh').read_text()
for x,s in t.items():
    old=b.TEXT[x]
    if x in b.WRITTEN: assert B.count(old)==1,x; B=B.replace(old,s); continue
    f=H/(f'month/{x}.ml' if x!='model' else 'model.py'); assert f.exists(),f; h=hashlib.sha256(f.read_bytes()).hexdigest(); f.write_text(s); B=B.replace(h,hashlib.sha256(s.encode()).hexdigest())
(H/'build.sh').write_text(B)
