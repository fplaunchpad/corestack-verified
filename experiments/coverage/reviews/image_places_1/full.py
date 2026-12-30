"""full.py KEY [LAWS]: the change KEY of mut.py in a copy of the tag, with the words of build.sh and the checksums changed along; then build.sh of the copy runs as it is."""
import sys,shutil,hashlib,pathlib
K=sys.argv[1]; sys.argv=sys.argv[:1]
import mut,screen
b=mut.b; D=mut.R/f'full_{K}'; assert not D.exists(); D.mkdir(); name,ch=next((n,c) for n,c in mut.A.items() if n.split()[0]==K)
for x in ('native','reference','experiments'): shutil.copytree(mut.T/x,D/x,ignore=shutil.ignore_patterns('build','__pycache__','rev'),symlinks=True)
H=D/'native/image_places'; B=mut.words((H/'build.sh').read_text(),K); t={f'pet/{x}.ml':s for x,s in b.altered(name,ch).items() if s!=b.TEXT[x]}; t['model.py']=screen.changed({'A20':20,'A21':21}[K])
for f,s in t.items():
    h=hashlib.sha256((H/f).read_bytes()).hexdigest(); (H/f).write_text(s); print(f,'with a checksum in build.sh' if h in B else 'no checksum'); B=B.replace(h,hashlib.sha256(s.encode()).hexdigest())
(H/'build.sh').write_text(B)
