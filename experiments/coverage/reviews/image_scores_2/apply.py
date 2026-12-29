"""apply.py NATIVE NUMBER...: puts changes into image_scores and build.sh of a copy and sets the checksum of model.py."""
import sys,pathlib,hashlib; sys.path.insert(0,str(pathlib.Path(__file__).parent)); from changes import CH
D=pathlib.Path(sys.argv[1])/'image_scores'; old=hashlib.sha256((D/'model.py').read_bytes()).hexdigest()
for n in sys.argv[2:]:
    for f,a,b in CH[n]['patch']:
        p=D/(f if f.endswith('.py') else 'build.sh' if f in('words','contract','premises','letters') else f+'.ml'); t=p.read_text(); assert t.count(a)==1,(n,f,t.count(a),a[:70]); p.write_text(t.replace(a,b))
b=D/'build.sh'; b.write_text(b.read_text().replace(old,hashlib.sha256((D/'model.py').read_bytes()).hexdigest()))
