"""Two mistakes made in every text alike, in a copy made for this: full.py COPY. Changes the definition, the code, the second statement, the laws that name it, words.ml in build.sh, model.py, and the checksums."""
import sys, pathlib, hashlib
F=pathlib.Path(sys.argv[1])/'native/image_chains'; sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent)); import shared
old=hashlib.sha256((F/'model.py').read_bytes()).hexdigest(); g=lambda s:hashlib.sha256(s.encode()).hexdigest()
def ch(f,*l):
    p=F/f; t=p.read_text()
    for a,b,n in l: assert t.count(a)==n,(f,a,t.count(a)); t=t.replace(a,b)
    p.write_text(t); return t
# 1: fewer than one image in ten with an index gives no figure
ch('values/means_spec.ml',('else if k = 0Z then none 2Z counts else match','else if 10Z * k < n then none 2Z counts else match',1))
ch('values/index.ml',('if k = 0Z then','if 10Z * k < n then',2))
ch('values/plain_means.ml',("| _ -> (match c.what with Squared -> squared_right","| _ -> if 10Z * Plain_middle.size_of d < i then is_gone figure && is why 2Z else (match c.what with Squared -> squared_right",1))
# 15: least is at most the days of the window
W='(if behind - from < c.least then behind - from else c.least)'
ch('cells/between_spec.ml',('(by_number c) c.least f',f'(by_number c) {W} f',1)); ch('cells/plain_between.ml',('all < c.least',f'all < {W}',1)); ch('cells/between_laws.ml',('(by_number c) c.least f',f'(by_number c) {W} f',2))
m=ch('model.py',*[(a,b,1) for k in (1,15) for a,b in shared.ALL[k][1]])
b=(F/'build.sh').read_text(); i=b.index('let (plain_means_indices_right'); j=b.index('\n',i); x=b[i:j]
for a,c in (('| _ -> (match c.Chain_spec.what with','| _ -> if 10Z * Plain_middle.size_of d < i then Plain_means.is_gone figure && Plain_means.is why 2Z else (match c.Chain_spec.what with'),): assert x.count(a)==1,x; x=x.replace(a,c)
b=b[:i]+x+b[j:]; i=b.index('let (plain_between_window_right'); j=b.index('\n',i); x=b[i:j]; a='all < c.Chain_spec.least'; assert x.count(a)==1,x
b=b[:i]+x.replace(a,'all < '+W.replace('c.least','c.Chain_spec.least'))+b[j:]; assert b.count(old)==1; (F/'build.sh').write_text(b.replace(old,g(m)))
