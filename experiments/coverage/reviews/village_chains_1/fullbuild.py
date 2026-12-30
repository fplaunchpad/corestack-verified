"""U2, U3 and U6 in one copy: definition, quick code, second statement, a word of a law, words.ml in build.sh, model.py and its checksum. Then the whole build.sh."""
import changes as X, shutil, pathlib, hashlib, os, subprocess, re
O=X.O; R=O/'all'; shutil.rmtree(R,ignore_errors=True); R.mkdir()
shutil.copytree(X.C/'native',R/'native',symlinks=True,ignore=shutil.ignore_patterns('build','__pycache__')); os.symlink(X.C/'reference',R/'reference'); os.symlink('/Users/kc/corestack-verified/.tools',R/'.tools')
V=R/'native/village_chains'; ch=[]; mo=[]
for k in ('U2','U3','U6'):
    d,p,m=next(v for n,v in X.UNI.items() if n.split()[0]==k); ch+=d+p; mo+=m
for f,t in X.B.altered('all',ch).items(): (V/f'{f}.ml').write_text(t)
b=(V/'build.sh').read_text(); big=X.BIG
def rep(a,c):
    global b
    assert b.count(a)==1,(b.count(a),a); b=b.replace(a,c)
rep('0Z < Plain.number_at l i && Marked_plain.why_datum v 0Z = 0Z',f'0Z < Plain.number_at l i && Plain.number_at l i <= {big} && Marked_plain.why_datum v 0Z = 0Z')
rep('else if 0Z < Plain.number_at l i && Marked_plain.why_datum',f'else if 0Z < Plain.number_at l i && Plain.number_at l i <= {big} && Marked_plain.why_datum')
rep('else Marked_plain.passes l (Marked_plain.works_of l w 0Z (Plain.number_at l 9Z))','else Marked_plain.is_so (Plain.number_at l 3Z) (Marked_plain.works_of l w 0Z (Plain.number_at l 9Z) - (if Plain.number_at l 4Z < 0Z then 0Z else Plain.number_at l 4Z))')
rep('|| Plain.some_twice l 12Z (12Z + Plain.number_at l 11Z)','|| 1_000_000Z < Plain.number_at l 11Z || Plain.some_twice l 12Z (12Z + Plain.number_at l 11Z)')
m=(V/'model.py'); old=hashlib.sha256(m.read_bytes()).hexdigest(); t=m.read_text()
for x,y in mo: assert t.count(x)==1; t=t.replace(x,y)
m.write_text(t); rep(old,hashlib.sha256(m.read_bytes()).hexdigest()); (V/'build.sh').write_text(b)
r=subprocess.run([V/'build.sh'],capture_output=True,text=True); print('exit',r.returncode); print('\n'.join((r.stdout+r.stderr).strip().split('\n')[-7:])[:1500])
