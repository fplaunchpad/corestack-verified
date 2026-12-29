"""Point 3: `null` counts as no name in section 10, alike in the definition, the second statement, the laws and build.sh. null_everywhere.py BASE [fixed]
With `fixed` the example of fixes/null_example.py is added first. Input and answers at the end."""
import sys,os,shutil,subprocess,pathlib
O=pathlib.Path(os.environ['OUT']); B=pathlib.Path(sys.argv[1]).resolve(); d=O/'attacks/work/null'; shutil.rmtree(d,ignore_errors=True); d.mkdir(parents=True)
os.symlink(os.environ['REPO']+'/.tools',d/'.tools'); shutil.copytree(B/'native',d/'native',ignore=lambda p,l:{'build'} if pathlib.Path(p)==B/'native' else set(),symlinks=True); v=d/'native/village_texts'
N='[ 110Z; 117Z; 108Z; 108Z ]'
def sub(f,*pairs):
    s=(v/f).read_text()
    for a,b in pairs: assert s.count(a)==1,(f,s.count(a),a); s=s.replace(a,b)
    (v/f).write_text(s)
if 'fixed' in sys.argv: subprocess.run([sys.executable,O/'fixes/null_example.py',v],check=True)
sub('words_spec.ml',('(t : t list) : bool = same_list [] t ||',f'(t : t list) : bool = same_list [] t || same_list {N} t ||'))
sub('plain_texts.ml',('(p : t) : bool = says l p [] ||',f'(p : t) : bool = says l p [] || says l p {N} ||'))
sub('name_laws.ml',('let na = [ 110Z; 97Z ] in let nsa',f'let nu = {N} in says_is l p b nu; same_is nu (said_of b); let na = [ 110Z; 97Z ] in let nsa'))
sub('build.sh',('Words_spec.is_nameless t === (t === [] ||',f'Words_spec.is_nameless t === (t === [] || t === {N} ||'),('Words_spec.no_data_def (); Name_laws.same_is [] t; Name_laws.same_is [ 110Z; 97Z ] t;',f'Words_spec.no_data_def (); Name_laws.same_is {N} t; Name_laws.same_is [] t; Name_laws.same_is [ 110Z; 97Z ] t;'),
 ('Words_spec.is_nameless t === (Cell_spec.same_list [] t ||',f'Words_spec.is_nameless t === (Cell_spec.same_list [] t || Cell_spec.same_list {N} t ||'),('Plain_texts.is_unnamed l p === (Plain_texts.says l p [] ||',f'Plain_texts.is_unnamed l p === (Plain_texts.says l p [] || Plain_texts.says l p {N} ||'))
r=subprocess.run([v/'build.sh'],env={'HOME':os.environ['HOME'],'TMPDIR':str(O/'tmp'),'PATH':'/opt/homebrew/bin:/usr/bin:/bin'},capture_output=True,text=True); print('build.sh ends with',r.returncode,'|',' | '.join((r.stdout+r.stderr).strip().split('\n')[-5:])[-700:])
i,o=O/'tmp/ni',O/'tmp/no'; i.write_text('10 0 0 0 0 0 1 2 4 110 117 108 108 -1000000000000 -1000000000000 -1000000000000 0 0\n')
for n,p in (('right',O/'base/native/build/village_texts/village_texts'),('wrong',d/'native/build/village_texts/village_texts')):
    if p.exists(): subprocess.run([p,i,o],capture_output=True); print(n,o.read_text().strip())
i.unlink(); o.unlink()
