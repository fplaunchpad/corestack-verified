import pathlib,subprocess,shutil,re,sys
n=pathlib.Path('plant/native').resolve(); base=pathlib.Path('copy/native/build/judged_proof').resolve()
page=(n/'judged/page_laws.ml').read_text(); whole=(n/'judged/whole_laws.ml').read_text()
V={
 'not total, says false, raises':('page_laws',page,'\nlet untrue (b : Input.accepted) : {u : unit | page b === []} = failwith "no"\n'),
 'not total, assert false':('page_laws',page,'\nlet untrue (b : Input.accepted) : {u : unit | page b === []} = assert false\n'),
 'let rec without total':('page_laws',page,'\nlet rec untrue (b : Input.accepted) : {u : unit | page b === []} = untrue b\n'),
 'let[@inline] rec without total':('page_laws',page,'\nlet[@inline] rec untrue (b : Input.accepted) : {u : unit | page b === []} = untrue b\n'),
 'and, after a total one':('page_laws',page,'\nlet rec (fine @ total) (x : int) : int = x\nand untrue (b : Input.accepted) : {u : unit | page b === []} = untrue b\n'),
 'let _ = () let rec on one line':('page_laws',page,'\nlet one = 1 let rec untrue (b : Input.accepted) : {u : unit | page b === []} = untrue b\n'),
 'while true':('page_laws',page,'\nlet untrue (b : Input.accepted) : {u : unit | page b === []} = while true do () done\n'),
 'refers to space (raises), total mark kept':('page_laws',page,'\nlet (untrue @ total) (b : Input.accepted) : {u : unit | page b === []} = failwith "no"\n'),
}
V['page_told itself: total taken away, raises']=('page_laws',re.sub(r'let \(page_told @ total\)(.*?) = page_def b;[^\n]*',r'let page_told\1 = failwith "no"',page),'')
V['everything: total taken away, raises, page is []']=('whole_laws',re.sub(r'let \(everything @ total\) (.*?) : \{o.*?\} =\n.*?(?=\n\(\* \{1 The bytes)',r'let everything \1 : {o : output | o.page_ === [] \&\& o.out_ === [9]} = failwith "no"\n',whole,flags=re.S),'')
for k,(f,t,add) in V.items():
    if add=='' and t in (page,whole): print('PATCH',k); continue
    p=n/f'judged/{f}.ml'; old=p.read_text(); p.write_text(t+add)
    r=subprocess.run([sys.executable,'-I',n/'trusted.py'],capture_output=True,text=True).stdout.strip()
    d=pathlib.Path('work/total'); shutil.rmtree(d,ignore_errors=True); shutil.copytree(base,d); (d/f'{f}.ml').write_text(t+add)
    c=subprocess.run([n/'areas/voxc','-O3','-w','+228','-warn-error','+228','-c',f'{f}.ml'],cwd=d,capture_output=True,text=True); p.write_text(old)
    print(k,'| trusted.py:',r.replace('\n',' ')[:110],'| compiler:','accepts' if c.returncode==0 else 'rejects '+c.stderr[:300].replace('\n',' '))
