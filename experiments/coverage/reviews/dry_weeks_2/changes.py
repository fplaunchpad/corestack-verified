"""40 changes, written before breaks.py was opened. changes.py [ids] ; TREE=copy of native with a finished build."""
import os, pathlib, shutil, subprocess, sys, json, time
from concurrent.futures import ThreadPoolExecutor
O = pathlib.Path(__file__).resolve().parent; BASE = pathlib.Path(os.environ.get('TREE', O/'base')); 
VOX='REPOSITORY/.tools/vox'
C = {}
def c(id, where, why, witness, *p): C[id] = (where, why, witness, p)
S,P,R,Q,T,L,W,X='scan.ml','program.ml','run.ml','rule_spec.ml','text_spec.ml','plain.ml','question_spec.ml','text_laws.ml'
CALM='0 0 -1000000 -1 -1'
def sea(ws, onset=19, crop=1, sown=80, usual=100, least=0, top=3, n=22): return ' '.join(map(str,(5,onset,crop,sown,usual,least,top,n,*(ws.get(i,CALM) for i in range(n)))))
wk=lambda onset,l,crop=1: ' '.join(map(str,(1,onset,crop,0,len(l),*l)))
# --- code alone, proved part
c('C1',S,'a return is no blank','4 0\r\n',(S,'c = 32 || c = 9 || c = 13 then','c = 32 || c = 9 then'))
c('C2',S,'a vertical tab is a blank','4\x0b0\n',(S,'c = 32 || c = 9 || c = 13 then','c = 32 || c = 9 || c = 13 || c = 11 then'))
c('C3',S,'two minus signs are read','4 --0\n',(S,"g l\n         | _ -> bad (ghost_ ()))\n      else bad","g l\n         | Minus v -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | _ -> bad (ghost_ ()))\n      else bad"))
c('C4',S,'a colon is a digit','4 :\n',(S,'if 48 <= c && c <= 57 then','if 48 <= c && c <= 58 then'))
c('C5',S,'a minus alone is skipped','4 0 -\n',(S,"g l\n         | _ -> bad (ghost_ ()))\n      else bad","g l\n         | Nothing -> scan s i stop p Nothing l\n         | _ -> bad (ghost_ ()))\n      else bad"))
c('C6',S,'digits beyond 10^400 are dropped','4 1 '+'9'*500+' 1'+'0'*450+'\n',(S,'let g = Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n) in','let g = if Bigint.( < ) (Bigint.of_string ("1" ^ "000000000000000000000000000000000000000000000000000000000000000")) n then Digits (v, Bigint.mul 10Z n) else Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n) in'))
c('C7',P,'a return ends a line','4\r0\n',(P,'<> 10 then end_of','<> 10 && Maps_spec.code_of (View.get s i) <> 13 then end_of'))
c('C8',P,'a last line without a feed is dropped','4 0',(P,'else Line (t, { from = e })','else Done'))
c('C9',P,'an empty line at the end gives nothing','4 0\n\n',(P,'if i < View.length s then begin','if i < View.length s && not (i = View.length s - 1 && i > 0 && Maps_spec.code_of (View.get s i) = 10) then begin'))
c('C10',P,'a text has no line feed','6 1 1 0 0 0 0 0\n4 0\n',(P,'append w [ 10 ]','w'))
c('C11',P,'the first byte is skipped when it is a blank... the place begins at 1','4 0\n',(P,'= { from = 0 }','= { from = if View.length s > 0 && Maps_spec.code_of (View.get s 0) = 239 then 1 else 0 }'))
c('C12',P,'a word that is no number gives 2','x\n',(P,'let t = written_line (reply l) in','let t = written_line (reply (match l with None -> Some [] | _ -> l)) in'))
c('C13',P,'the feed stays for the next line','4 0\n4 0\n',(P,'{ from = e + 1 }','{ from = if e > i then e else e + 1 }'))
c('C14',P,'raises after 200 million characters, and is not total','(large)',(P,'let (next @ total)','let next'),(P,'  let i = p.from in\n','  let i = if p.from > 200_000_000 then failwith "too long" else p.from in\n'))
# --- run.ml
c('C15',R,'OUT is made readable by the owner only','(mode)',(R,'open_out_bin out','open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out'))
c('C16',R,'a regular OUT is replaced by a new file, so a link is lost','(link)',(R,'let ch = open_out_bin out in\n      Buffer.output_buffer ch b; close_out ch;','let plain = file <> out && (try Sys.is_regular_file out with Sys_error _ -> false) in let to_ = if plain then out ^ ".part" else out in\n      (let ch = try open_out_bin to_ with e -> raise e in\n      (try Buffer.output_buffer ch b; close_out ch with e -> (if plain then Sys.remove to_); raise e)); if plain then Sys.rename to_ out;'))
c('C17',R,'OUT is opened before IN is read','(missing IN)',(R,'      let s = In_channel','      let ch = open_out_bin out in\n      let s = In_channel'),(R,'      let ch = open_out_bin out in\n      Buffer','      Buffer'))
c('C18',R,'lines are written each time 256 MB are there, before the last is known','(large)',(R,'let lines s =\n','let lines out s =\n'),(R,'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in','List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; if Buffer.length b > 100_000_000 then (let ch = open_out_bin out in Buffer.output_buffer ch b; close_out ch; Buffer.clear b); go later in'),(R,'lines s in','lines out s in'))
c('C19',R,'done is said before OUT is closed','(full disk)',(R,'Buffer.output_buffer ch b; close_out ch;\n      print_endline "done"; close_out stdout','Buffer.output_buffer ch b;\n      print_endline "done"; close_out stdout; close_out ch'))
c('C20',R,'without memory the code is 0','(no memory)',(R,'  with why ->','  with Out_of_memory -> say "no memory" | why ->'))
# --- definition and code (one text), second statement as it was
c('D21',Q,'a half goes down',wk(28,[0]*12+[1]+[0]*12),(Q,'(2Z * a + b) / (2Z * b)','(2Z * a + b - 1Z) / (2Z * b)'))
c('D22',Q,'a tie goes to the wetter class','2 1 0 0 2 7000 5000',(Q,'values_of_class index limits c l <= values_of_class','values_of_class index limits c l < values_of_class'))
c('D23',Q,'MAI above 100 % missing with manual','2 2 1 0 1 10001',(Q,'Manual -> 100_000Z','Manual -> 10_000Z'))
c('D24',Q,'SPI of -1.5 is a trigger',sea({0:'0 0 -1500 1000 1000'}),(Q,'spi < -1_500Z','spi <= -1_500Z'))
c('D25',Q,'levels in order normal, moderate, severe',sea({0:'1 0 0 5000 9000',5:'1 0 0 9000 6000'}),(Q,'if v = 1Z then 1Z else if v = 0Z then 2Z else 3Z','v + 1Z'))
c('D26',W,'Onset before Windows',sea({},onset=18,n=21),(W,'if n <> 22Z then 50Z\n    else if not (is_onset s.onset) then 51Z','if not (is_onset s.onset) then 51Z\n    else if n <> 22Z then 50Z'))
c('D27',Q,'a window counts for the week of the onset only if later',sea({0:'1 0 0 1000 1000'}),(Q,'= onset <= week &&','= onset < week &&'))
c('D28',Q,'a usual area of 0 with nothing sown is severe',sea({0:'1 0 0 1000 1000'},sown=0,usual=0),(Q,'usual <= 0Z','usual < 0Z'))
c('D29',T,'a return ends a line (definition and code)','4\r0\n',(T,'at b i <> 10 then line_end','at b i <> 10 && at b i <> 13 then line_end'),(P,'<> 10 then end_of','<> 10 && Maps_spec.code_of (View.get s i) <> 13 then end_of'))
c('D30',T,'a form feed is a blank (definition and code)','4\x0c0\n',(T,'c = 32 || c = 9 || c = 13','c = 32 || c = 9 || c = 13 || c = 12'),(S,'c = 32 || c = 9 || c = 13 then','c = 32 || c = 9 || c = 13 || c = 12 then'))
# --- definition, code and second statement alike
c('D31',T,'a form feed is a blank, everywhere','4\x0c0\n',(T,'c = 32 || c = 9 || c = 13','c = 32 || c = 9 || c = 13 || c = 12'),(S,'c = 32 || c = 9 || c = 13 then','c = 32 || c = 9 || c = 13 || c = 12 then'),(X,'32 | 9 | 13 -> Between','32 | 9 | 13 | 12 -> Between'))
c('D32',W,'Windows is looked at after Onset, everywhere',sea({},onset=18,n=21),(W,'if n <> 22Z then 50Z\n','if n <> 22Z && is_onset s.onset then 50Z\n'),(W,'else if not (choice s.crop && flags','else if n <> 22Z then 50Z else if not (choice s.crop && flags'),(L,'v 7Z < 22Z || 22Z < v 7Z','(v 7Z < 22Z || 22Z < v 7Z) && not (odd_onset (v 1Z))'))
c('D33',W,'the number of labels is looked at after Onset, everywhere',wk(18,[0]*24),(W,'if n <> 25Z || not (all_from_to 0Z 3Z labels) then 10Z','if (n <> 25Z && is_onset onset) || not (all_from_to 0Z 3Z labels) then 10Z'),(L,'v 4Z < 25Z || 25Z < v 4Z || some','((v 4Z < 25Z || 25Z < v 4Z) && not (odd_onset (v 1Z))) || some'))
c('D34',Q,'VCI manual: 6,000 is class 2, everywhere','2 1 1 0 1 6000',(Q,'if v >= 6_000Z then 1Z','if v > 6_000Z then 1Z'),(L,'low = 6_000Z; high = 10_000Z','low = 6_001Z; high = 10_000Z'),(L,'low = 4_000Z; high = 5_999Z }','low = 4_000Z; high = 6_000Z }'))
c('D35',Q,'33.3 read as a third, everywhere','4 1 100 3',(Q,'10Z * p <= 333Z * q','3Z * p <= 100Z * q'),(L,'(333Z * q < tenths)','(1000Z * q < 3Z * tenths)'))
c('D36',W,'an area up to 10^18, everywhere',sea({},sown=5*10**17),(W,'100_000_000_000_000_000Z','1_000_000_000_000_000_000Z'),(L,'100_000_000_000_000_001Z','1_000_000_000_000_000_001Z'))
c('D37',Q,'dry spell and scanty with SPI change places, everywhere',sea({0:'0 1 -2000 5000 6000',5:'1 0 0 5000 6000'}),(Q,'true, false, false -> 5Z | false, true, true -> 6Z','true, false, false -> 6Z | false, true, true -> 5Z'),(L,'digits = 100Z then 5Z else if digits = 11Z then 6Z','digits = 100Z then 6Z else if digits = 11Z then 5Z'))
c('D38',Q,'a percent of -1 / 1 is missing, as -1 is elsewhere, everywhere','4 1 -1 1',(Q,'Percent (p, q) -> if 10Z','Percent (p, q) -> if p = -1Z && q = 1Z then 1Z else if 10Z'),(L,'if number_at l 1Z = 0Z then c = 1Z','if number_at l 1Z = 0Z || (number_at l 2Z = -1Z && q = 1Z) then c = 1Z'))
c('D39',W,'windows before a known onset are not checked for Value, everywhere',sea({0:'0 0 0 -2 0'},onset=25),(W,'let[@def] rec values_right (l : window list) : bool = match l with [] -> true | w :: rest -> window_right w && values_right rest','let[@def] rec values_right (o : t) (s : t) (l : window list) : bool = match l with [] -> true | w :: rest -> (s < o || window_right w) && values_right o (s + 1Z) rest'),(W,'values_right s.windows','values_right s.onset 19Z s.windows'),(L,'s <= 40Z\n  && ((of_window l s 2Z <> -1_000_000Z','s <= 40Z\n  && ((number_at l 1Z <= s && of_window l s 2Z <> -1_000_000Z'),(L,'|| of_window l s 3Z <= -2Z || 10_001Z <= of_window l s 3Z || of_window l s 4Z <= -2Z || 100_001Z <= of_window l s 4Z || some','|| (number_at l 1Z <= s && (of_window l s 3Z <= -2Z || 10_001Z <= of_window l s 3Z || of_window l s 4Z <= -2Z || 100_001Z <= of_window l s 4Z)) || some'))
c('D40',W,'numbers behind the windows are left aside, everywhere',sea({})+' 7',(W,'match l with [] -> Windows [] | _ -> Unfit','Windows []'),(L,'8Z <= n && n = 5Z * number_at l 7Z + 8Z','8Z <= n && 0Z <= number_at l 7Z && 5Z * number_at l 7Z + 8Z <= n'),('place_laws.ml','Windows w -> amount l = i + 5Z * n && how_many w = n && spelled l i w | Unfit -> amount l <> i + 5Z * n}','Windows w -> amount l >= i + 5Z * n && how_many w = n && spelled l i w | Unfit -> amount l < i + 5Z * n}'))

ORDER=[l.split('/')[-1] for l in (BASE/'native/dry_weeks/order.txt').read_text().split()]
def build(id, C=C, tests=True):
    where, why, wit, ps = C[id]; d=O/'work'/id; shutil.rmtree(d, ignore_errors=True); (d/'native/build').mkdir(parents=True)
    n=d/'native'; os.symlink('REPOSITORY/.tools', d/'.tools')
    for x in ('areas','zones','dry_weeks'): shutil.copytree(BASE/'native'/x, n/x)
    out=n/'build/dry_weeks'; shutil.copytree(BASE/'native/build/dry_weeks', out)
    touched=set()
    for f,a,b in ps:
        t=(n/'dry_weeks'/f).read_text(); k=t.count(a)
        if k!=1: return id, 'PATCH', f'{f}: {k} times: {a[:60]}'
        (n/'dry_weeks'/f).write_text(t.replace(a,b)); shutil.copy(n/'dry_weeks'/f,out/f); touched.add(f[:-3])
    voxc=str(n/'areas/voxc'); env={k:v for k,v in os.environ.items() if k not in('OCAMLPARAM','VOX_VERIFY_CACHE')}|{'VOX':VOX+'/_install/bin/ocamlopt','PYTHONDONTWRITEBYTECODE':'1'}
    def cc(*a): return subprocess.run([voxc,'-O3','-w','+228-222','-warn-error','+228',*a],cwd=out,env=env,capture_output=True,text=True)
    first=min((ORDER.index(t) for t in touched if t in ORDER), default=len(ORDER))
    for m in ORDER[first:]:
        r=cc('-c',m+'.ml')
        if r.returncode: return id,'REJECTED',f'{m}: '+(r.stdout+r.stderr)[:900]
    if first<len(ORDER):
        r=cc('-c','contract.ml')
        if r.returncode: return id,'REJECTED','contract: '+(r.stdout+r.stderr)[:900]
        r=subprocess.run(['python3','-I',str(n/'dry_weeks/marks.py'),*[m+'.ml' for m in ORDER if (n/'dry_weeks'/(m+'.ml')).exists()],'contract.ml','--','real_spec.ml','walk_spec.ml','maps_spec.ml'],cwd=out,env=env,capture_output=True,text=True)
        if r.returncode: return id,'REJECTED','marks: '+r.stdout[:600]
    r=cc(*[m+'.cmx' for m in ORDER],'run.ml','-o','dry_weeks')
    if r.returncode: return id,'REJECTED','link: '+(r.stdout+r.stderr)[:900]
    got=''
    if not wit.startswith('('):
        (d/'in').write_bytes(wit.encode()); g=[]
        for exe in (out/'dry_weeks', BASE/'native/build/dry_weeks/dry_weeks'):
            subprocess.run([exe,d/'in',d/'out'],capture_output=True); g.append((d/'out').read_text())
        got=f' witness wrong={g[0]!r} right={g[1]!r}'
    res=[]
    if tests:
      for t in ('examples','effects','runner_test'):
        r=subprocess.run(['python3',str(n/f'dry_weeks/{t}.py'),str(out/'dry_weeks')],env=env,capture_output=True,text=True); res.append(f'{t}={"ok" if r.returncode==0 else "FAILS "+(r.stdout+r.stderr[-300:])[:250]}')
    return id,'ACCEPTED',got+' | '+' ; '.join(res)
if __name__=='__main__':
    ids=sys.argv[1:] or list(C); (O/'work').mkdir(exist_ok=True)
    log=open(O/'results.jsonl','a')
    with ThreadPoolExecutor(2) as ex:
        for r in ex.map(build, ids):
            print(r[0],r[1],r[2][:900].replace('\n','\\n'),flush=True); log.write(json.dumps(r)+'\n'); log.flush()
            if r[1]!='ACCEPTED': shutil.rmtree(O/'work'/r[0],ignore_errors=True)
