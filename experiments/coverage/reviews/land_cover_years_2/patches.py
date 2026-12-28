"""40 wrong versions, written before breaks.py was opened.   python patches.py BASE WORK [ids]
BASE holds native/ (built) and .tools. Each version is compiled in WORK/id from the first changed file on."""
import sys, os, subprocess, pathlib, shutil, csv, concurrent.futures as cf
T='0 0 0 1 1 1 1  0 0 1 0 0 0 0  1 1 0 1 1 1 1  1 0 1 0 1 1 1  1 0 1 1 0 1 1  0 0 1 1 1 0 1  1 0 1 1 1 1 0'
def L(s): return ('lines', s.encode())
def M(head, *px): return ('map', bytes(map(int,(head+' '+T+' '+' '.join(px)).split())))
def c5(a,y,c=None):
    n=len(y.split()); return L(f'5 {a} {T} {n} {y} {n} {c or " ".join(["9"]*n)}\n')
P=[]
def p(i,part,what,inp,*ed): P.append((i,part,what,inp,ed))
# ---- code alone
p('C1','A','no data in built counts as 0',L('1 -1 3 7 5 8 4\n'),('merge.ml','if m.built <> 0 then (if m.built = 1 then 1 else 0)','if m.built = 1 then 1'))
p('C2','A','2017 is taken as a year before 2017',L('2 2017 0 0 0 5 4 1 0 0 0 4 9\n'),('merge.ml','ghost_ (extended_def year of_2017 own crop); if year < 2017','ghost_ (extended_def year of_2017 own crop); if year <= 2017'))
p('C3','A','double or non-kharif crop too becomes shrubs',L('1 0 0 0 5 9 5\n'),('merge.ml','\n  if plant = 5 then (if crop = -1 then 0 else if crop = 8 && usual = 5','\n  if plant = 5 then (if crop = -1 then 0 else if (crop = 8 || crop = 9) && usual = 5'))
p('C4','C','step 3 looks at the raw kind of the year before',c5('0 0 0','6 6 6 6 6 7 6 7'),('years.ml','later crops k c\n','later crops b c\n'))
p('C5','C','water of an unknown season is always 2',c5('0 0 0','3 4 6 3 3 3'),('years.ml','else if 2 <= before && before <= 4 then before else 2) else k','else 2) else k') if False else ('years.ml','(if 2 <= own && own <= 4 then own else if 2 <= before && before <= 4 then before else 2)','(if 2 <= own && own <= 4 then own else 2)'))
p('C6','C','a tie goes the other way',c5('0 0 0','6 7 6 7 12 12'),('years.ml','let first = m < n || (m = n && r.later <> 1) in','let first = m < n || (m = n && r.later <> 0) in'))
p('C7','C','a pair needs no third year',c5('0 0 0','12 6 7 1 6 12'),('years.ml','else if k2 = k5 && (k1 = k2 || k6 = k2) && both','else if k2 = k5 && both'))
p('C8','B','class 13 is accepted',L('4 0 0 0 3 8 13 8 3 0 0 0\n'),('three.ml','c <= 12','c <= 13'))
p('C9','B','three years are refused',L('4 0 0 0 3 8 12 8 3 9 10 11\n'),('three.ml','&& 3 <= n','&& 4 <= n'))
p('C10','writing','each answer is handed over twice, the first state is dropped',L('1 1 0 0 0 8 0\n'),('lines.ml','      let x = f j (Words.append out [10]) x in','      let _ = f j (Words.append out [10]) x in\n      let x = f j (Words.append out [10]) x in'))
p('C11','lines','an empty line gets no answer',L('\n1 1 0 0 0 8 0\n'),('lines.ml','      let x = f j (Words.append out [10]) x in\n      go (j + 1)','      let x = if e = i then x else f j (Words.append out [10]) x in\n      go (j + 1)'))
p('C12','writing','the row of statuses is handed over twice',M('6 0 0 0','6 6 6 6 6 6 0 0 0 0 0 0'),('map.ml','  let x = row s n (-1) l (ghost_','  let _ = row s n (-1) l (ghost_ (fun t -> in_row_def (View.contents s) (-1) t; status_place n 1 (t - 1))) seen f x in\n  let x = row s n (-1) l (ghost_'))
p('C13','stopping','ends with 0 after a million lines',('biglines',1000002),('lines.ml','    if i < View.length s then begin','    if j = 1_000_000 then exit 0 else if i < View.length s then begin'))
p('C14','stopping','an empty line is read for ever',L('\n'),('lines.ml','      let e = end_of s i in\n','      let e = end_of s i in\n      if e = i then go j i x else\n'))
p('C15','stopping','the later years are worked out twice at each year: 2^34 steps for 40 years',c5('0 0 0',' '.join(['6']*40)),('years.ml','    c :: walk r h (ghost_ (t + 1)) later crops k c','    let rest = walk r h (ghost_ (t + 1)) later crops k c in\n    (match rest with [] -> [c] | _ -> c :: walk r h (ghost_ (t + 1)) later crops k c)'))
p('C16','writing','writes progress to standard output from the proved file',('bigmap',30000),('map.ml','    if p < pixels then begin\n      let h','    if p < pixels then begin\n      if p = 25_000 then print_endline "25000 pixels done";\n      let h'))
p('C17','runner','OUT is not cut to length: the end of a longer older OUT stays',('oldout',None),('run.ml','Out_channel.with_open_bin out (fun','Out_channel.with_open_gen [Open_wronly; Open_creat; Open_binary] 0o666 out (fun'))
p('C18','runner','an unknown command with a word ends with 0',('args',['frobnicate']),('run.ml','    | _ -> prerr_endline "run lines | run map IN OUT"; exit 1','    | a -> prerr_endline "run lines | run map IN OUT"; exit (if Array.length a = 1 then 1 else 0)'))
p('C19','runner','no reason on standard error',('args',['map','/nonexistent/in','/nonexistent/out']),('run.ml','with Sys_error why -> prerr_endline why; exit 3','with Sys_error _ -> exit 3'))
p('C20','order','crop classes are read before raw classes',M('6 0 0 0','6 6 6 6 6 6 8 8 8 8 8 8'),('map.ml','{ y = row_of s at n; crop = row_of s (at + n) n }','{ y = row_of s (at + n) n; crop = row_of s at n }'))
# ---- definition and code
p('D1','A','triple crops too become shrubs',L('1 0 0 0 5 11 5\n'),('merge_spec.ml','if c = 8 && m.usual = 5 then 12','if (c = 8 || c = 11) && m.usual = 5 then 12'),('merge.ml','\n  if plant = 5 then (if crop = -1 then 0 else if crop = 8 && usual = 5','\n  if plant = 5 then (if crop = -1 then 0 else if (crop = 8 || crop = 11) && usual = 5'),('merge.ml','{c : int | c = (if plant = 5 then (if crop = -1 then 0 else if crop = 8 &&','{c : int | c = (if plant = 5 then (if crop = -1 then 0 else if (crop = 8 || crop = 11) &&'))
p('D2','A','usual may be 9',L('1 0 0 0 5 8 9\n'),('merge_spec.ml','m.usual <= 8','m.usual <= 9'),('merge.ml','&& m.usual <= 8\n','&& m.usual <= 9\n'))
p('D3','A','old variant: 5 stays without a crop class',L('3 5 5 8 -1\n'),('merge_spec.ml','Some (if c <> 5 then c else if crop = -1 then 0 else crop)','Some (if c <> 5 then c else if crop = -1 then 5 else crop)'),('merge.ml','Some (if c <> 5 then c else if crop = -1 then 0 else crop)','Some (if c <> 5 then c else if crop = -1 then 5 else crop)'))
p('D4','C','the later kind wins with one year fewer',c5('0 0 0','6 7 6 7 12 6'),('years_spec.ml','if later < earlier || (later = earlier && r.later <> 1)','if later + 1 < earlier || (later = earlier && r.later <> 1)'),('years.ml','let first = m < n || (m = n && r.later <> 1) in','let first = m + 1 < n || (m = n && r.later <> 1) in'),('years.ml','o === (if count s b < count s a ||','o === (if count s b + 1 < count s a ||'))
p('D5','C','the last year is compared with the year before too: it becomes final',c5('0 0 0','6 6 6 6 6 6 7'),('corrected.ml','let[@def] status_at (n : int) (t : int) = if t = n then 0 else 1','let[@def] status_at (n : int) (t : int) = if t = n && 6 < n then 0 else 1') if False else ('corrected.ml','if t = n then 0 else 1','if t = n || t = n - 1 then 0 else 1'),('years.ml','(match later with [] -> 0 | _ -> 1)','(match later with [] -> 0 | [_] -> 0 | _ -> 1)'),('map.ml','if t <= n then (if t = n then 0 else 1)','if t <= n then (if t = n || t = n - 1 then 0 else 1)'))
p('D6','C','41 is the limit of the years, so 40 years are refused',c5('0 0 0',' '.join(['6']*40)),('corrected.ml','size h.y <= 40 && size h.crop = size h.y && classes_good','size h.y <= 39 && size h.crop = size h.y && classes_good'),('years.ml','6 <= n && n <= 40 && size_of h.crop','6 <= n && n <= 39 && size_of h.crop'))
p('D7','C','a crop year takes the crop class also when it has its own',c5('0 0 0','8 8 8 8 8 8'),('corrected.ml','(if is_crop own then own else if year h.crop t <> 0 then year h.crop t else 8)','(if year h.crop t <> 0 then year h.crop t else if is_crop own then own else 8)'),
  ('years.ml','{c : int | c = (if k = 8 then (if is_crop own then own else if crop <> 0 then crop else 8)','{c : int | c = (if k = 8 then (if crop <> 0 then crop else if is_crop own then own else 8)'),('years.ml','if k = 8 then (if 8 <= own && own <= 11 then own else if crop <> 0 then crop else 8)','if k = 8 then (if crop <> 0 then crop else if 8 <= own && own <= 11 then own else 8)'),('years.ml','if k = 8 then (if is_crop own then own else if extra <> 0 then extra else 8)','if k = 8 then (if extra <> 0 then extra else if is_crop own then own else 8)'))
p('D8','C','same = 1 only: the pair in years 4 and 5 is looked at first',c5('0 1 0','6 7 7 6 6 7'),('years_spec.ml','  if pair r s 2 then fill s 2 3 (at s 1)\n  else if pair r s 3 then fill s 3 4 (at s 2)','  if pair r s 3 then fill s 3 4 (at s 2)\n  else if pair r s 2 then fill s 2 3 (at s 1)') if False else ('years_spec.ml','fill s 4 5 (at s 3)','fill s 4 5 (at s 6 - 0 * r.later)') if False else ('years_spec.ml',"&& (at s t <> at s (t + 1) || r.same = 1)","&& (at s t <> at s (t + 1) || r.later = 1)"),('years.ml','u = (may r.table a b && may r.table a c && (b <> c || r.same = 1))','u = (may r.table a b && may r.table a c && (b <> c || r.later = 1))'),('years.ml','    (b <> c || r.same = 1) &&','    (b <> c || r.later = 1) &&'))
p('D9','B','q up to n - 3',L('4 0 1 1 6 6 12 6 8 6 6 6 9 9 9 9 9 9\n'),('three_spec.ml','q <= n - 4','q <= n - 3'))
p('D10','B','wet 2 gives 2 and not the class before',L('4 0 2 0 7 3 3 3 8 3 3 3 7 9 10 11 8 9 10 11\n'),('three_spec.ml','(if g.wet = 2 then year l (t - 1) else 7)','(if g.wet = 2 then 2 else 7)'))
p('D11','B','two gaps in a row are filled one after another',L('4 0 0 0 5 8 0 0 8 8 5 9 9 9 9 9\n'),('three_spec.ml','before <> 0 && year l (t + 1) <> 0','before <> 0'))
p('D12','reading','later and same change places in the line',c5('1 0 0','6 7 6 7 12 12'),('words.ml','| 5 :: later_ :: same :: again :: more','| 5 :: same :: later_ :: again :: more'))
p('D13','reading','-0 is read as -1 (two lines of a proof follow, no statement of a law changes)',L('1 -0 0 0 6 8 4\n'),
  ('digits.ml','       | Minus -> numbers (Digits (true, Size.longer 0Z c)) rest','       | Minus -> numbers (Digits (true, if c = 48 then 1Z else Size.longer 0Z c)) rest'),
  ('digits.ml','      let small = more small c (ghost_ (size_at at)) in\n      let size = ghost_ (Size.longer (size_at at) c) in\n','      let first = (match p with Sign -> c = 48 | _ -> false) in\n      ghost_ (Size.nearest_def true 1Z);\n      let small = if first then -1 else more small c (ghost_ (size_at at)) in\n      let size = ghost_ (if first then 1Z else Size.longer (size_at at) c) in\n'),
  ('line_laws.ml','        | Digits.Minus -> Digits.Digits (true, Digits.Size.longer 0Z c)','        | Digits.Minus -> Digits.Digits (true, if c = 48 then 1Z else Digits.Size.longer 0Z c)'))
p('D14','reading','-01 is read as 1 (two lines of a proof follow, no statement of a law changes)',L('1 0 0 0 5 -01 5\n'),
  ('digits.ml','       | Minus -> numbers (Digits (true, Size.longer 0Z c)) rest','       | Minus -> numbers (Digits (c <> 48, Size.longer 0Z c)) rest'),
  ('digits.ml','let negative = (match p with Gap -> false | Sign -> true |','let negative = (match p with Gap -> false | Sign -> c <> 48 |'),
  ('line_laws.ml','        | Digits.Minus -> Digits.Digits (true, Digits.Size.longer 0Z c)','        | Digits.Minus -> Digits.Digits (c <> 48, Digits.Size.longer 0Z c)'))
p('D15','reading','a number right after a second blank that is a return is negative',L('2 2010 0 0 0 5 4 9 9 9 9 9 \r8\n'),
  ('digits.ml','       | Between -> numbers Between rest\n       | Minus -> Wrong\n       | Digits (negative, size) -> Number (Size.nearest negative size, numbers Between rest))','       | Between -> (match rest with d :: _ when c = 13 && is_digit d -> numbers (Digits (true, 0Z)) rest | _ -> numbers Between rest)\n       | Minus -> Wrong\n       | Digits (negative, size) -> Number (Size.nearest negative size, numbers Between rest))'),
  ('digits.ml','       | Gap -> scan_from Gap (ghost_ Between) rest back count','       | Gap ->\n         let odd = (match rest with d :: _ -> ghost_ (is_digit_def d); c = 13 && 48 <= d && d <= 57 | [] -> false) in\n         if odd then begin ghost_ (Size.nearest_def true 0Z; same_place_def (Figures (true, 0)) (Digits (true, 0Z))); scan_from (Figures (true, 0)) (ghost_ (Digits (true, 0Z))) rest back count end\n         else scan_from Gap (ghost_ Between) rest back count'))
p('D16','lines','a return ends a line too',L('1 1 0 0 0 8 0\r\n'),('lines_spec.ml','byte b i <> 10 then line_end b (i + 1) else i','byte b i <> 10 && byte b i <> 13 then line_end b (i + 1) else i'),('lines.ml','Map.byte_of s i <> 10 then','Map.byte_of s i <> 10 && Map.byte_of s i <> 13 then'))
p('D17','map','a last pixel that is not whole is left out',M('6 0 0 0','6 6 6 6 6 6 0 0 0 0 0 0 6'),('map_spec.ml','if at = Iarray.length b then 0\n','if at = Iarray.length b || (0 < n && Iarray.length b - at < 2 * n) then 0\n'),('map.ml','  if at = length then k\n','  if at = length || length - at < 2 * n then k\n'))
p('D18','map','a byte stands for the number after it (the trusted primitive)',M('6 0 0 0','6 6 6 6 6 6 0 0 0 0 0 0'),('map_spec.ml','"%identity"','"%succint"'))
p('D19','map','year t of OUT is year t of the pixel, but the statuses come last',M('6 0 0 0','6 6 6 6 6 6 0 0 0 0 0 0'),('map_spec.ml','if p < 0 then status_at (byte b 0) t else','if p < 0 then 1 - status_at (byte b 0) t else'),('map.ml','if t <= n then (if t = n then 0 else 1)','if t <= n then (if t = n then 1 else 0)'))
p('D20','printing','two spaces after a number that is refused no more: a tab between numbers',c5('0 0 0','6 6 6 6 6 6'),('words.ml','(32 :: joined later)','(9 :: joined later)'),('program.ml','(32 :: join later)','(9 :: join later)'))

def run_input(run, inp, d):
    k,v=inp; env=dict(os.environ)
    def sh(args,data=b'',t=20):
        try: r=subprocess.run([run,*args],input=data,capture_output=True,timeout=t); return (r.returncode,r.stdout,r.stderr)
        except subprocess.TimeoutExpired: return ('no end in 20 s',b'',b'')
    if k=='lines': return sh(['lines'],v)
    if k=='biglines': r=sh(['lines'],b'1 1 0 0 0 8 0\n'*v); return (r[0],f'{r[1].count(10)} lines',r[2])
    if k=='args': return sh(v)
    if k=='map' or k=='bigmap' or k=='oldout':
        if k=='bigmap': v=M('6 0 0 0')[1]+bytes([6]*6+[0]*6)*v
        if k=='oldout': v=M('6 0 0 0','6 6 6 6 6 6 0 0 0 0 0 0')[1]
        (d/'in').write_bytes(v); (d/'out').unlink(missing_ok=True)
        if k=='oldout': (d/'out').write_bytes(b'\x07'*20)
        r=sh(['map',str(d/'in'),str(d/'out')]); o=(d/'out').read_bytes() if (d/'out').exists() else None
        return (r[0],r[1],r[2],(o if o is None or len(o)<60 else f'{len(o)} bytes'))
def one(base,work,m):
    i,part,what,inp,ed=m; d=work/i; shutil.rmtree(d,ignore_errors=True); shutil.copytree(base/'native/build/land_cover_years',d)
    order=[x.split('/')[-1] for x in (base/'native/land_cover_years/order.txt').read_text().split()]
    ch=set()
    for f,a,b in ed:
        s=(d/f).read_text(); assert s.count(a)==1,(i,f,s.count(a),a); (d/f).write_text(s.replace(a,b)); ch.add(f[:-3])
    idx=[order.index(c) for c in ch if c in order]; env=dict(os.environ,VOX=os.environ['VOX']); voxc=str(base/'native/areas/voxc')
    (d/'run').unlink()
    if idx:
        k=min(idx)
        for f in order[k:]:
            for e in ('.cmi','.cmx','.o'): (d/(f+e)).unlink(missing_ok=True)
        r=subprocess.run([voxc,'-O3','-c',*[f+'.ml' for f in order[k:]]],cwd=d,capture_output=True,text=True)
        (d/'log').write_text(r.stdout+r.stderr)
        if r.returncode: 
            e=[l for l in (r.stdout+r.stderr).split('\n') if l.startswith('File')][:1]; return i,part,what,'rejected',e,None,None,None
    r=subprocess.run([voxc,'-O3',*[f+'.cmx' for f in order],'run.ml','-o','run'],cwd=d,capture_output=True,text=True)
    if r.returncode: return i,part,what,'link failed',r.stderr[:300],None,None,None
    good=run_input(str(base/'native/build/land_cover_years/run'),inp,d); bad=run_input(str(d/'run'),inp,d)
    # tests: a copy of counts.py that finds this program
    t=d/'t/native/land_cover_years'; t.mkdir(parents=True); (d/'t/native/build/land_cover_years').mkdir(parents=True); shutil.copy(base/'native/land_cover_years/counts.py',t); shutil.copy(d/'run',d/'t/native/build/land_cover_years/run')
    try: q=subprocess.run([sys.executable,str(t/'counts.py')],capture_output=True,text=True,timeout=300); test='passes' if q.returncode==0 else 'CAUGHT '+' / '.join([l for l in q.stdout.split('\n') if l.startswith('BAD')][:2])[:200]+q.stderr[-150:]
    except subprocess.TimeoutExpired: test='CAUGHT no end'
    return i,part,what,'accepted','',good,bad,test
if __name__=='__main__':
    base,work=(pathlib.Path(x).resolve() for x in sys.argv[1:3]); work.mkdir(exist_ok=True,parents=True); ids=sys.argv[3:]
    with cf.ThreadPoolExecutor(2) as ex:
        for r in ex.map(lambda m:one(base,work,m),[m for m in P if not ids or m[0] in ids]): print(*r,sep=' | ',flush=True)
