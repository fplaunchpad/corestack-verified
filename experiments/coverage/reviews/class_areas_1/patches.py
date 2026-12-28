#!/usr/bin/env python3
"""The 40 changes, written before breaks.py was opened. patches.py TREE [NUMBER...] applies each to a copy of
TREE/native/class_areas, compiles every step, and runs the 61 examples."""
import pathlib, shutil, subprocess, sys, re, json
from concurrent.futures import ThreadPoolExecutor
S,K,P,W='area_spec.ml','area_kernel.ml','area_pixel.ml','area_sheet.ml'
T,F,G,D,R,C='tables.ml','format.ml','program.ml','digits.ml','run.ml','area_check.ml'
X=[]
def ch(kind,area,what,*edits): X.append((len(X)+1,kind,area,what,edits))
# ---- code alone, steps 1 to 4
ch('code','steps','fill is not used',(P,"let v = if v = -1_000_000 then p.blank else v in\n",""))
ch('code','steps','all: open at the first gap, a later no is not seen',(P,"    | Open -> all_of x r rest later c true","    | Open -> Open"))
ch('code','steps','any: a gap with no yes is no',(P,"  | [] -> if opened then Open else No","  | [] -> No"))
ch('code','steps','open leaves out an open below',(K,"(match state with Open -> area | _ -> if unknown then area else 0)","(if unknown then area else 0)"))
ch('code','steps','share counts pixels outside below',(K,"let d3 = (match state with Yes -> plus | _ -> 0) in","let d3 = plus in"))
ch('code','steps','large shares are rounded down',(W,"let q = Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b) in","let q = Bigint.div a b in"))
ch('code','steps','whole is 0 for a watershed without pixels',(W,"let v = if v = 0 then -1_000_000 else v in","let v = v in"))
ch('code','steps','area of the first row for all rows',(K,"let a = along x x.sheds x.cols f r (get x.ground r) ids","let a = along x x.sheds x.cols f r (get x.ground 0) ids"))
# ---- code alone, tables
ch('code','tables','height gets the figures of density',(G,"| Entry c -> figures_of c) in\n    let x","| Entry c -> figures_of (match c with Height -> Density | c -> c)) in\n    let x"))
ch('code','tables','117 reads the last year as one more',(F,"last :: w -> Got (Entry (Ever_cropped last), w))","last :: w -> Got (Entry (Ever_cropped (if last < 2036 then last + 1 else last)), w))"))
ch('code','tables','214: 2 is change and 3 is height',(F,"if part = 2 then Got (Entry Height, w) else if part = 3 then Got (Entry Tree_change, w)","if part = 3 then Got (Entry Height, w) else if part = 2 then Got (Entry Tree_change, w)"))
ch('code','tables','the ids stand for map 0',(G,"(cut_from rows h k 0 h (Owned","(cut_from rows h k 0 0 (Owned"))
# ---- code alone, limits
ch('code','limits','the id W is refused',(C,"if 0 <= v && v <= sheds then check_ids","if 0 <= v && v < sheds then check_ids"))
ch('code','limits','no limit on the land',(C,"  && Bigint.( <= ) (product x.cols (sum_of x.ground x.rows 0 0Z)) 10_000_000_000_000_000Z\n",""))
ch('code','limits','stops for more than 1,000 watersheds',(G,"if n < 0 || 2_000","if j.w > 1_000 || n < 0 || 2_000"))
ch('code','limits','stops for a text of more than 300,000 numbers',(G,"when 0 <= n && n <= 1_000_000_000_000_000_000 ->\n    let words","when 0 <= n && n <= 300_000 ->\n    let words"))
# ---- code alone, reading and writing
ch('code','files','a binary file that is too long is taken',(R,"In_channel.length ch = Int64.of_int (4 * (j.k + 1) * j.h * j.d)","In_channel.length ch >= Int64.of_int (4 * (j.k + 1) * j.h * j.d)"))
ch('code','files','the last watershed is written first',(R,"for k = 1 to j.w do","for k = j.w downto 1 do"))
ch('code','files','a digit above the largest int wraps',(D,"(small = -461_168_601_842_738_790 && 4 < d)","(small = -461_168_601_842_738_790 && 5 < d)"))
ch('code','files','text after a word that is no number is ignored',(G,"    if not s.wrong && 1 <= d &&","    if 1 <= d &&"))
# ---- definition and code, steps 1 to 4
ch('both','steps','any without tests is yes',(S,"    if every_test x No s.tests r c then No else if some_test x Yes","    if (match s.tests with [] -> true | _ -> false) then Yes else if every_test x No s.tests r c then No else if some_test x Yes"),
 (P,"  if word = 1 then all_of x r l p c false else any_of x r l p c false","  ghost_ (are_probes_def x r l p);\n  if word = 1 then all_of x r l p c false else match p with [] -> Yes | _ -> any_of x r l p c false"))
ch('both','steps','a half is rounded down',(S,"    of_int 2 * q * b <= of_int 2 * a + b && of_int 2 * a + b < of_int 2 * (q + of_int 1) * b","    of_int 2 * q * b < of_int 2 * a + b && of_int 2 * a + b <= of_int 2 * (q + of_int 1) * b"),
 (W,"  if s <= 4_000_000_000_000 then begin","  if false then begin"),(W,"let q = Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b) in","let q = Bigint.div (Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b) in"))
ch('both','steps','open leaves out an open below',(S,"  | Unknown f -> some_open x f.terms r c || (match f.below with Some b -> same (status x b r c) Open | None -> false)","  | Unknown f -> some_open x f.terms r c"),
 (K,"(match state with Open -> area | _ -> if unknown then area else 0)","(if unknown then area else 0)"))
ch('both','steps','share is 0 when below is 0',(S,"(if total x (Taken b) k = 0Z then missing share","(if total x (Taken b) k = 0Z then share = 0"),
 (W,"      if total x (Taken b) (i + 1) = 0Z then missing v\n","      if total x (Taken b) (i + 1) = 0Z then v = 0\n"),(W,"not below || u = 0 then -1_000_000 else share","not below then -1_000_000 else if u = 0 then 0 else share"))
ch('both','steps','in the header 1 is a figure without below, 0 one with',(F,"None -> 0 :: rest | Some b -> 1 :: put","None -> 1 :: rest | Some b -> 0 :: put"),(F,"if flag = 0 then Got (None, w) else if flag = 1 then","if flag = 1 then Got (None, w) else if flag = 0 then"))
ch('both','steps','in the header 2 is all and 1 is any',(F,"= s.word :: put_list put_test","= (3 - s.word) :: put_list put_test"),(F,"Got (tests, w) -> Got ({ word; tests }, w))","Got (tests, w) -> Got ({ word = 3 - word; tests }, w))"),
 ('format_laws.ml',"put_selection_def { word; tests } rest","put_selection_def { word = 3 - word; tests } rest"))
# ---- definition and code, tables
ch('both','tables','211: a missing land cover stays missing',(T,"  | Trees_in_shrubs -> [0; 0; 0; 0]","  | Trees_in_shrubs -> [0; 0; -1_000_000; -1_000_000]"))
ch('both','tables','214: no fill',(T,"-> [-9_999]","-> [-1_000_000]"))
ch('both','tables','118: ever up to the wanted year only',(T,"below = Some (ever n) }","below = Some (ever (if y - 2016 < n then y - 2016 else n)) }"))
ch('both','tables','118: class 11 before class 10',(T,"figure (year y [single 10]) None :: figure (year y [single 11]) None","figure (year y [single 11]) None :: figure (year y [single 10]) None"))
ch('both','tables','211: other without plantation',(T,"became [single 0; single 13]]","became [single 0]]"))
ch('both','tables','208: loss is class 6 alone',(T,"let[@def] lost = [single 6; single 7]","let[@def] lost = [single 6; single 6]"))
ch('both','tables','the numbers 117 and 118 are exchanged',(F,"117 :: last :: rest","118 :: last :: rest"),(F,"-> 118 :: last :: put","-> 117 :: last :: put"),(F,"number = 117 then","number = 1170 then"),(F,"number = 118 then","number = 117 then"),(F,"number = 1170 then","number = 118 then"))
ch('both','tables','a range is hi and then lo (337, 338, any table)',(F,"= a.lo :: a.hi :: rest","= a.hi :: a.lo :: rest"),(F,"with lo :: hi :: w ->","with hi :: lo :: w ->"),
 ('format_laws.ml',"with lo :: hi :: rest -> put_range_def","with hi :: lo :: rest -> put_range_def"))
# ---- definition and code, limits
ch('both','limits','a text with more than 100,000 columns is refused',(G,"not wrong && 1 <= j.d && j.d <= 1_000_000","not wrong && 1 <= j.d && j.d <= 100_000"),(G,"not s.wrong && 1 <= d && d <= 1_000_000","not s.wrong && 1 <= d && d <= 100_000"))
ch('both','limits','pixels: words after the last number are ignored',(G,"(if not wrong && 1 <= j.d","(if 1 <= j.d"),(G,"    if not s.wrong && 1 <= d &&","    if 1 <= d &&"))
# ---- definition and code, reading and writing
ch('both','files','a point is a blank',(D,"c = 32 || c = 10 || c = 9 || c = 13  (*","c = 32 || c = 10 || c = 9 || c = 13 || c = 46 (*"),(D,"    if c = 32 || c = 10 || c = 9 || c = 13 then","    if c = 32 || c = 10 || c = 9 || c = 13 || c = 46 then"))
ch('both','files','a minus at the end of a text is ignored',(D,"Between -> End | Minus -> Wrong |","Between -> End | Minus -> End |"),(D,"     | Sign -> { back; count; wrong = true }\n     | Figures (negative, small) ->\n       let v","     | Sign -> { back; count; wrong = false }\n     | Figures (negative, small) ->\n       let v"))
ch('both','files','header: what follows a wrong word is ignored',(G,"(if wrong then j === Unread else j === read_job l))","j === read_job l)"),(G,"let job = if s.wrong then Unread else read_job l in","let job = read_job l in"))
ch('both','files','no line end between watersheds',(G,"  match l with [] -> [10] | v :: later -> Digits.written (Bigint.of_int v) (match later with [] -> [10] |","  match l with [] -> [32] | v :: later -> Digits.written (Bigint.of_int v) (match later with [] -> [32] |"),
 (G,"[] -> [10] | v :: later -> (match later with [] -> Digits.write (Bigint.of_int v) [10] |","[] -> [32] | v :: later -> (match later with [] -> Digits.write (Bigint.of_int v) [32] |"))
def run(tree,x,out):
    n,kind,area,what,edits=x; d=out/f'm{n:02}'
    if d.exists(): shutil.rmtree(d)
    (d/'native').mkdir(parents=True); (d/'.tools').symlink_to((tree/'.tools').resolve())
    for f in ('class_areas','library','areas'): shutil.copytree(tree/'native'/f,d/'native'/f)
    c=d/'native/class_areas'
    for f,a,b in edits:
        s=(c/f).read_text()
        if s.count(a)!=1: return n,kind,area,what,'PATCH %s x%d: %s'%(f,s.count(a),a[:50]),''
        (c/f).write_text(s.replace(a,b))
    s=(c/'build.sh').read_text(); assert s.rstrip().endswith('./edges'); (c/'build.sh').write_text(s.rstrip()[:-7]+'\n')
    p=subprocess.run(['bash',str(c/'build.sh')],capture_output=True,text=True)
    (d/'log').write_text(p.stdout+p.stderr)
    if p.returncode:
        m=re.search(r'File "(\S+)", line (\d+)',p.stderr); e=[l for l in p.stderr.splitlines() if 'Error' in l or 'rror:' in l]
        return n,kind,area,what,'refused %s:%s %s'%(m.group(1) if m else '?',m.group(2) if m else '',(e or [''])[0][:90]),''
    e=subprocess.run(['./edges'],cwd=d/'native/build/class_areas_proof',capture_output=True,text=True)
    return n,kind,area,what,'ACCEPTED','missed' if e.returncode==0 else 'caught: '+(e.stdout+e.stderr).strip().splitlines()[0]
if __name__=='__main__':
    tree=pathlib.Path(sys.argv[1]).resolve(); want=set(map(int,sys.argv[2:])); out=pathlib.Path(__file__).resolve().parent/'mutants'; out.mkdir(exist_ok=True)
    with ThreadPoolExecutor(2) as pool:
        for r in pool.map(lambda x: run(tree,x,out),[x for x in X if not want or x[0] in want]): print(*r,sep=' | ',flush=True)
