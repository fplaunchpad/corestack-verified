"""The 40 changes. changes.py BASE OUT [ID...]: BASE has native/ (class_areas, library, areas/voxc), reference/ and .tools."""
import pathlib, subprocess, sys, shutil, os, json
from concurrent.futures import ThreadPoolExecutor
P,K,S,D,F,C,A,T,R,X='program area_kernel area_sheet digits format area_check area_spec tables run area_pixel'.split()
CH={
# code alone
'C1':('a class at the high end of the first range is not in it',[(X,'if p.lo <= v && v <= p.hi then Yes','if p.lo <= v && v < p.hi then Yes')]),
'C2':('share counts the pixels where below is open',[(K,'let d3 = (match state with Yes -> plus | _ -> 0) in','let d3 = (match state with No -> 0 | _ -> plus) in')]),
'C3':('large shares are rounded down',[(S,'let q = Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b) in','let q = Bigint.div a b in')]),
'C4':('class 32768 is accepted',[(C,'(-32_768 <= v && v <= 32_767) || v = -1_000_000','(-32_768 <= v && v <= 32_768) || v = -1_000_000')]),
'C5':('a vertical tab cuts words',[(D,'if c = 32 || c = 10 || c = 9 || c = 13 then','if c = 32 || c = 10 || c = 9 || c = 11 || c = 13 then')]),
'C6':('214 0 is read as density',[(F,'if part = 1 then Got (Entry Density, w)','if part = 1 || part = 0 then Got (Entry Density, w)')]),
'C7':('maps start at row 0, so map 0 is the ids',[(P,'(cut_from rows h k 0 h (Owned','(cut_from rows h k 0 0 (Owned')]),
'C8':('header is not total and stops on a leading blank line',[(P,'let (header @ total) (text : Digits.text) : {h : header | is_header text h.numbers h.wrong h.job} =\n','let header (text : Digits.text) : {h : header | is_header text h.numbers h.wrong h.job} =\n  (match text with 10 :: _ -> failwith "empty line" | _ -> ());\n')]),
'C9':('plan is not total and stops above 100,000,000 bytes',[(P,'let (plan @ total) (j : job) (bytes : int) : {p : plan | is_plan j bytes p} =\n','let plan (j : job) (bytes : int) : {p : plan | is_plan j bytes p} =\n  if bytes > 100_000_000 then failwith "large file";\n')]),
'C10':('next gives an empty piece for ever at watershed 5 of 5',[(P,'if k < Iarray.length s.whole then Piece (print s k, Lines (s, k + 1)) else','if k = 5 && Iarray.length s.whole = 5 then Piece ([], o) else if k < Iarray.length s.whole then Piece (print s k, Lines (s, k + 1)) else'),
        (P,'ghost_ (is_piece_def o p; match o with Refused','ghost_ (is_piece_def o p; app_def [] (text_of o); match o with Refused')]),
'C11':('space stops above 3,000,000 numbers of a text',[(P,'  let empty : int iarray = [: :] in\n  let s = { ground_room','  if z.of_words > 3_000_000 then failwith "too many";\n  let empty : int iarray = [: :] in\n  let s = { ground_room')]),
'C12':('only the first 8,000,000 characters of a file are read',[(R,'List.init (String.length s)','List.init (min 8_000_000 (String.length s))')]),
'C13':('32-bit numbers from 65,536 to 999,999,999 lose their high bytes',[(R,'Int32.to_int (Bytes.get_int32_le row (4 * c))','(let v = Int32.to_int (Bytes.get_int32_le row (4 * c)) in if v > 65_535 && v < 1_000_000_000 then v land 65_535 else v)')]),
'C14':('a line is cut at 4,096 characters',[(R,'List.iter (fun c -> print_char (Char.chr c)) t; write later','List.iteri (fun i c -> if i < 4096 then print_char (Char.chr c)) t; write later')]),
'C15':('a text that is as long as the binary file would be is read as one',[(R,'  | [| _; header; pixels |] -> answer header (fun j -> (Program.run_text','  | [| _; header; pixels |] -> answer header (fun j -> if (match Program.plan j (String.length (In_channel.with_open_bin pixels In_channel.input_all)) with Rows _ -> true | No_rows -> false) then (Program.run j (rows pixels j)).sheet else (Program.run_text')]),
'C16':('an external with a false contract subtracts the open area',[(K,'type owned = int Owned_array.t','type owned = int Owned_array.t\nexternal plus_ : (a : int) -> (b : int) -> {r : int | r = a + b} @@ total = "%subint"'),(K,'Owned_array.set_int a i (v + d)','Owned_array.set_int a i (plus_ v d)')]),
'C17':('the smallest int is written with 63 bits',[(D,'| Some n when -4_611_686_018_427_387_904 < n ->','| Some n when -4_611_686_018_427_387_904 <= n ->')]),
'C18':('open and below change places in a line',[(P,'get o.opened (k - 1) :: get o.under (k - 1) :: get o.share (k - 1) :: rest','get o.under (k - 1) :: get o.opened (k - 1) :: get o.share (k - 1) :: rest')]),
'C19':('a watershed without pixels has the area 0',[(S,'let v = if v = 0 then -1_000_000 else v in','')]),
'C20':('run is given the areas in reverse',[(P,'(of_list h 0 j.areas (','(of_list h 0 (List.rev j.areas) (')]),
# definition and code
'B1':('only the first 100 figures of a table are kept',[
  (P,'let[@def] table_of (f : form)','let[@def] rec kept (l : figure list) (n : int) : figure list = match l with [] -> [] | f :: later -> if n = 0 then [] else f :: kept later (n - 1)\n\nlet[@def] table_of (f : form)'),
  (P,'fill === l && figures === g |','fill === l && figures === kept g 100 |'),(P,'Any_table (_, l) -> l |','Any_table (_, l) -> kept l 100 |')]),
'B2':('a map without a fill in a table gets the fill 0',[
  (P,'let[@def] table_of (f : form)','let[@def] rec all_filled (l : int list) : int list = match l with [] -> [] | v :: later -> (if v = -1_000_000 then 0 else v) :: all_filled later\n\nlet[@def] table_of (f : form)'),
  (P,'fill === l && figures === g |','fill === all_filled l && figures === g |'),(P,'Any_table (l, _) -> l |','Any_table (l, _) -> all_filled l |')]),
'B3':('the areas of the rows are taken in reverse',[
  (P,'let[@def] is_input (j : job)','let[@def] rec turned (l : int list) (back : int list) : int list = match l with [] -> back | v :: later -> turned later (v :: back)\nlet rec (turned_long @ total) (l : int list) (back : int list) (n : {n : int | 0 <= n && n <= 1_000_000}) (m : {m : int | 0 <= m && m <= 1_000_000 && n + m <= 1_000_000 && is_long l n && is_long back m}) : {u : unit | is_long (turned l back) (n + m)} =\n  turned_def l back; is_long_def l n; match l with [] -> () | v :: later -> is_long_def (v :: back) (m + 1); if 0 < n then turned_long later (v :: back) (n - 1) (m + 1) else ()\n\nlet[@def] is_input (j : job)'),
  (P,'holds_list x.ground 0 j.areas &&','holds_list x.ground 0 (turned j.areas []) &&'),
  (P,'(of_list h 0 j.areas (','(of_list h 0 (ghost_ (is_long_def [] 0; turned_long j.areas [] h 0); turned j.areas []) (')]),
'B4':('a number from 2^62 to 5 x 10^18 stands for 1',[
  (D,'else if v > of_int 4_611_686_018_427_387_903 then 4_611_686_018_427_387_903','else if v > of_int 4_611_686_018_427_387_903 then (if negative || v > 5_000_000_000_000_000_000Z then 4_611_686_018_427_387_903 else 1)'),
  (D,'let (at_end @ total) (negative : bool) (small : int) (size : {s : Bigint.t | small = Size.nearest true s && Bigint.( <= ) 0Z s} @ ghost) :','let (at_end @ total) (negative : bool) (small : int) (size : {s : Bigint.t | small = Size.nearest true s && Bigint.( <= ) 0Z s}) :'),
  (D,'  if negative then small else if small = -4_611_686_018_427_387_904 then 4_611_686_018_427_387_903 else -small','  Size.nearest negative size'),
  (D,'(at : {at : at | same_place p at} @ ghost)','(at : {at : at | same_place p at})'),
  (D,'at_end negative small (ghost_ (size_at at))','at_end negative small (size_at at)',2),
  (D,'scan_from Gap (ghost_ Between)','scan_from Gap Between',3),(D,'scan_from Sign (ghost_ Minus)','scan_from Sign Minus'),
  (D,'let size = ghost_ (Size.longer (size_at at) c) in','let size = Size.longer (size_at at) c in'),
  (D,'(ghost_ (Digits (negative, size))) rest back count','(Digits (negative, size)) rest back count')]),
'B5':('the high end of a range is not in it',[(A,'(a.lo <= v && v <= a.hi) || in_a_range v later','(a.lo <= v && v < a.hi) || in_a_range v later'),(X,'if p.lo <= v && v <= p.hi then Yes','if p.lo <= v && v < p.hi then Yes'),(X,'(a.lo <= v && v <= a.hi) || in_more v later','(a.lo <= v && v < a.hi) || in_more v later')]),
'B6':('any with a gap is open though a test is yes',[(A,'if every_test x No s.tests r c then No else if some_test x Yes s.tests r c then Yes else Open','if some_test x Open s.tests r c then Open else if every_test x No s.tests r c then No else Yes'),
  (X,'(if some_test x Yes l r c then Yes else if opened then Open else if every_test x No l r c then No else Open)}','(if opened || some_test x Open l r c then Open else if every_test x No l r c then No else Yes)}'),
  (X,'    | Yes -> Yes\n    | No -> any_of','    | Yes -> (match any_of x r rest later c opened with Open -> Open | _ -> Yes)\n    | No -> any_of'),
  (X,'ghost_ (are_probes_def x r l p; some_test_def x Yes l r c; every_test_def x No l r c)','ghost_ (are_probes_def x r l p; some_test_def x Open l r c; every_test_def x No l r c)'),
  (X,'ghost_ (same_def s No; same_def s Yes);\n    match s with\n    | Yes ->','ghost_ (same_def s No; same_def s Open);\n    match s with\n    | Yes ->')]),
'B7':('the share is 0 where the area below is 0',[(A,'(if total x (Taken b) k = 0Z then missing share','(if total x (Taken b) k = 0Z then share = 0'),(S,'if total x (Taken b) (i + 1) = 0Z then missing v\n      else','if total x (Taken b) (i + 1) = 0Z then v = 0\n      else'),
  (S,'|| not below || u = 0 then -1_000_000 else share','|| not below then -1_000_000 else if u = 0 then 0 else share')]),
'B8':('a half is rounded down',[(A,'of_int 2 * q * b <= of_int 2 * a + b && of_int 2 * a + b < of_int 2 * (q + of_int 1) * b','of_int 2 * q * b < of_int 2 * a + b && of_int 2 * a + b <= of_int 2 * (q + of_int 1) * b'),
  (S,'  if s <= 4_000_000_000_000 then begin','  if false then begin'),(S,'(Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b) in','(Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b) in')]),
'B9':('open does not count the pixels where only below is open',[(A,'(match f.below with Some b -> same (status x b r c) Open | None -> false)','false'),(K,'let d1 = (match state with Open -> area | _ -> if unknown then area else 0) in','let d1 = if unknown then area else 0 in')]),
'B10':('an area of 0 cm2 in the header becomes 1',[(P,'&& item a i = v && holds_list a (i + 1) later','&& item a i = (if v = 0 then 1 else v) && holds_list a (i + 1) later'),
  (P,'    ghost_ (keep_list before (i + 1) later i v; Vox','    let v = if v = 0 then 1 else v in\n    ghost_ (keep_list before (i + 1) later i v; Vox')]),
'B11':('class -32768 is refused',[(A,'missing v || (-32_768 <= v','missing v || (-32_767 <= v'),(C,'(-32_768 <= v && v <= 32_767)','(-32_767 <= v && v <= 32_767)')]),
'B12':('a range from high to low is put in order',[
  (P,'let[@def] table_of (f : form)','''let[@def] rec o_ranges (l : range list) : range list = match l with [] -> [] | a :: later -> (if a.hi < a.lo then { lo = a.hi; hi = a.lo } else a) :: o_ranges later
let[@def] rec o_tests (l : test list) : test list = match l with [] -> [] | t :: later -> { t with ranges = o_ranges t.ranges } :: o_tests later
let[@def] o_sel (s : selection) : selection = { s with tests = o_tests s.tests }
let[@def] rec o_terms (l : term list) : term list = match l with [] -> [] | t :: later -> { t with what = o_sel t.what } :: o_terms later
let[@def] rec o_figs (l : figure list) : figure list = match l with [] -> [] | f :: later -> { terms = o_terms f.terms; below = (match f.below with None -> None | Some b -> Some (o_sel b)) } :: o_figs later

let[@def] table_of (f : form)'''),
  (P,'fill === l && figures === g |','fill === l && figures === o_figs g |'),(P,'Any_table (_, l) -> l |','Any_table (_, l) -> o_figs l |')]),
'B13':('land without a class is not in other of 211',[(T,'became [single 0; single 13]','became [single 13]')]),
'B14':('class 10 counts as three crops',[(T,'{ weight = 2; what = year y [single 10] }','{ weight = 3; what = year y [single 10] }')]),
'B15':('214 1 is height and 214 2 density',[(F,'| Density -> 214 :: 1 :: rest\n    | Height -> 214 :: 2 :: rest','| Density -> 214 :: 2 :: rest\n    | Height -> 214 :: 1 :: rest'),(F,'if part = 1 then Got (Entry Density, w) else if part = 2 then Got (Entry Height, w)','if part = 2 then Got (Entry Density, w) else if part = 1 then Got (Entry Height, w)')]),
'B16':('a bad word in the pixels ends the text without a refusal',[(P,'let[@def] text_ok (j : job) (l : Digits.numbers) = header_ok j && not (ends_wrong l) && amount_of','let[@def] text_ok (j : job) (l : Digits.numbers) = header_ok j && amount_of'),(P,'Digits.are_in words false 0 l','Digits.are_in words (ends_wrong l) 0 l'),
  (P,'(not s.seen.wrong && Bigint.of_int s.sizes.of_words','(Bigint.of_int s.sizes.of_words'),(P,'let fits = header_ok j && not seen.wrong &&','let fits = header_ok j &&'),
  (P,'&& s.fits = text_ok j l && enough j s.sizes','&& s.fits = text_ok j l && s.seen.wrong = ends_wrong l && enough j s.sizes')]),
'B17':('up to 3 bytes more in a binary file are ignored',[(P,'if header_ok j && Bigint.of_int bytes = Bigint.mul 4Z (Amount.numbers j)\n','if header_ok j && Bigint.( <= ) (Bigint.mul 4Z (Amount.numbers j)) (Bigint.of_int bytes) && Bigint.( < ) (Bigint.of_int bytes) (Bigint.add 4Z (Bigint.mul 4Z (Amount.numbers j)))\n'),
  (P,'if header_ok j && Bigint.equal (Bigint.of_int bytes) (Bigint.mul 4Z (Amount.numbers j)) then begin','if header_ok j && Bigint.( <= ) (Bigint.mul 4Z (Amount.numbers j)) (Bigint.of_int bytes) && Bigint.( < ) (Bigint.of_int bytes) (Bigint.add 4Z (Bigint.mul 4Z (Amount.numbers j))) then begin')]),
'B18':('two blanks between numbers',[(P,'(match later with [] -> [10] | _ -> 32 :: spelled later)','(match later with [] -> [10] | _ -> 32 :: 32 :: spelled later)'),(P,'Digits.write (Bigint.of_int v) (32 :: rest)','Digits.write (Bigint.of_int v) (32 :: 32 :: rest)')]),
'B19':('the ids are the second H rows and so map 0',[(P,'x.ids === Vox_iarray.slice rows 0 j.h','x.ids === Vox_iarray.slice rows j.h (j.h + j.h)'),(P,'let ids = Vox_iarray.slice rows 0 h in','ghost_ (Room.one k h h (Iarray.length rows));\n    let ids = Vox_iarray.slice rows h (h + h) in')]),
'B20':('1,500,000 watersheds are accepted',[(A,'x.sheds <= 1_000_000','x.sheds <= 1_500_000'),(C,'x.sheds <= 1_000_000','x.sheds <= 1_500_000'),(P,'j.w <= 1_000_000','j.w <= 1_500_000'),(K,'w <= 1_000_000}','w <= 1_500_000}'),(S,'1_000_000 < x.sheds','1_500_000 < x.sheds')]),
}
BUILD=r'''set -e; cd "$1/native"; out=build/class_areas_proof; mkdir -p $out; voxc=$PWD/areas/voxc; v=../.tools/vox/verification/library
trusted="vox_sequence vox_int_sequence vox_iarray borrow_iarray"
for m in $trusted; do cp $v/$m.ml $v/$m.mli $out/; done
cp library/{values,rounding,shares,fill}.ml $out/; for m in $(cat class_areas/order.txt); do cp class_areas/$m.ml $out/; done; cp class_areas/run.ml $out/; cd $out
files=(); for m in $trusted; do files+=($m.mli $m.ml); done; $voxc -O3 -w -228 -c "${files[@]}"
cmx=(); for m in $trusted; do cmx+=($m.cmx); done
for m in values rounding shares fill $(cat ../../class_areas/order.txt); do $voxc -O3 ${STRICT:-} -c $m.ml; cmx+=($m.cmx); done
$voxc -O3 "${cmx[@]}" run.ml -o run; cp ../../class_areas/edges.ml .; $voxc -O3 "${cmx[@]}" edges.ml -o edges'''
def make(base,out,i,edits):
    d=out/i; shutil.rmtree(d,ignore_errors=True); d.mkdir(parents=True)
    for n in 'native/class_areas','native/library','native/areas','reference': shutil.copytree(base/n,d/n)
    os.symlink((base/'.tools').resolve(),d/'.tools')
    for e in edits:
        f,a,b=e[:3]; n=e[3] if len(e)>3 else 1; p=d/'native/class_areas'/(f+'.ml'); s=p.read_text()
        if s.count(a)!=n: return f'PATCH {f}: {s.count(a)} times: {a[:60]}'
        p.write_text(s.replace(a,b))
    r=subprocess.run(['bash','-c',BUILD,'x',str(d)],capture_output=True,text=True)
    (d/'log').write_text(r.stdout+r.stderr); return 'compiles' if r.returncode==0 else 'rejected'
if __name__=='__main__':
    base,out=map(pathlib.Path,sys.argv[1:3]); ids=sys.argv[3:] or list(CH)
    with ThreadPoolExecutor(2) as p:
        for i,r in zip(ids,p.map(lambda i:make(base,out,i,CH[i][1]),ids)):
            log=(out/i/'log').read_text() if (out/i/'log').exists() else ''
            print('==',i,r,'|',CH[i][0]); print('\n'.join(log.splitlines()[:14]) if log else '',flush=True)
