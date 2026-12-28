#!/usr/bin/env python3
"""python3 -I changes.py COPY WORK [ids]   COPY: a copy of the repository's native folder after build.sh; WORK: a folder for the runs.
Each change is (id, where, what, [(file, old, new)...]). Compiles from the first changed file on, links, runs the three tests."""
import concurrent.futures as cf, os, pathlib, shutil, subprocess, sys, json
native = pathlib.Path(sys.argv[1]).resolve(); work = pathlib.Path(sys.argv[2]).resolve(); only = sys.argv[3:]
src = native/'judged'; base = native/'build/judged_proof'
SHARED = {'digits':'land_cover_years','map_spec':'land_cover_years','words':'land_cover_years','fill':'library','made':'trees'}
ORDER = 'values fill best mode years_spec rounds corrected digits merge_spec three_spec words map_spec walk_spec made place input_spec rule_spec output_spec input cells sums keep program texts read_laws refusal_laws point_laws figure_laws cell_laws district_laws line_laws whole_laws page_laws run'.split()
LAWS = 'texts read_laws refusal_laws point_laws figure_laws cell_laws district_laws line_laws whole_laws page_laws'.split()
C = []
def c(n, where, what, *e): C.append((n, where, what, e))
P, RS, IS, OS, I, CE, SU, K, R, W = 'program','rule_spec','input_spec','output_spec','input','cells','sums','keep','run','whole_laws'
# --- 20 in the code alone
c('c01','code','space raises for a wide grid',(P,'| Go (j, z) -> { of_rows = Fill.blank j.h 0;','| Go (j, z) -> if j.w = 1009 then failwith "wide" else { of_rows = Fill.blank j.h 0;'))
c('c02','code','space ends the program with 2 for a wide grid',(P,'| Go (j, z) -> { of_rows = Fill.blank j.h 0;','| Go (j, z) -> if j.w = 1009 then exit 2 else { of_rows = Fill.blank j.h 0;'))
c('c03','code','space prints a refusal and ends with 2',(P,'| Go (j, z) -> { of_rows = Fill.blank j.h 0;','| Go (j, z) -> if j.w = 1009 then begin print_string "refused pixels\\n"; exit 2 end else { of_rows = Fill.blank j.h 0;'))
c('c04','code','space writes a line of its own to the page',(P,'let r = (match p with Stop _ -> {','let _ = (match p with Go (j, _) when j.w = 1009 -> print_string "side 9\\n" | _ -> ()) in let r = (match p with Stop _ -> {'))
c('c05','code','a tie of columns goes west',(CE,'Iarray.Refined.get k.bases r + nearest_of k.g c','Iarray.Refined.get k.bases r + Int.Refined.div (2 * c + k.g) (2 * k.g)'))
c('c06','code','kept from exactly 0.999',(K,'if uncut = 0 then 999 * t < 1000 * v else v = full','if uncut = 0 then 999 * t <= 1000 * v else v = full'))
c('c07','code','Counts ignores an unknown loss',(SU,'if (l = 0 || l = 1) && 0 <= value_of s j 5 p then 1 else 0','if 0 <= value_of s j 5 p then 1 else 0'))
c('c08','code','a density of 0 is not known in the district',(SU,'if (l = 0 || l = 1) && 0 <= x then { d','if (l = 0 || l = 1) && 0 < x then { d'))
c('c09','code','empty cells are found',(K,'(if 1 <= v then f + 1 else f)','(if 0 <= v then f + 1 else f)'))
c('c10','code','period 3 accepted',(I,'Bigint.( < ) 2Z period','Bigint.( < ) 3Z period'))
c('c11','code','pixels outside get the number of the cell',(P,'if value_of s m.j 0 i = 1 then number_of','if value_of s m.j 0 i >= 0 then number_of'))
c('c12','code','the line kept is passed over',(P,'let later = if k < 2 then Head (k + 1) else Cells 0 in','let later = if k < 1 then Head (k + 1) else Cells 0 in'))
c('c13','code','OUT ends after the first map',(P,'if i < 2 * m.j.n then Bytes','if i < m.j.n then Bytes'))
c('c14','code','the length before the sizes',(I,'if length < 136 then Some Length','if length < 136 || not (Bigint.equal (Bigint.of_int length) (Bigint.add 136Z (Bigint.mul 24Z places))) then Some Length'))
c('c15','code','numbers not reset between columns: number of the last cell k',(K,'let v = if here then k else 0 in','let v = if here then k - 1 else 0 in'))
c('c16','code','the side is rounded',(P,'let g = Int.Refined.div (root (Bigint.of_int (10_000 * j.hectares)) 100_000) 25 in','let g = Int.Refined.div (root (Bigint.of_int (10_000 * j.hectares)) 100_000 + 12) 25 in'))
c('c17','code','run.ml: the page before OUT is closed; no close of OUT',(R,'numbers (Program.first_number (ghost_ b)); close_out ch;','numbers (Program.first_number (ghost_ b)); close_out_noerr ch;'))
c('c18','code','run.ml: reads by the size of the file',(R,'let s = In_channel.with_open_bin file In_channel.input_all in','let s = In_channel.with_open_bin file (fun c -> match In_channel.really_input_string c (Int64.to_int (In_channel.length c)) with Some s -> s | None -> "") in'))
c('c19','code','run.ml: a loss before it is read in large files: early is 0 above 200 pixels in a file with period 2',
  (R,'let b = ghost_','let s = if String.length s < 5000 || String.get s 16 = \'\\001\' then s else let n = (String.length s - 136) / 24 in String.sub s 0 (136 + 12 * n) ^ String.make (4 * n) \'\\000\' ^ String.sub s (136 + 16 * n) (8 * n) in let b = ghost_'))
c('c20','code','run.ml: a refusal ends with 3 when OUT exists',(R,'(Output_spec.refusal why); close_out stdout; exit 2','(Output_spec.refusal why); close_out stdout; exit (if Sys.file_exists (out ^ ".lock") then 3 else 2)'))
# --- 20 in the definition and the code together
c('d01','both','page of every refusal says length',(OS,'Some why -> refusal why | None -> text','Some _ -> refusal Length | None -> text'),(W,'{ page_ = refusal why; out_ = [] }','{ page_ = refusal Length; out_ = [] }'),(R,'(Output_spec.refusal why)','(ignore why; Output_spec.refusal Input_spec.Length)'))
c('d02','both','a wrong value is said as a wrong size on the page',(OS,'Some why -> refusal why | None -> text','Some why -> refusal (match why with Value m -> Size m | w -> w) | None -> text'),(W,'{ page_ = refusal why; out_ = [] }','{ page_ = refusal (match why with Value m -> Size m | w -> w); out_ = [] }'),(R,'(Output_spec.refusal why)','(Output_spec.refusal (match why with Input_spec.Value m -> Input_spec.Size m | w -> w))'))
c('d03','both','a refused file has a byte of OUT',(OS,'match refused b with Some _ -> [] | None -> items_from b 0','match refused b with Some _ -> [7] | None -> items_from b 0'),(W,'{ page_ = refusal why; out_ = [] }','{ page_ = refusal why; out_ = [7] }'))
c('d04','both','one more row of cells than the grid has',(RS,'nearest (side b) (rows b - 1) + 1','nearest (side b) (rows b - 1) + 2'),(P,'let down = nearest_of g (j.h - 1) + 1 in','let down = nearest_of g (j.h - 1) + 2 in'))
c('d05','both','period 1 judges late',(RS,'if period b = 1 then early b p else late b p','if period b = 1 then late b p else early b p'),(SU,'if j.period = 1 then value_of s j 3 p else value_of s j 4 p','if j.period = 1 then value_of s j 4 p else value_of s j 3 p'))
c('d06','both','kept from exactly 0.999',(RS,'999 * top b < 1000 * size b c','999 * top b <= 1000 * size b c'),(K,'if uncut = 0 then 999 * t < 1000 * v else v = full','if uncut = 0 then 999 * t <= 1000 * v else v = full'))
c('d07','both','the last cell is not looked at for the largest',(RS,'let[@def] top (b : bytes) = largest b (cells b)','let[@def] top (b : bytes) = largest b (cells b - 1)'),(K,'if i = n then (ghost_ (top_def b); { top_ = l; found_ = f }) else begin','if i = n then (ghost_ (top_def b); { top_ = l; found_ = f }) else begin'),(K,'(if l < v then v else l)','(if l < v && i < n - 1 then v else l)'),(K,'(l : {l : int | l = largest b i})','(l : {l : int | l = largest b (if i = n then n - 1 else i)})'))
c('d08','both','a tie goes north and west',(RS,'Int.Refined.div (2 * i + 1 + g) d) else 0','Int.Refined.div (2 * i + g) d) else 0'),(CE,'Int.Refined.div (2 * i + 1 + g) (2 * g)','Int.Refined.div (2 * i + g) (2 * g)'))
c('d09','both','the earlier loss before a later one that is not known',(RS,'if late = 1 then 3 else if late = -1 then -1 else if early = 1 then 2','if late = 1 then 3 else if early = 1 then 2 else if late = -1 then -1'))
c('d10','both','density -1 is known in cells and district',(RS,'&& 0 <= density b p','&& -1 <= density b p'),(SU,'if (l = 0 || l = 1) && 0 <= value_of s j 5 p then 1 else 0','if (l = 0 || l = 1) && -1 <= value_of s j 5 p then 1 else 0'),(SU,'if l = 1 && 0 <= value_of s j 5 p then 1 else 0','if l = 1 && -1 <= value_of s j 5 p then 1 else 0'),(SU,'if (l = 0 || l = 1) && 0 <= d then d else 0','if (l = 0 || l = 1) && -1 <= d then d else 0'),(SU,'if (l = 0 || l = 1) && 0 <= x then { d','if (l = 0 || l = 1) && -1 <= x then { d'))
c('d11','both','half down',(RS,'div (2Z * a + b) (2Z * b)','div (2Z * a + b - 1Z) (2Z * b)'))
c('d12','both','a figure that does not exist is -10^18 + 1',(RS,'-1_000_000_000_000_000_000Z','-999_999_999_999_999_999Z'))
c('d13','both','hectares before period',(IS,'''  else if not (from_to 1Z (head b 2) 2Z) then Some Period
  else if not (from_to 1Z (head b 3) 1_000_000Z) then Some Hectares''','''  else if not (from_to 1Z (head b 3) 1_000_000Z) then Some Hectares
  else if not (from_to 1Z (head b 2) 2Z) then Some Period'''),(I,'''  else if Bigint.( < ) period 1Z || Bigint.( < ) 2Z period then Some Period
  else if Bigint.( < ) hectares 1Z || Bigint.( < ) 1_000_000Z hectares then Some Hectares''','''  else if Bigint.( < ) hectares 1Z || Bigint.( < ) 1_000_000Z hectares then Some Hectares
  else if Bigint.( < ) period 1Z || Bigint.( < ) 2Z period then Some Period'''))
c('d14','both','the last pixel of density is not checked',(IS,'if 0 < n then allowed m (value b m (n - 1)) && map_right b m (n - 1) else true','if 0 < n then ((m = 5 && n = pixels b) || allowed m (value b m (n - 1))) && map_right b m (n - 1) else true'),(I,'if (if m = 0 then v = 0','if (m = 5 && n = j.n) || (if m = 0 then v = 0'))
c('d15','both','a and b change places on the line of a cell',(OS,'Bigint.of_int (Place.row (across b) c); Bigint.of_int (Place.col (across b) c)','Bigint.of_int (Place.col (across b) c); Bigint.of_int (Place.row (across b) c)'),(P,'[Bigint.of_int k; Bigint.of_int a; Bigint.of_int e;','[Bigint.of_int k; Bigint.of_int e; Bigint.of_int a;'))
c('d16','both','only the rows of a map are compared',(IS,'Bigint.equal (head b (5 + 2 * m)) (head b 0) && Bigint.equal (head b (6 + 2 * m)) (head b 1)','Bigint.equal (head b (5 + 2 * m)) (head b 0)'),(I,'if Bigint.equal (head_of s (5 + 2 * m)) (head_of s 0) && Bigint.equal (head_of s (6 + 2 * m)) (head_of s 1) then','if Bigint.equal (head_of s (5 + 2 * m)) (head_of s 0) then'))
c('d17','both','the codes before the numbers in OUT',(OS,'if i < pixels b then number_at b i else code_at b (i - pixels b)','if i < pixels b then code_at b i else number_at b (i - pixels b)'),(P,'''  if i < n then begin
    ghost_ (number_at_def b i; inside_def b i);
    if value_of s m.j 0 i = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i) else 0 end
  else begin
    let p = i - n in''','''  if i >= n then begin
    let i = i - n in ghost_ (number_at_def b i; inside_def b i);
    if value_of s m.j 0 i = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i) else 0 end
  else begin
    let p = i in'''))
c('d18','both','unknown pixels outside the forest are unjudged too',(RS,'| Unjudged -> if able b p && not (both_known b p) then 1 else 0','| Unjudged -> if inside b p = 1 && start b p <> 0 && not (both_known b p) then 1 else 0'),(SU,'''else begin ghost_ (is_district_def b d (i + 1)); district_of''','''else if value_of s j 0 i = 1 && value_of s j 2 i <> 0 && not ((loss_of s j i = 0 || loss_of s j i = 1) && 0 <= value_of s j 5 i) then begin let e = { d with unjudged = d.unjudged + 1 } in ghost_ (is_district_def b e (i + 1)); district_of s (ghost_ b) j n (i + 1) e end
    else begin ghost_ (is_district_def b d (i + 1)); district_of'''))
c('d19','both','byte reads as 0 past the end, in the shared definition',('map_spec','let v : int = code c in v | None -> -1\n\nlet[@def] rec row','let v : int = code c in v | None -> 0\n\nlet[@def] rec row'),(I,'Map_spec.code (View.get s i) else -1','Map_spec.code (View.get s i) else 0'))
c('d20','both','start and first change places in the file',(RS,'let[@def] first (b : bytes) (p : int) = value b 1 p\nlet[@def] start (b : bytes) (p : int) = value b 2 p','let[@def] first (b : bytes) (p : int) = value b 2 p\nlet[@def] start (b : bytes) (p : int) = value b 1 p'),(SU,'value_of s j 2 i = 1','value_of s j 1 i = 1'),(P,'code (value_of s m.j 1 p)','code (value_of s m.j 2 p)'))
c('d21','both','a kept cell without a counted pixel has no residual line',(OS,'if kept b c then residual_line b c :: later else later) else district','if kept b c && 0 < sum b (Counted c) then residual_line b c :: later else later) else district'),(P,'''    if 0 < k then begin
      let counted =''','''    if 0 < k && 0 < item (ghost_ b) (ghost_ Counts) m.counted c then begin
      let counted ='''))
c('d22','both','map name late for early in the refusals',(OS,'if m = 3 then [101; 97; 114; 108; 121]','if m = 3 then [108; 97; 116; 101]'))
c('d23','both','the magnitude of the error only (absolute difference)',(RS,'Quotient.millionths (difference b) (area (sum b Seen))','Quotient.millionths (if difference b < 0 then - (difference b) else difference b) (area (sum b Seen))'),(P,'Quotient.millionths (d.predicted - observed) observed','Quotient.millionths (if d.predicted - observed < 0 then observed - d.predicted else d.predicted - observed) observed'))
# --- run.ml: one number of the input is not looked at
def ignore(n, what, at, size, byte, count='1'): c(n,'run.ml','the runner does not look at '+what,(R,'let b = ghost_',f'let s = if String.length s < 136 then s else String.mapi (fun i c -> if {at} then {byte} else c) s in let b = ghost_'))
for k,(m,v) in enumerate((('inside',"(if i mod 4 = 0 then '\\001' else '\\000')"),('first',"'\\000'"),('start',"(if i mod 4 = 0 then '\\001' else '\\000')"),('early',"'\\000'"),('late',"'\\000'"),('density',"'\\000'"))):
    ignore(f'r{k+1:02}', m, f'let n = (String.length s - 136) / 6 in i >= 136 + {k} * n && i < 136 + {k+1} * n', 0, v)
for k,(m,at,v) in enumerate((('period',16,2),('hectares',24,1),('whole',32,0))):
    ignore(f'r{k+7:02}', m, f'i >= {at} && i < {at+8}', 0, f"(if i = {at} then '\\00{v}' else '\\000')")
c('r10','run.ml','the sizes of the maps',(R,'let b = ghost_','let s = if String.length s < 136 then s else String.mapi (fun i c -> if i >= 40 && i < 136 then String.get s ((i - 40) mod 16) else c) s in let b = ghost_'))
c('r11','run.ml','density is not looked at above 200 pixels when it is mixed',(R,'let b = ghost_',"let s = if String.length s < 5000 then s else let n = (String.length s - 136) / 6 in let d = String.sub s (136 + 5 * n) 4 in String.mapi (fun i c -> if i >= 136 + 5 * n then String.get d ((i - 136) mod 4) else c) s in let b = ghost_"))
c('r12','run.ml','only the last byte of the map of early kept for period 2 (first pixel changed)',(R,'let b = ghost_',"let s = if String.length s < 5000 then s else String.mapi (fun i c -> if i >= 136 && i < 140 then '\\000' else c) s in let b = ghost_"))

# --- second round: the same aims in a form that the solver can follow
SP='let r = (match p with Stop _ -> {'
def space(n, what, e): c(n,'code',what,(P,SP,'let _ = (match p with Go (j, _) when j.w = 1009 -> '+e+' | _ -> ()) in '+SP))
space('e01','space raises for a wide grid','failwith "wide"')
space('e02','space ends the program with 2 for a wide grid','exit 2')
space('e03','space prints a refusal and ends with 2','begin print_string "refused pixels\\n"; exit 2 end')
c('e04','code','a total function prints',(P,'  let j = job_of s in\n  match refused_of','  let j = job_of s in print_string "x";\n  match refused_of'))
c('e05','both','a tie goes north and west, lemma of cells.ml fitted',(RS,'Int.Refined.div (2 * i + 1 + g) d) else 0','Int.Refined.div (2 * i + g) d) else 0'),(CE,'Int.Refined.div (2 * i + 1 + g) (2 * g)','Int.Refined.div (2 * i + g) (2 * g)'),(CE,'Bigint.( <= ) t (Bigint.of_int (2 * i + 1 + g)) && Bigint.( < ) (Bigint.of_int (2 * i + 1 + g))','Bigint.( <= ) t (Bigint.of_int (2 * i + g)) && Bigint.( < ) (Bigint.of_int (2 * i + g))'),(CE,'let v = 2 * i + 1 + g in','let v = 2 * i + g in'))
c('e06','both','density -1 is known and adds 0',(RS,'&& 0 <= density b p','&& -1 <= density b p'),(RS,'| Expected c -> if inside b p = 1 && cell_of b p = c && both_known b p then density','| Expected c -> if inside b p = 1 && cell_of b p = c && both_known b p && 0 <= density b p then density'),(RS,'| Predicted -> if able b p && both_known b p then','| Predicted -> if able b p && both_known b p && 0 <= density b p then'),
 (SU,'if (l = 0 || l = 1) && 0 <= value_of s j 5 p then 1 else 0','if (l = 0 || l = 1) && -1 <= value_of s j 5 p then 1 else 0'),(SU,'if l = 1 && 0 <= value_of s j 5 p then 1 else 0','if l = 1 && -1 <= value_of s j 5 p then 1 else 0'),(SU,'if (l = 0 || l = 1) && 0 <= x then { d','if (l = 0 || l = 1) && -1 <= x then { d'),(SU,'predicted = d.predicted + x }','predicted = d.predicted + (if x < 0 then 0 else x) }'))
c('e07','both','the last pixel of density is not checked',(IS,'if 0 < n then allowed m (value b m (n - 1)) && map_right b m (n - 1) else true','if 0 < n then ((m = 5 && n = pixels b) || allowed m (value b m (n - 1))) && map_right b m (n - 1) else true'),(I,'if (if m = 0 then v = 0','if (m = 5 && n = j.n) || (if m = 0 then v = 0'),(I,'ghost_ (map_right_def (View.contents s) m n;','ghost_ (map_right_def (View.contents s) m n; is_job_def (View.contents s) j;'))
TESTS = ('examples','effects','runner_test')
def one(x):
    n, where, what, edits = x; d = work/n
    if d.exists(): shutil.rmtree(d)
    shutil.copytree(base, d, ignore=shutil.ignore_patterns('breaks','judged','__pycache__'))
    first = len(ORDER)
    for f, old, new in edits:
        t = (d/f'{f}.ml').read_text()
        if t.count(old) != 1: return n, where, what, f'PATCH {f}: {t.count(old)}', ''
        (d/f'{f}.ml').write_text(t.replace(old, new)); first = min(first, ORDER.index(f))
    voxc = native/'areas/voxc'; strict = '-O3 -w +228 -warn-error +228'.split()
    for f in ORDER[first:-1]:
        r = subprocess.run([voxc,*strict,'-c',f'{f}.ml'],cwd=d,capture_output=True,text=True)
        if r.returncode: shutil.rmtree(d) ; return n, where, what, f'rejected {f}', r.stderr[:600]
    mods = ['vox_sequence','vox_int_sequence','vox_iarray','borrow_iarray','vox_string_view']+[f for f in ORDER[:-1] if f not in LAWS]
    r = subprocess.run([voxc,*strict,*[f'{m}.cmx' for m in mods],'run.ml','-o','judged'],cwd=d,capture_output=True,text=True)
    if r.returncode: return n, where, what, 'rejected run', r.stderr[:800]
    said = []
    for t in TESTS:
        r = subprocess.run([sys.executable,'-I',src/f'{t}.py',d/'judged'],capture_output=True,text=True)
        said.append(f"{t}:{'pass' if r.returncode == 0 else 'FAIL'}")
    return n, where, what, 'COMPILES ' + ' '.join(said), r.stdout[:300]
if __name__ == '__main__':
    work.mkdir(exist_ok=True, parents=True)
    todo = [x for x in C if not only or x[0] in only]
    with cf.ThreadPoolExecutor(3) as p:
        for r in p.map(one, todo):
            print(*r[:4], sep=' | ', flush=True)
            with open(work/'log.jsonl','a') as f: f.write(json.dumps(r)+'\n')
