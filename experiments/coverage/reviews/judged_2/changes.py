#!/usr/bin/env python3
"""changes.py COPY OUT [ids]: COPY is a repository copy with native/build/judged_proof built. Applies each change to its own copy of the build and recompiles."""
import pathlib, sys, shutil, subprocess, concurrent.futures, json, os
C = pathlib.Path(sys.argv[1]).resolve(); O = pathlib.Path(sys.argv[2]).resolve(); src = C/'native/judged'; built = C/'native/build/judged_proof'
CODE = 'place input_spec rule_spec output_spec input cells sums keep program'.split()
LAWS = 'texts read_laws refusal_laws point_laws figure_laws cell_laws district_laws line_laws page_laws whole_laws'.split()
LINK = 'vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view values fill best mode years_spec rounds corrected digits merge_spec three_spec words map_spec walk_spec made'.split() + CODE
I, S, W, T, P, K, G, Pr = 'input input_spec rule_spec output_spec sums keep cells program'.split()
X = {}
def c(n, name, *p): X[n] = (name, p)
# ---- code alone
c('C1','density of exactly P refused', (I,'-2 <= v && v <= 625_000_000 else -1 <= v && v <= 1) then map','-2 <= v && v < 625_000_000 else -1 <= v && v <= 1) then map'))
c('C2','2^63-1 read as negative', (I,'if Bigint.( < ) v 9_223_372_036_854_775_808Z then v','if Bigint.( < ) v 9_223_372_036_854_775_807Z then v'))
c('C3','byte 3 has half its weight', (I,'16_777_216 * byte_of s (i + 3)','8_388_608 * byte_of s (i + 3)'))
c('C4','one column of cells too many', (Pr,'let wide = nearest_of g (j.w - 1) + 1','let wide = nearest_of g j.w + 1'))
c('C5','number of cells by wide*wide', (Pr,'(Bigint.of_int down) (Bigint.of_int wide)) }','(Bigint.of_int wide) (Bigint.of_int wide)) }'))
c('C6','99.9% exactly is kept', (K,'if uncut = 0 then 999 * t < 1000 * v','if uncut = 0 then 999 * t <= 1000 * v'))
c('C7','empty cells are found', (K,'(if 1 <= v then f + 1 else f) end','(if 0 <= v then f + 1 else f) end'))
c('C8','number of a kept cell one too low', (K,'let v = if here then k else 0 in','let v = if here then k - 1 else 0 in'))
c('C9','missing density counts as eligible', (P,'if (l = 0 || l = 1) && 0 <= x then { d with','if (l = 0 || l = 1) && -1 <= x then { d with'))
c('C10','district uses late always', (P,'let l = loss_of s j i in let x','let l = value_of s j 4 i in let x'))
c('C11','a and b swapped', (Pr,'Bigint.of_int a; Bigint.of_int e;','Bigint.of_int e; Bigint.of_int a;'))
c('C12','residual with the other sign', (Pr,'Bigint.of_int (predicted - actual)','Bigint.of_int (actual - predicted)'))
c('C13','counted from the losses', (Pr,'let counted = sums_of s (ghost_ b) j h Counts r.of_cells','let counted = sums_of s (ghost_ b) j h Losses r.of_cells'))
c('C14','last pixel left out of the sums', (P,'add_up s (ghost_ b) j h w j.n 0','add_up s (ghost_ b) j h w (j.n - 1) 0'))
c('C15','largest size with a frame for each cell', (K,'let v = size_of (ghost_ b) a i in tops_of (ghost_ b) a n (i + 1) (if l < v then v else l) (if 1 <= v then f + 1 else f) end',
  'let v = size_of (ghost_ b) a i in let t = tops_of (ghost_ b) a n (i + 1) (if l < v then v else l) (if 1 <= v then f + 1 else f) in { top_ = t.top_; found_ = t.found_ } end'))
c('C16','largest size computed anew for each cell', (K,'(if kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a i) (ghost_ i) then k + 1 else k) end',
  '(let t = (ghost_ (largest_def b 0; found_def b 0); tops_of (ghost_ b) a n 0 0 0).top_ in if kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a i) (ghost_ i) then k + 1 else k) end'))
c('C17','odd size written before the length of the file is checked', (I,'if size < 6 then Some (Size size)\n    else if','if size < 5 then Some (Size size)\n    else if'))
c('C18','outside pixels have the number of their cell', (Pr,'if value_of s m.j 0 i = 1 then number_of','if value_of s m.j 0 i >= 0 then number_of'))
c('C19','page ends before predicted_share', (Pr,'let later = if k < 7 then District','let later = if k < 6 then District'))
c('C20','checking a map takes a frame for each pixel', (I,'then map_right_of s j m (ghost_ all) (n - 1) else false end','then (let r = map_right_of s j m (ghost_ all) (n - 1) in not (not r)) else false end'))
# ---- definition and code
c('D1','side rounded to the nearest', (W,'(root (Bigint.of_int (10_000 * hectares b)) 100_000) 25','(root (Bigint.of_int (10_000 * hectares b)) 100_000 + 12) 25'),(Pr,'(root (Bigint.of_int (10_000 * j.hectares)) 100_000) 25','(root (Bigint.of_int (10_000 * j.hectares)) 100_000 + 12) 25'),
  (G,'25 * g <= r && r < 25 * (g + 1)','25 * g <= r + 12 && r + 12 < 25 * (g + 1)'),(G,'4 <= g && g <= 4_000 &&','4 <= g && g <= 4_000 &&'))
c('D2','ties go north and west', (W,'(2 * i + 1 + g)','(2 * i + g)'),(G,'2 * i + 1 + g','2 * i + g'))
c('D3','period the other way round', (W,'if period b = 1 then early b p else late b p','if period b = 1 then late b p else early b p'),(P,'if j.period = 1 then value_of s j 3 p else value_of s j 4 p','if j.period = 1 then value_of s j 4 p else value_of s j 3 p'))
c('D4','99.9% exactly is kept', (W,'999 * top b < 1000 * size b c','0 < size b c && 999 * top b <= 1000 * size b c'),(K,'if uncut = 0 then 999 * t < 1000 * v','if uncut = 0 then 0 < v && 999 * t <= 1000 * v'))
c('D5','root of 1,000,000 ha is 99,999', (W,'(10_000 * hectares b)) 100_000)','(10_000 * hectares b)) 99_999)'),(Pr,'j.hectares)) 100_000)','j.hectares)) 99_999)'),(G,'(10_000 * hectares b)) 100_000 in','(10_000 * hectares b)) 99_999 in'),(G,' && Bigint.( < ) (Bigint.of_int (10_000 * hectares b)) (square (r + 1))}','}'),
  (G,'square_def 100_001; root_is v 100_000; let r = root v 100_000 in\n  square_def 100; if r < 100 then squares (r + 1) 100 else ()','square_def 100_000; let r = root v 99_999 in square_def 100; root_def v 99_999; (if hectares b = 1_000_000 then root_top v else root_is v 99_999); if r < 100 && hectares b < 1_000_000 then squares (r + 1) 100 else ()'),
  (G,'let (side_is @ total)','let (root_top @ total) (v : {v : Bigint.t | v = 10_000_000_000Z}) : {u : unit | root v 99_999 = 99_999} = root_def v 99_999; square_def 99_999\nlet (side_is @ total)'))
c('D6','a cell with one pixel is not found', (W,'if 1 <= size b (n - 1) then 1','if 2 <= size b (n - 1) then 1'),(K,'(if 1 <= v then f + 1 else f) end','(if 2 <= v then f + 1 else f) end'))
c('D7','outside is -1 on the map of numbers', (W,'then number b (cell_of b p) else 0','then number b (cell_of b p) else -1'),(Pr,'(cell_at (ghost_ b) m.j m.h i) else 0 end','(cell_at (ghost_ b) m.j m.h i) else -1 end'))
c('D8','unknown early loss falls through', (W,'else if early = -1 then -1 else first','else first'))
c('D9','start is not asked in the district', (W,'inside b p = 1 && start b p = 1','inside b p = 1'),(P,'if value_of s j 0 i = 1 && value_of s j 2 i = 1 then begin','if value_of s j 0 i = 1 then begin'))
c('D10','counted asks for the loss only', (W,'| Counted c -> if inside b p = 1 && cell_of b p = c && both_known b p then','| Counted c -> if inside b p = 1 && cell_of b p = c && (loss b p = 0 || loss b p = 1) then'),(P,'if (l = 0 || l = 1) && 0 <= value_of s j 5 p then 1 else 0\n    | Losses','if (l = 0 || l = 1) then 1 else 0\n    | Losses'))
c('D11','halves go down', (W,'div (2Z * a + b) (2Z * b)','div (2Z * a + b - 1Z) (2Z * b)'))
c('D12','a missing figure is 0', (W,'t = -1_000_000_000_000_000_000Z','t = 0Z'))
c('D13','observed_share of the whole forest', (W,'let[@def] observed_share (b : bytes) = Quotient.millionths (area (sum b Seen)) (area (sum b Eligible))','let[@def] observed_share (b : bytes) = Quotient.millionths (area (sum b Seen)) (area (sum b Eligible + sum b Unjudged))'),
  (Pr,'[Quotient.millionths observed eligible]','[Quotient.millionths observed (area (d.eligible + d.unjudged))]'),(Pr,'ghost_ (is_made_def b m; is_district_def b m.d (pixels b); sum_def b Rule_spec.Unjudged;','ghost_ (count_is b Unjudged; count_is b Eligible; is_made_def b m; is_district_def b m.d (pixels b); sum_def b Rule_spec.Unjudged;'))
c('D14','a blank at the end of each line', (T,'match l with [] -> 10 :: after','match l with [] -> 32 :: 10 :: after'),(Pr,'match l with [] -> 10 :: after','match l with [] -> 32 :: 10 :: after'))
c('D15','-1 is written as -2', (T,'v + 4_294_967_296 else v','v + 4_294_967_295 else v'))
c('D16','the two maps of OUT swapped', (T,'if i < pixels b then number_at b i else code_at b (i - pixels b)','if i < pixels b then code_at b i else number_at b (i - pixels b)'),
  (Pr,'''  if i < n then begin
    ghost_ (number_at_def b i; inside_def b i);
    if value_of s m.j 0 i = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i) else 0 end
  else begin
    let p = i - n in''','''  if i >= n then begin let i = i - n in
    ghost_ (number_at_def b i; inside_def b i);
    if value_of s m.j 0 i = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i) else 0 end
  else begin
    let p = i in'''))
c('D17','hectares before period', (S,'''  else if not (from_to 1Z (head b 2) 2Z) then Some Period
  else if not (from_to 1Z (head b 3) 1_000_000Z) then Some Hectares''','''  else if not (from_to 1Z (head b 3) 1_000_000Z) then Some Hectares
  else if not (from_to 1Z (head b 2) 2Z) then Some Period'''),(I,'''  else if Bigint.( < ) period 1Z || Bigint.( < ) 2Z period then Some Period
  else if Bigint.( < ) hectares 1Z || Bigint.( < ) 1_000_000Z hectares then Some Hectares''','''  else if Bigint.( < ) hectares 1Z || Bigint.( < ) 1_000_000Z hectares then Some Hectares
  else if Bigint.( < ) period 1Z || Bigint.( < ) 2Z period then Some Period'''))
c('D18','early and late change names in a refusal', (T,'else if m = 3 then [101; 97; 114; 108; 121]','else if m = 4 then [101; 97; 114; 108; 121]'),(T,'else if m = 4 then [108; 97; 116; 101]','else if m = 3 then [108; 97; 116; 101]'))
c('D19','start may be 2', (S,'-2 <= v && v <= 625_000_000 else -1','-2 <= v && v <= 625_000_000 else if m = 2 then -1 <= v && v <= 2 else -1'),(I,'-2 <= v && v <= 625_000_000 else -1','-2 <= v && v <= 625_000_000 else if m = 2 then -1 <= v && v <= 2 else -1'))
c('D20','the last cell is not asked for the largest size', (W,'let[@def] top (b : bytes) = largest b (cells b)','let[@def] top (b : bytes) = largest b (cells b - 1)'),(K,'(l : {l : int | l = largest b i})','(l : {l : int | l = largest b (if i = n then n - 1 else i)})'),
  (K,'(if l < v then v else l) (if 1','(if i = n - 1 then l else if l < v then v else l) (if 1'),(K,'largest_is b (cells b); size_is b c','largest_is b (cells b - 1); size_is b c'))

def go(n):
    name, ps = X[n]; d = O/n; shutil.rmtree(d, ignore_errors=True); shutil.copytree(built, d); first = 99; diff = []
    for f, old, new in ps:
        p = d/f'{f}.ml'; t = p.read_text()
        if old not in t: return n, name, 'PATCH', f + ': ' + old[:60]
        p.write_text(t.replace(old, new)); first = min(first, CODE.index(f))
    env = dict(os.environ, VOX=os.environ['VOX'])
    for m in (CODE + LAWS)[first:]:
        r = subprocess.run([C/'native/areas/voxc','-O3','-w','+228','-warn-error','+228','-c',m+'.ml'], cwd=d, capture_output=True, text=True, env=env)
        if r.returncode:
            return n, name, 'no', m + ' | ' + ' '.join(r.stderr.split())[:420]
    r = subprocess.run([C/'native/areas/voxc','-O3','-w','+228','-warn-error','+228',*[m+'.cmx' for m in LINK],'run.ml','-o','judged'], cwd=d, capture_output=True, text=True, env=env)
    return n, name, 'YES', 'linked' if r.returncode == 0 else 'LINK ' + r.stderr[:300]
if __name__ == '__main__':
    O.mkdir(parents=True, exist_ok=True); ids = sys.argv[3:] or list(X)
    with concurrent.futures.ThreadPoolExecutor(3) as p:
        for r in p.map(go, ids): print(' ; '.join(r), flush=True)
