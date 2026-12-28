import pathlib,sys
d=pathlib.Path(sys.argv[1])/'native/class_areas'
def r(f,a,b):
    p=d/f; s=p.read_text(); assert s.count(a)==1,(f,a,s.count(a)); p.write_text(s.replace(a,b))
r('program.ml','let (next @ total) (o : output) : {p : piece | is_piece o p} =','''(* How many pieces can still come. *)
let[@def] left (o : output) = match o with Done -> 0Z | Refused -> 1Z | Lines (s, k) -> let n = Iarray.length s.whole in if k <= n then Bigint.add 1Z (Bigint.sub (Bigint.of_int n) (Bigint.of_int k)) else 0Z

let[@def] comes_nearer (o : output) (p : piece) = match p with End -> true | Piece (_, later) -> Bigint.( <= ) 0Z (left later) && Bigint.( < ) (left later) (left o)

let (next @ total) (o : output) : {p : piece | is_piece o p && comes_nearer o p} =''')
r('program.ml','app_def [10] []; app_def [] [] | _ -> ());\n  p','app_def [10] []; app_def [] [] | _ -> ());\n  ghost_ (comes_nearer_def o p; left_def o; left_def Done; match p with Piece (_, later) -> left_def later | End -> ());\n  p')
r('build.sh','$voxc -O3 -c $m.ml;','$voxc -O3 -w +228 -warn-error +228 -c $m.ml;')
with open(d/'told.ml','a') as f: f.write('''
(* {1 The table and the areas of the rows in the input are those of the header} *)

let rec (area_at @ total) (a : int iarray) (i : {i : int | 0 <= i}) (l : {l : int list | holds_list a i l}) (r : {r : int | i <= r && r < Iarray.length a}) : {u : unit | nth l (r - i) === Some (Values.item a r)} =
  holds_list_def a i l; nth_def l (r - i); match l with [] -> () | _ :: later -> if r = i then () else area_at a (i + 1) later r

let (header_goes_in @ total) (j : job) (rows : grid) (x : {x : input | is_input j rows x}) (r : {r : int | 0 <= r && r < Iarray.length x.ground}) :
    {u : unit | nth j.areas r === Some (Values.item x.ground r) && (match j.form with Any_table (fill, figures) -> x.fill === fill && x.figures === figures | Entry _ -> true)} =
  is_input_def j rows x; table_of_def j.form x.fill x.figures; area_at x.ground 0 j.areas r

(* Every number beyond the ends of [int] is read as the end on its side. *)
let (beyond @ total) (v : {v : Bigint.t | Bigint.( > ) v 4_611_686_018_427_387_904Z}) :
    {u : unit | Digits.Size.nearest false v = 4_611_686_018_427_387_903 && Digits.Size.nearest true v = -4_611_686_018_427_387_904} =
  Digits.Size.nearest_def false v; Digits.Size.nearest_def true v

(* These steps are total: a total function calls them. *)
let (steps_end @ total) (text : Digits.text) (j : job) (bytes : int) (o : output) (sheet : sheet option) : header * plan * piece * output = header text, plan j bytes, next o, answer_of sheet
''')
r('runner_test.py',"print(f'{done - bad}","""go('empty line first', '\\n\\n' + h, '\\n1 2\\n8 6', two); go('text as long as the binary file', TABLE + f'1 1 1 1  {N}', '1     8\\n', f'1 {N} {N} 0 {N} {N}\\n')
both('5 watersheds', TABLE + '5 1 1 1  1', [5, 8], none(1, 5) + f'5 1 1 0 1 {N}\\n')
both('200 figures', '0 1 -1000000  200 ' + '1 1 1 0 0 ' * 200 + f'1 1 1 1  {N}', [1, 8], f'1 {N}' + f' {N} 0 {M} {M}' * 200 + '\\n')
both('20 maps of 1,000,000 columns', f'338 20 1 8 8  1 1 {N} 20  1', [1] * N + [8] * (20 * N), f'1 {N} {N} 0 {M} {M}\\n')
for v in 65544, 2**20 + 8, 2**24 + 8: both(f'class {v}', TABLE + f'1 1 1 1  {N}', [1, v], 'refused\\n')
print(f'{done - bad}""")
