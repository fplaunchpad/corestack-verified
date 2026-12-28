(* The code for the entries that look at one pixel, and for the step from 10 m to 25 m. *)
open Walk_spec
open Window_spec
open Rule_spec
open File_spec
open File
open Answer_spec

(* A place of the old grid, or nothing beyond its last row or column. *)
let[@inline] (part_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j && 0 < j.h && j.h <= 1_000_000_000 && 0 < j.d && j.d <= 1_000_000_000}) (r : int) (c : int) (y : {y : int | y = old_first r}) (x : {x : int | x = old_first c}) (i : int) (k : int) :
    {p : part | p === part_at (View.contents s) r c i k} =
  ghost_ (part_at_def (View.contents s) r c i k; is_job_def (View.contents s) j);
  let v = if y + i < j.h && x + k < j.d then (let v = cell_of s j 0 (spot j.d (y + i) (x + k)) in if j.y = 1 then v else known v) else -1_000_000 in
  { v; quarters = if halves r i = 1 then halves c k else 2 * halves c k }

let (nine_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j && 0 < j.h && j.h <= 1_000_000_000 && 0 < j.d && j.d <= 1_000_000_000}) (r : int) (c : int) : {l : part list | l === nine (View.contents s) r c} =
  ghost_ (nine_def (View.contents s) r c);
  let y = old_first r in let x = old_first c in
  [part_of s j r c y x 0 0; part_of s j r c y x 0 1; part_of s j r c y x 0 2; part_of s j r c y x 1 0; part_of s j r c y x 1 1; part_of s j r c y x 1 2; part_of s j r c y x 2 0; part_of s j r c y x 2 1; part_of s j r c y x 2 2]

(* The size of the result. *)
type sides = { h_ : int; d_ : int; n_ : int }
let[@def] is_sides (b : bytes) (o : sides) = o.h_ = out_rows b && o.d_ = out_cols b && o.n_ = out_pixels b
let (sides_of @ total) (b : bytes @ ghost) (j : {j : job | is_job b j}) : {o : sides | is_sides b o} =
  ghost_ (is_job_def b j; out_rows_def b; out_cols_def b; out_pixels_def b);
  let o = if j.e = 216 then (let h_ = new_side j.h in let d_ = new_side j.d in { h_; d_; n_ = whole (Bigint.( * ) (Bigint.of_int h_) (Bigint.of_int d_)) }) else { h_ = j.h; d_ = j.d; n_ = j.n } in
  ghost_ (is_sides_def b o); o

let[@inline] (value_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j && 0 < j.h && j.h <= 1_000_000_000 && 0 < j.d && j.d <= 1_000_000_000}) (o : {o : sides | is_sides (View.contents s) o && o.d_ <> 0}) (p : int) :
    {v : int | v = alone (View.contents s) p} =
  ghost_ (alone_def (View.contents s) p; is_job_def (View.contents s) j; is_sides_def (View.contents s) o);
  let e = j.e in
  if e = 182 then glc (cell_of s j 0 p)
  else if e = 206 then years j.x j.y (cell_of s j 0 p) (cell_of s j 1 p) (cell_of s j 2 p)
  else if e = 210 then contexts j.x (cell_of s j 0 p) (cell_of s j 1 p) (cell_of s j 2 p)
  else if e = 212 then canopy j.x j.y j.z (cell_of s j 0 p) (cell_of s j 1 p)
  else if e = 213 then overall j.x j.y j.z (cell_of s j 0 p) (cell_of s j 1 p) (cell_of s j 2 p)
  else if e = 218 then change (cell_of s j 0 p) (cell_of s j 1 p)
  else coarser j.x j.y (nine_of s j (row o.d_ p) (col o.d_ p))
