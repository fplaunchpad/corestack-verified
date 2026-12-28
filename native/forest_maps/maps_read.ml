(* The code of program A that reads its file and says whether it is refused. *)
open Bytes_spec
open Bytes_read
open Maps_spec

(* {1 The numbers} *)

(* [n] is the number of pixels of the source. *)
type job = { form : int; rows_ : int; cols_ : int; west_ : int; north_ : int; wide_ : int; tall_ : int; regrown_ : int; border_ : int; blank_ : int; share_ : int; n : int }
let[@def] is_job (b : bytes) (j : job) =
  j.form = kind b && j.rows_ = rows b && j.cols_ = cols b && j.west_ = west b && j.north_ = north b && j.wide_ = wide b && j.tall_ = tall b
  && j.regrown_ = regrown b && j.border_ = border b && j.blank_ = blank b && j.share_ = share b && j.n = pixels b

let (number_of @ total) (s : string) (k : int) : {v : int | v = number (View.contents s) k} = ghost_ (number_def (View.contents s) k); large_of s (8 * k)
let (job_of @ total) (s : string) : {j : job | is_job (View.contents s) j} =
  let rows_ = number_of s 1 in let cols_ = number_of s 2 in
  let j = { form = number_of s 0; rows_; cols_; west_ = number_of s 3; north_ = number_of s 4; wide_ = number_of s 5; tall_ = number_of s 6;
            regrown_ = number_of s 7; border_ = number_of s 8; blank_ = number_of s 9; share_ = number_of s 10; n = spot cols_ rows_ 0 } in
  ghost_ (let b = View.contents s in kind_def b; rows_def b; cols_def b; west_def b; north_def b; wide_def b; tall_def b; regrown_def b; border_def b; blank_def b; share_def b; pixels_def b; is_job_def b j);
  j

let[@inline] (cell_of @ total) (s : string) (n : {n : int | n = pixels (View.contents s)}) (m : int) (p : int) : {v : int | v = cell (View.contents s) m p} =
  ghost_ (cell_def (View.contents s) m p); small_of s (168 + 4 * (before m n + p))

(* {1 Refusals} *)

let (size_ok @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : int) : {t : bool | t = size_right (View.contents s) m} =
  ghost_ (let b = View.contents s in size_right_def b m; map_rows_def b m; map_cols_def b m; is_job_def b j);
  number_of s (11 + 2 * m) = j.rows_ && number_of s (12 + 2 * m) = j.cols_

(* From the last to the first: [all] is the answer for all when it is the one for the first [n]. *)
let rec (map_ok @ total) (s : string) (w : {w : int | w = pixels (View.contents s)}) (m : int) (all : bool @ ghost) (n : {n : int | all = map_right (View.contents s) m n}) : {t : bool | t = all} =
  ghost_ (map_right_def (View.contents s) m n);
  if 0 < n then (if allowed m (cell_of s w m (n - 1)) then map_ok s w m (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let (whole_map_ok @ total) (s : string) (w : {w : int | w = pixels (View.contents s)}) (m : int) : {t : bool | t = map_right (View.contents s) m (pixels (View.contents s))} =
  map_ok s w m (ghost_ (map_right (View.contents s) m (pixels (View.contents s)))) w

module Sides = struct
  open Bigint
  let (right @ total) (b : bytes @ ghost) (j : {j : job | is_job b j}) : {t : bool | t === Side.right b} =
    ghost_ (Side.right_def b; is_job_def b j);
    Stdlib.( && ) (Stdlib.( && ) (Stdlib.( && ) (-180_000_000_000_000_000Z <= of_int j.west_) (of_int j.north_ <= 60_000_000_000_000_000Z))
      (of_int j.west_ + of_int j.cols_ * of_int j.wide_ <= 180_000_000_000_000_000Z))
      (-60_000_000_000_000_000Z <= of_int j.north_ - of_int j.rows_ * of_int j.tall_)
end

let (axis_down @ total) (b : bytes @ ghost) (j : {j : job | is_job b j}) : {a : Axis_spec.axis | a === down_axis b} =
  ghost_ (down_axis_def b; is_job_def b j); if j.form = 1 then Axis_spec.Rows (j.north_, j.tall_) else Axis_spec.Metres j.tall_
let (axis_across @ total) (b : bytes @ ghost) (j : {j : job | is_job b j}) : {a : Axis_spec.axis | a === across_axis b} =
  ghost_ (across_axis_def b; is_job_def b j); if j.form = 1 then Axis_spec.Columns j.wide_ else Axis_spec.Metres j.wide_

(* The sides of the new grid, and whether the bounds leave no other ones. *)
type sides = { tall_side : Bigint.t; wide_side : Bigint.t; sides_sure : bool }
let[@def] is_sides (b : bytes) (o : sides) =
  o.tall_side = new_rows b && o.wide_side = new_cols b
  && o.sides_sure = (Axis_spec.side_sure (down_axis b) (rows b) && Axis_spec.side_sure (across_axis b) (cols b))
let (sides_of @ total) (b : bytes @ ghost) (j : {j : job | is_job b j}) : {o : sides | is_sides b o} =
  let a = axis_down (ghost_ b) j in let c = axis_across (ghost_ b) j in
  let o = { tall_side = Axis_spec.side a j.rows_; wide_side = Axis_spec.side c j.cols_; sides_sure = Axis_spec.side_sure a j.rows_ && Axis_spec.side_sure c j.cols_ } in
  ghost_ (is_job_def b j; new_rows_def b; new_cols_def b; is_sides_def b o); o

type checked = Bad of reason | Good of sides
let[@def] is_checked (b : bytes) (c : checked) : bool @ ghost = ghost_ (match refused b, c with Some why, Bad said -> why === said | None, Good o -> is_sides b o | _ -> false)

let (check_maps @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) :
    {c : checked | match refused_maps (View.contents s), c with Some why, Bad said -> why === said | None, Good o -> is_sides (View.contents s) o | _ -> false} =
  ghost_ (let b = View.contents s in refused_maps_def b; is_job_def b j; grid_right_def b);
  if not (whole_map_ok s j.n 0) then Bad (Value 0)
  else if not (whole_map_ok s j.n 1) then Bad (Value 1)
  else if not (whole_map_ok s j.n 2) then Bad (Value 2)
  else if not (whole_map_ok s j.n 3) then Bad (Value 3)
  else if not (whole_map_ok s j.n 4) then Bad (Value 4)
  else begin
    let o = sides_of (ghost_ (View.contents s)) j in
    ghost_ (is_sides_def (View.contents s) o);
    if Bigint.( <= ) (Bigint.( * ) o.tall_side o.wide_side) 16_777_216Z then Good o else Bad Too_many end

let (check @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {c : checked | is_checked (View.contents s) c} =
  ghost_ (let b = View.contents s in refused_def b; is_job_def b j; length_right_def b);
  let length = View.length s in
  let c : {c : checked | match refused (View.contents s), c with Some why, Bad said -> why === said | None, Good o -> is_sides (View.contents s) o | _ -> false} =
    if length < 168 then Bad Short
    else if not (j.form = 1 || j.form = 2) then Bad Kind
    else if not (1 <= j.rows_ && j.rows_ <= 1_000_000) then Bad Rows
    else if not (1 <= j.cols_ && j.cols_ <= 1_000_000) then Bad Columns
    else if not (1 <= j.wide_ && (j.form = 1 || j.wide_ <= 1_000_000)) then Bad Width
    else if not (1 <= j.tall_ && (j.form = 1 || j.tall_ <= 1_000_000)) then Bad Height
    else if j.form = 1 && not (Sides.right (ghost_ (View.contents s)) j) then Bad Sides
    else if not (yes_no j.regrown_) then Bad Regrown
    else if not (yes_no j.border_) then Bad Border
    else if not (yes_no j.blank_) then Bad Blank
    else if not (1 <= j.share_ && j.share_ <= 1_000) then Bad Share
    else if not (size_ok s j 0) then Bad (Size 0)
    else if not (size_ok s j 1) then Bad (Size 1)
    else if not (size_ok s j 2) then Bad (Size 2)
    else if not (size_ok s j 3) then Bad (Size 3)
    else if not (size_ok s j 4) then Bad (Size 4)
    else if not (length = 168 + 4 * before 5 j.n) then Bad Length
    else check_maps s j in
  ghost_ (is_checked_def (View.contents s) c); c
