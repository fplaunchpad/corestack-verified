(* Decides whether an input is accepted. *)
open Values
open Borrow_iarray
open Area_spec

let rec (check_ids @ total) (sheds : int) (row : int iarray) (n : {n : int | n = Iarray.length row}) (c : {c : int | 0 <= c}) : {b : bool | b = Fill.every (id_ok sheds) row c n} =
  ghost_ (Fill.every_def (id_ok sheds) row c n);
  if c < n then begin
    let v = Iarray.Refined.get row c in
    ghost_ (Vox_iarray.at_get row c; id_ok_def sheds c v);
    if 0 <= v && v <= sheds then check_ids sheds row n (c + 1) else false
  end else true
[@@decreases let n : int = n in let c : int = c in if c < n then n - c else 0]

let rec (check_classes @ total) (row : int iarray) (n : {n : int | n = Iarray.length row}) (c : {c : int | 0 <= c}) : {b : bool | b = Fill.every map_ok row c n} =
  ghost_ (Fill.every_def map_ok row c n);
  if c < n then begin
    let v = Iarray.Refined.get row c in
    ghost_ (Vox_iarray.at_get row c; map_ok_def c v; class_ok_def v);
    if (-32_768 <= v && v <= 32_767) || v = -1_000_000 then check_classes row n (c + 1) else false
  end else true
[@@decreases let n : int = n in let c : int = c in if c < n then n - c else 0]

let rec (check_id_rows @ total) (sheds : int) (cols : int) (g : grid) (n : {n : int | n = Iarray.length g}) (r : {r : int | 0 <= r}) : {b : bool | b = Fill.every ((ids_row_ok sheds) cols) g r n} =
  ghost_ (Fill.every_def ((ids_row_ok sheds) cols) g r n);
  if r < n then begin
    let row = Iarray.Refined.get g r in
    ghost_ (Vox_iarray.at_get g r; ids_row_ok_def sheds cols r row);
    if Iarray.length row = cols && check_ids sheds row (Iarray.length row) 0 then check_id_rows sheds cols g n (r + 1) else false
  end else true
[@@decreases let n : int = n in let r : int = r in if r < n then n - r else 0]

let rec (check_map_rows @ total) (cols : int) (g : grid) (n : {n : int | n = Iarray.length g}) (r : {r : int | 0 <= r}) : {b : bool | b = Fill.every (map_row_ok cols) g r n} =
  ghost_ (Fill.every_def (map_row_ok cols) g r n);
  if r < n then begin
    let row = Iarray.Refined.get g r in
    ghost_ (Vox_iarray.at_get g r; map_row_ok_def cols r row);
    if Iarray.length row = cols && check_classes row (Iarray.length row) 0 then check_map_rows cols g n (r + 1) else false
  end else true
[@@decreases let n : int = n in let r : int = r in if r < n then n - r else 0]

let rec (check_maps @ total) (rows : int) (cols : int) (l : grid iarray) (n : {n : int | n = Iarray.length l}) (m : {m : int | 0 <= m}) : {b : bool | b = Fill.every ((grid_ok rows) cols) l m n} =
  ghost_ (Fill.every_def ((grid_ok rows) cols) l m n);
  if m < n then begin
    let g = Iarray.Refined.get l m in
    ghost_ (Vox_iarray.at_get l m; grid_ok_def rows cols m g);
    if Iarray.length g = rows && check_map_rows cols g (Iarray.length g) 0 then check_maps rows cols l n (m + 1) else false
  end else true
[@@decreases let n : int = n in let m : int = m in if m < n then n - m else 0]

let rec (sum_of @ total) (a : int iarray) (n : int) (r : {r : int | 0 <= r && r <= n}) (s : {s : Bigint.t | s = sum a r}) : {s : Bigint.t | s = sum a n} =
  if r = n then s
  else begin
    ghost_ (sum_def a (r + 1));
    sum_of a n (r + 1) (Bigint.add s (Bigint.of_int (get a r)))
  end
[@@decreases let n : int = n in let r : int = r in n - r]

let (check_pixels @ total) (x : input) : {b : bool | b = pixels_ok x} =
  ghost_ (pixels_ok_def x; sum_def x.ground 0);
  1 <= x.sheds && x.sheds <= 1_000_000 && 1 <= x.rows && x.rows <= 1_000_000 && 1 <= x.cols && x.cols <= 1_000_000
  && Bigint.( <= ) (product x.rows (Bigint.of_int x.cols)) 1_000_000_000Z
  && Iarray.length x.ground = x.rows && Fill.every ground_ok x.ground 0 x.rows
  && Bigint.( <= ) (product x.cols (sum_of x.ground x.rows 0 0Z)) 10_000_000_000_000_000Z
  && Iarray.length x.ids = x.rows && check_id_rows x.sheds x.cols x.ids (Iarray.length x.ids) 0
  && 1 <= Iarray.length x.maps && Iarray.length x.maps <= 20 && check_maps x.rows x.cols x.maps (Iarray.length x.maps) 0

(* The table first: it is small. *)
let (check @ total) (x : input) : {b : bool | b = accepted x} =
  ghost_ (accepted_def x);
  table_ok x && check_pixels x
