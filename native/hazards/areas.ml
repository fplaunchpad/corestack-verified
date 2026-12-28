(* The sums of a map: one table for each watershed that has pixels, with a row for each year and fourteen areas in it.
   They are kept in square centimetres and grow with each pixel. *)
open Spec
open Areas_spec

(* {1 What a table holds}  [l] has the pixels so far. *)

let[@def] rec row_is (l : cell list) (k : int) (t : int) (j : int) (row : int list) =
  match row with [] -> j = 15 | v :: later -> 1 <= j && j <= 14 && Bigint.of_int v = area_of l k t j && row_is l k t (j + 1) later

let[@def] rec table_is (l : cell list) (k : int) (last : int) (t : int) (rows : int list list) =
  match rows with [] -> t = last + 1 | row :: later -> t <= last && row_is l k t 1 row && table_is l k last (t + 1) later

let[@def] entry_is (l : cell list) (k : int) (last : int) (e : Tree.entry) =
  match e with None -> not (has_pixel l k) | Some rows -> has_pixel l k && table_is l k last 1 rows

(* The entries of the watersheds from [k] on. *)
let[@def] rec holds_all (l : cell list) (tree : Tree.tree) (sheds : int) (last : int) (k : int) =
  if 1 <= k && k <= sheds && sheds <= 1_000_000 then entry_is l k last (Tree.find tree k) && holds_all l tree sheds last (k + 1) else true
[@@decreases let k : int = k in let n : int = sheds in if 1 <= k && k <= n && n <= 1_000_000 then n - k + 1 else 0]

let[@def] rec whole (l : cell list) : Bigint.t = match l with [] -> 0Z | c :: later -> Bigint.add (Bigint.of_int c.area) (whole later)
let[@def] rec all_positive (l : cell list) = match l with [] -> true | c :: later -> 0 < c.area && all_positive later

(* {1 Laws} *)

let rec (area_small @ total) (l : {l : cell list | all_positive l}) (k : int) (t : int) (j : int) : {u : unit | Bigint.( <= ) 0Z (area_of l k t j) && Bigint.( <= ) (area_of l k t j) (whole l)} =
  area_of_def l k t j; whole_def l; all_positive_def l; match l with [] -> () | _ :: later -> area_small later k t j

let rec (no_area @ total) (l : cell list) (k : {k : int | not (has_pixel l k)}) (t : int) (j : int) : {u : unit | area_of l k t j = 0Z} =
  area_of_def l k t j; has_pixel_def l k; match l with [] -> () | _ :: later -> no_area later k t j

let rec (empty_entries @ total) (sheds : int) (last : int) (k : {k : int | 1 <= k}) : {u : unit | holds_all [] Tree.Leaf sheds last k} =
  holds_all_def [] Tree.Leaf sheds last k; Tree.find_def Tree.Leaf k; entry_is_def [] k last None; has_pixel_def [] k;
  if k <= sheds && sheds <= 1_000_000 then empty_entries sheds last (k + 1) else ()
[@@decreases let k : int = k in let n : int = sheds in if 1 <= k && k <= n && n <= 1_000_000 then n - k + 1 else 0]

(* A pixel of another watershed changes nothing. *)
let rec (same_row @ total) (l : cell list) (c : cell) (k : {k : int | k <> c.shed}) (t : int) (j : int) (row : {r : int list | row_is l k t j r}) : {u : unit | row_is (c :: l) k t j row} =
  row_is_def l k t j row; row_is_def (c :: l) k t j row; area_of_def (c :: l) k t j; match row with [] -> () | _ :: later -> same_row l c k t (j + 1) later

let rec (same_table @ total) (l : cell list) (c : cell) (k : {k : int | k <> c.shed}) (last : int) (t : int) (rows : {r : int list list | table_is l k last t r}) : {u : unit | table_is (c :: l) k last t rows} =
  table_is_def l k last t rows; table_is_def (c :: l) k last t rows;
  match rows with [] -> () | row :: later -> same_row l c k t 1 row; same_table l c k last (t + 1) later

let (same_entry @ total) (l : cell list) (c : cell) (k : {k : int | k <> c.shed}) (last : int) (e : {e : Tree.entry | entry_is l k last e}) : {u : unit | entry_is (c :: l) k last e} =
  entry_is_def l k last e; entry_is_def (c :: l) k last e; has_pixel_def (c :: l) k; match e with None -> () | Some rows -> same_table l c k last 1 rows

let rec (entry_at @ total) (l : cell list) (tree : Tree.tree) (sheds : int) (last : int) (k : {k : int | 1 <= k && holds_all l tree sheds last k}) (q : {q : int | k <= q && q <= sheds && sheds <= 1_000_000}) :
    {u : unit | entry_is l q last (Tree.find tree q)} =
  holds_all_def l tree sheds last k; if q = k then () else entry_at l tree sheds last (k + 1) q
[@@decreases let k : int = k in let q : int = q in q - k]

(* {1 One pixel more} *)

(* The areas so far and one more stay within the limit. *)
let[@def] room (l : cell list) (area : int) =
  all_positive l && 1 <= area && area <= 100_000_000_000 && Bigint.( <= ) (Bigint.add (whole l) (Bigint.of_int area)) 1_000_000_000_000_000_000Z

let rec (add_row @ total) (l : cell list @ ghost) (c : {c : cell | room l c.area}) (t : int) (s : {s : score option | s === score_at c.found t}) (j : int) (row : {r : int list | row_is l c.shed t j r}) :
    {r : int list | row_is (c :: l) c.shed t j r} =
  ghost_ (row_is_def l c.shed t j row; area_of_def (c :: l) c.shed t j; room_def l c.area; area_small l c.shed t j);
  match row with
  | [] -> ghost_ (row_is_def (c :: l) c.shed t j []); []
  | v :: later ->
    let more = add_row l c t s (j + 1) later in
    let v = if counts j s then v + c.area else v in
    ghost_ (row_is_def (c :: l) c.shed t j (v :: more));
    v :: more

let rec (add_table @ total) (l : cell list @ ghost) (c : {c : cell | room l c.area}) (last : int) (t : int) (rows : {r : int list list | table_is l c.shed last t r}) :
    {r : int list list | table_is (c :: l) c.shed last t r} =
  ghost_ (table_is_def l c.shed last t rows);
  match rows with
  | [] -> ghost_ (table_is_def (c :: l) c.shed last t []); []
  | row :: later ->
    let row = add_row l c t (score_at c.found t) 1 row in
    let more = add_table l c last (t + 1) later in
    ghost_ (table_is_def (c :: l) c.shed last t (row :: more));
    row :: more

let rec (zeros @ total) (l : cell list @ ghost) (k : {k : int | not (has_pixel l k)} @ ghost) (t : int @ ghost) (j : {j : int | 1 <= j && j <= 15}) : {r : int list | row_is l k t j r} =
  if j = 15 then begin ghost_ (row_is_def l k t j []); [] end
  else begin let r = 0 :: zeros l k t (j + 1) in ghost_ (no_area l k t j; row_is_def l k t j r); r end
[@@decreases let j : int = j in 15 - j]

let rec (new_table @ total) (l : cell list @ ghost) (k : {k : int | not (has_pixel l k)} @ ghost) (last : {n : int | 1 <= n && n <= 60}) (t : {t : int | 1 <= t && t <= last + 1}) :
    {r : int list list | table_is l k last t r} =
  if t = last + 1 then begin ghost_ (table_is_def l k last t []); [] end
  else begin let r = zeros l k t 1 :: new_table l k last (t + 1) in ghost_ (table_is_def l k last t r); r end
[@@decreases let t : int = t in let n : int = last in n - t + 1]

(* The other entries stay, and that of the pixel is [rows]. *)
let rec (all_after @ total) (l : cell list) (tree : Tree.tree) (c : {c : cell | 1 <= c.shed}) (sheds : int) (last : int) (rows : {r : int list list | entry_is (c :: l) c.shed last (Some r)})
    (k : {k : int | 1 <= k && holds_all l tree sheds last k}) : {u : unit | holds_all (c :: l) (Tree.put tree c.shed rows) sheds last k} =
  let after = Tree.put tree c.shed rows in
  holds_all_def l tree sheds last k; holds_all_def (c :: l) after sheds last k;
  if k <= sheds && sheds <= 1_000_000 then begin
    Tree.find_put tree c.shed rows k; (if k = c.shed then () else same_entry l c k last (Tree.find tree k)); all_after l tree c sheds last rows (k + 1)
  end else ()
[@@decreases let k : int = k in let n : int = sheds in if 1 <= k && k <= n && n <= 1_000_000 then n - k + 1 else 0]

(* A pixel in no watershed. *)
let rec (all_stay @ total) (l : cell list) (tree : Tree.tree) (c : {c : cell | c.shed = 0}) (sheds : int) (last : int) (k : {k : int | 1 <= k && holds_all l tree sheds last k}) :
    {u : unit | holds_all (c :: l) tree sheds last k} =
  holds_all_def l tree sheds last k; holds_all_def (c :: l) tree sheds last k;
  if k <= sheds && sheds <= 1_000_000 then begin same_entry l c k last (Tree.find tree k); all_stay l tree c sheds last (k + 1) end else ()
[@@decreases let k : int = k in let n : int = sheds in if 1 <= k && k <= n && n <= 1_000_000 then n - k + 1 else 0]

let (add @ total) (l : cell list @ ghost) (tree : Tree.tree) (sheds : {n : int | 1 <= n && n <= 1_000_000}) (last : {n : int | 1 <= n && n <= 60 && holds_all l tree sheds n 1})
    (c : {c : cell | room l c.area && 0 <= c.shed && c.shed <= sheds}) : {r : Tree.tree | holds_all (c :: l) r sheds last 1} =
  let k = c.shed in
  if k = 0 then begin ghost_ (all_stay l tree c sheds last 1); tree end
  else begin
    let e = Tree.find tree k in
    ghost_ (entry_at l tree sheds last 1 k; entry_is_def l k last e);
    let rows = add_table l c last 1 (match e with None -> new_table l k last 1 | Some rows -> rows) in
    ghost_ (entry_is_def (c :: l) k last (Some rows); has_pixel_def (c :: l) k; all_after l tree c sheds last rows 1);
    Tree.put tree k rows
  end

(* {1 The figures of a row} *)

let rec (row_figures @ total) (l : cell list @ ghost) (k : int) (t : int) (j : int) (row : {r : int list | row_is l k t j r && has_pixel l k}) : {f : int list | f === figures l k t j} =
  ghost_ (row_is_def l k t j row; figures_def l k t j; figure_def l k t j; metres_def (area_of l k t j));
  match row with [] -> [] | v :: later -> near v 10_000 :: row_figures l k t (j + 1) later

let rec (no_figures @ total) (l : cell list @ ghost) (k : {k : int | not (has_pixel l k)} @ ghost) (t : int @ ghost) (j : {j : int | 1 <= j && j <= 15}) : {f : int list | f === figures l k t j} =
  ghost_ (figures_def l k t j; figure_def l k t j); if j = 15 then [] else gone :: no_figures l k t (j + 1)
[@@decreases let j : int = j in 15 - j]

let rec (row_of @ total) (l : cell list @ ghost) (k : int) (last : int) (from : int) (t : {t : int | from <= t && t <= last && last <= 60 && 1 <= from}) (rows : {r : int list list | table_is l k last from r}) :
    {r : int list | row_is l k t 1 r} =
  ghost_ (table_is_def l k last from rows);
  match rows with [] -> [] | row :: later -> if from = t then row else row_of l k last (from + 1) t later

(* The fourteen figures of watershed [k] in year [t]. *)
let (figures_of @ total) (l : cell list @ ghost) (tree : Tree.tree) (sheds : {n : int | 1 <= n && n <= 1_000_000}) (last : {n : int | 1 <= n && n <= 60 && holds_all l tree sheds n 1})
    (k : {k : int | 1 <= k && k <= sheds}) (t : {t : int | 1 <= t && t <= last}) : {f : int list | f === figures l k t 1} =
  let e = Tree.find tree k in
  ghost_ (entry_at l tree sheds last 1 k; entry_is_def l k last e);
  match e with None -> no_figures l k t 1 | Some rows -> row_figures l k t 1 (row_of l k last 1 t rows)
