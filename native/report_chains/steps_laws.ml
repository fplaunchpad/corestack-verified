(* What steps_spec.ml hands on, by places, and the columns of a block of cells that is in its range. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Steps_spec
open Plain
open Grid_plain
open Marked_plain
open Place_laws
open Rows_laws
open Grid_laws
open Marked_laws

(* {1 Columns of a block}  [every] and [pick] of fewer cells, from a later one on. *)

let rec (fewer @ total) (low : t) (high : t) (step : t) (k : t) (m : {m : t | m <= k}) (c : {c : cell list | are_cells low high (every step k c)}) : {u : unit | are_cells low high (every step m c)} =
  every_def step k c; every_def step m c; are_cells_def low high (every step k c); are_cells_def low high (every step m c); are_cells_def low high [];
  if m <= 0Z then () else match c with [] -> () | _ :: _ -> fewer low high step (k - 1Z) (m - 1Z) (cells_behind step c)
[@@decreases if m <= 0Z then 0Z else m]
let rec (inner @ total) (low : t) (high : t) (at : {at : t | 0Z <= at}) (step : {s : t | 1Z <= s}) (k : t) (c : {c : cell list | are_cells low high (pick at step k c)}) (i : {i : t | 0Z <= i}) (m : {m : t | i + m <= k && 1Z <= m}) (at' : {a : t | a = at + step * i}) :
    {u : unit | are_cells low high (pick at' step m c)} =
  pick_def at step k c; let b = cells_behind at c in
  if i = 0Z then begin fewer low high step k m b; pick_def at' step m c end
  else begin
    every_def step k b; are_cells_def low high (every step k b); behind_twice step at c; pick_def (at + step) step (k - 1Z) c; let _ : {u : unit | step * i = step + step * (i - 1Z)} = one_less step i in
    match b with
    | [] -> pick_def at' step m c; behind_twice (step * i) at c; not_less step i; cells_behind_def (step * i) []; every_def step m []; are_cells_def low high []
    | _ :: _ -> inner low high (at + step) step (k - 1Z) c (i - 1Z) m at' end
[@@decreases i]
let (single_step @ total) (at : t) (step : t) (c : cell list) : {u : unit | pick at step 1Z c === pick at 1Z 1Z c} =
  pick_def at step 1Z c; pick_def at 1Z 1Z c; let b = cells_behind at c in every_def step 1Z b; every_def 1Z 1Z b; match b with [] -> () | _ :: _ -> every_def step 0Z (cells_behind step b); every_def 1Z 0Z (cells_behind 1Z b)
(* The same for one column of all watersheds. *)
let rec (one_column @ total) (low : t) (high : t) (at : {at : t | 0Z <= at}) (step : {s : t | 1Z <= s}) (k : t) (size : t) (n : t) (c : {c : cell list | column_fits low high at step k size n c}) (i : {i : t | 0Z <= i && i < k})
    (at' : {a : t | a = at + step * i}) : {u : unit | column_fits low high at' 1Z 1Z size n c} =
  column_fits_def low high at step k size n c; column_fits_def low high at' 1Z 1Z size n c;
  if n <= 0Z then () else begin inner low high at step k c i 1Z at'; single_step at' step c; one_column low high at step k size (n - 1Z) (cells_behind size c) i at' end
[@@decreases if n <= 0Z then 0Z else n]

(* {1 Cells that are summed} *)

let rec (single_sums @ total) (l : cell list) : {u : unit | let e = single l in first_gap_of e = first_missing l && (first_missing l <> 0Z || product_sum e = sum l)} =
  single_def l; let e = single l in first_gap_of_def e; product_sum_def e; first_missing_def l; sum_def l; match l with [] -> () | c :: rest -> single_sums rest; gap_of_def { x = c; y = known 1Z }; known_def 1Z; num_def (known 1Z)
let (whole_is @ total) (c : cell) (rest : cell list) : {u : unit | let l = c :: rest in whole_of l === over (first_missing l) (sum l)} =
  let l = c :: rest in whole_of_def l; let e = single l in single_def l; single_sums l; total_of_def 0Z e; as_cell_def (total_of 0Z e); why_pairs_def 0Z e; let w = why_pairs 0Z e in answered_is w true (product_sum e) 1Z; no_answer_if_def (not true); or_else_def w 0Z;
  let r = first_missing l in over_def r (product_sum e); over_def r (sum l)

(* {1 The figures of some parts}  The mean of their marks, in millionths, and their total, each alone. *)

(* A pair whose value is a mark that is known or not, and whose weight is a cell. *)
let (part_is @ total) (g : t) (b : bool) (y : cell) (area : {a : t | y.why <> 0Z || (num y = a && 0Z <= a)}) : {u : unit | is_part { x = over g (flag b); y } { lack_ = or_else g y.why; marked = b; area }} =
  let e = { x = over g (flag b); y } in is_part_def e { lack_ = or_else g y.why; marked = b; area }; gap_of_def e; over_def g (flag b); missing_def g; known_def (flag b); num_def e.x; or_else_def g y.why
let (parts_reasons @ total) (gaps : t) (l : pair list) (m : {m : part list | are_parts l m}) : {u : unit | why_pairs gaps l = parts_reason gaps m} =
  are_parts_def l m; parts_sum l m; why_pairs_def gaps l; parts_reason_def gaps m
let (share_put @ total) (gaps : t) (l : pair list) (m : {m : part list | are_parts l m}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (rounded 1_000_000Z (mean_of gaps l)) r) (Figure (or_else (parts_reason gaps m) (no_answer_if (used_area m <= 0Z)), 1_000_000Z * marked_area m, used_area m) :: items)} =
  parts_sum l m; parts_reasons gaps l m; let why = why_pairs gaps l in mean_of_def gaps l; answered_is why (0Z < y_sum l) (product_sum l) (y_sum l); no_answer_if_def (not (0Z < y_sum l)); no_answer_if_def (used_area m <= 0Z);
  rounded_put 1_000_000Z (mean_of gaps l) (or_else why (no_answer_if (used_area m <= 0Z))) (marked_area m) (used_area m) r items
let (total_is_ @ total) (gaps : t) (l : pair list) (m : {m : part list | are_parts l m}) : {u : unit | let e = total_of gaps l in e.lack = parts_reason gaps m && e.top = marked_area m && e.under = 1Z} =
  parts_sum l m; parts_reasons gaps l m; total_of_def gaps l; let why = why_pairs gaps l in answered_is why true (product_sum l) 1Z; no_answer_if_def (not true); or_else_def why 0Z
let (total_put @ total) (gaps : t) (l : pair list) (m : {m : part list | are_parts l m}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (rounded 1Z (total_of gaps l)) r) (Figure (parts_reason gaps m, marked_area m, 1Z) :: items)} =
  total_is_ gaps l m; rounded_put 1Z (total_of gaps l) (parts_reason gaps m) (marked_area m) 1Z r items
