(* The words of reason_laws.ml, for a reader: why a figure is missing. The reasons are 1 no layer, 2 no line, 3 lines that differ, 4 blank, and 5 no answer. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Figure_plain

(* {1 The first cell that is not known}  In a row, and in several rows, one after the other. 0 when all are known. *)

let[@def] rec first_gap_in (l : cell list) : t = match l with [] -> 0Z | c :: more -> if is_known c then first_gap_in more else c.why
let[@def] rec first_gap_among (l : cell list list) : t = match l with [] -> 0Z | r :: more -> if first_gap_in r <> 0Z then first_gap_in r else first_gap_among more
(* Of two columns beside each other: the first year in which one is not known, and in this year the first column before the second. *)
let[@def] rec first_gap_beside (a : cell list) (b : cell list) : t = match a, b with x :: a, y :: b -> if not (is_known x) then x.why else if not (is_known y) then y.why else first_gap_beside a b | _ -> 0Z
(* Of several columns in year [j]: the first column that is not known. And of the years from [j] to [last]: the first in which one is not. *)
let[@def] rec first_gap_of_year (j : t) (l : cell list list) : t = match l with [] -> 0Z | r :: more -> let c = cell_number j r in if is_known c then first_gap_of_year j more else c.why
let[@def] rec first_gap_of_years (l : cell list list) (j : t) (last : t) : t = if last < j then 0Z else if year_known j l then first_gap_of_years l (j + 1Z) last else first_gap_of_year j l
[@@decreases if last < j then 0Z else last - j + 1Z]

(* {1 A figure of one number} *)

let[@def] or_no_answer (r : t) : t = if r = 0Z then 5Z else r
(* The reason when the figure is missing. With enough known cells it can still be without an answer: a trend of fewer than five years, and a part whose second number is above 0 in no year. *)
let[@def] why_missing (q : given) (own : own) (f : wanted) : t =
  let kind = number f.kind in let gaps = number f.gaps in let row = row_in own.rows (column_number 1Z f.columns) in let rows = rows_in own.rows f.columns in
  if kind = 1Z then or_no_answer (first_gap_in row)
  else if kind = 2Z then (if is_given gaps (known_cells row) (many row) then 5Z else or_no_answer (first_gap_in row))
  else if kind = 3Z then (let b = row_in own.rows (column_number 2Z f.columns) in if is_given gaps (known_beside row b) (many_beside row b) then 5Z else or_no_answer (first_gap_beside row b))
  else if kind = 4Z then or_no_answer (first_gap_among rows)
  else if kind = 5Z then or_no_answer (first_gap_of_years rows 1Z (many row))
  else if kind = 6Z then (match row with [] -> 5Z | c :: _ -> c.why)
  else
    (* A name that is absent has its own reason. A text without a code has that of section 16, and one with a code is missing only when it is not assessed, which is blank. *)
    (match name_in own.names (column_number 1Z f.columns) with
     | Names_spec.Unnamed w -> number w
     | Names_spec.Text a -> let c = Names_spec.code_of (number f.extra) (Names_spec.Text a) in if is_known c then 4Z else c.why)
let[@def] has_reason (x : entry) (r : t) : bool = match x with One v -> (match v.f with None -> v.r = r | Some _ -> v.r = 0Z) | Any _ | Absent _ -> false

(* {1 Villages} *)

(* Each line for key [k] is blank. *)
let[@def] rec each_blank (k : t) (l : value_line list) : bool = match l with [] -> true | x :: more -> (not (is_for k x.village) || (match x.amount with Word None -> true | _ -> false)) && each_blank k more
let[@def] rec each_blank_list (k : t) (l : list_line list) : bool = match l with [] -> true | x :: more -> (not (is_for k x.watershed) || (match x.bag with Blank -> true | Full _ -> false)) && each_blank_list k more
(* Why village [k] has no amount and watershed [k] no list: no layer, no line, only blank lines, and else lines that differ. *)
let[@def] why_no_amount (values : values) (k : t) : t = match values with No_layer -> 1Z | Layer l -> if not (has_line k l) then 2Z else if each_blank k l then 4Z else 3Z
let[@def] why_no_list (lists : lists) (k : t) : t = match lists with No_lists -> 1Z | Lists l -> if not (has_list k l) then 2Z else if each_blank_list k l then 4Z else 3Z
(* The reason of the first village of a list whose amount is not known. *)
let[@def] rec first_village_gap (values : values) (l : word list) : t = match l with [] -> 0Z | w :: more -> if village_silent values w then why_no_amount values (number w) else first_village_gap values more
