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

(* {1 Which layer}  Layer [i] of the line, counted from 1. *)

let[@def] rec layer_in (l : values list) (i : t) : values = match l with [] -> No_layer | x :: more -> if i <= 1Z then x else layer_in more (i - 1Z)

(* {1 Names}  A capital is its small letter, and a hyphen, an underscore, a tab, a line end and a return are a space. Of several spaces one stays, and none in front or at the end. *)

let[@def] small_letter (c : t) : t = if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c
let[@def] rec spaced_once (l : word list) : t list =
  match l with [] -> [] | w :: more -> let c = small_letter (number w) in let rest = spaced_once more in if c = 32Z then (match rest with [] -> [] | d :: _ -> if d = 32Z then rest else c :: rest) else c :: rest
let[@def] made_plain (l : word list) : t list = match spaced_once l with [] -> [] | c :: more -> if c = 32Z then more else c :: more
(* The code [c] of a plain text. Table 0: hard rock 0, alluvium and alluvial 1. Table 1: safe 0, semi critical 1, critical 2, over exploited 3, not assessed and not accessed 4. Nothing and no data are
   blank, and another text has no answer. *)
let[@def] has_code (table : t) (text : t list) (c : cell) : bool @ ghost = ghost_ (
  if text === [] || text === [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] then c === { v = None; why = 4Z }
  else if table = 0Z then (if text === [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ] then c === { v = Some 0Z; why = 0Z } else if text === [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ] then c === { v = Some 1Z; why = 0Z } else if text === [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ] then c === { v = Some 1Z; why = 0Z } else c === { v = None; why = 5Z })
  else (if text === [ 115Z; 97Z; 102Z; 101Z ] then c === { v = Some 0Z; why = 0Z } else if text === [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] then c === { v = Some 1Z; why = 0Z } else if text === [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] then c === { v = Some 2Z; why = 0Z } else if text === [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ] then c === { v = Some 3Z; why = 0Z } else if text === [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ] then c === { v = Some 4Z; why = 0Z } else if text === [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] then c === { v = Some 4Z; why = 0Z } else c === { v = None; why = 5Z }))
