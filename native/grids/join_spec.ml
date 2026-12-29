(* Section 4: tables joined by a key. Definition. A key and a value are texts, or missing. *)
open Bigint
open Basic_spec

type table_line = { key : letters option; values : letters option list }
type table = { columns : letters list; lines : table_line list }

(* {1 Tables} *)

let[@def] same_key (a : letters option) (b : letters option) : bool = match a, b with Some a, Some b -> same_text a b | _ -> false
(* The lines with this key in their order, none for a missing key. *)
let[@def] rec with_key (key : letters option) (l : table_line list) : table_line list =
  match l with [] -> [] | x :: rest -> if same_key key x.key then x :: with_key key rest else with_key key rest
let[@def] rec has_text (n : letters) (l : letters list) : bool = match l with [] -> false | m :: rest -> same_text n m || has_text n rest
let[@def] rec all_apart (l : letters list) : bool = match l with [] -> true | n :: rest -> not (has_text n rest) && all_apart rest
let[@def] rec lines_filled (n : t) (l : table_line list) : bool = match l with [] -> true | x :: rest -> long_ x.values = n && lines_filled n rest
let[@def] rec key_twice (l : table_line list) : bool = match l with [] -> false | x :: rest -> (match with_key x.key rest with [] -> false | _ -> true) || key_twice rest

(* {1 Joining}  What one table gives to a line of the answer: the names of its columns and the values of the joined line. *)

type gift = { names : letters list; given : letters option list }
(* Each of the lines [found] in front of each of [ways]. *)
let[@def] rec one_before (g : gift) (ways : gift list list) (more : gift list list) : gift list list = match ways with [] -> more | w :: rest -> (g :: w) :: one_before g rest more
let[@def] rec each_before (names : letters list) (found : table_line list) (ways : gift list list) : gift list list =
  match found with [] -> [] | x :: rest -> one_before { names; given = x.values } ways (each_before names rest ways)
(* The ways in which a line with this key goes on through the further tables: for each line that it becomes, what they give to it. *)
let[@def] rec ways (outer : bool) (key : letters option) (tables : table option list) : gift list list =
  match tables with
  | [] -> [ [] ]
  | None :: rest -> ways outer key rest
  | Some t :: rest -> (match with_key key t.lines with [] -> if outer then ways outer key rest else [] | x :: more -> each_before t.columns (x :: more) (ways outer key rest))

type row = { of_key : letters option; gifts : gift list }
let[@def] rec rows_with (key : letters option) (g : gift) (ways : gift list list) (more : row list) : row list = match ways with [] -> more | w :: rest -> { of_key = key; gifts = g :: w } :: rows_with key g rest more
let[@def] rec all_rows (outer : bool) (columns : letters list) (first : table_line list) (tables : table option list) : row list =
  match first with [] -> [] | x :: rest -> rows_with x.key { names = columns; given = x.values } (ways outer x.key tables) (all_rows outer columns rest tables)

(* {1 How many lines there are}  after each table. [n] lines have come from each line of the first table so far. *)

type grown = { from_key : letters option; so_far : t }
let[@def] rec beginnings (first : table_line list) : grown list = match first with [] -> [] | x :: rest -> { from_key = x.key; so_far = 1Z } :: beginnings rest
let[@def] times_met (outer : bool) (key : letters option) (l : table_line list) : t = let k = long_ (with_key key l) in if k = 0Z && outer then 1Z else k
let[@def] rec grow (outer : bool) (l : table_line list) (s : grown list) : grown list =
  match s with [] -> [] | g :: rest -> { from_key = g.from_key; so_far = g.so_far * times_met outer g.from_key l } :: grow outer l rest
let[@def] rec grown_sum (s : grown list) : t = match s with [] -> 0Z | g :: rest -> g.so_far + grown_sum rest
let[@def] rec too_many (outer : bool) (s : grown list) (tables : table option list) : bool =
  match tables with [] -> false | None :: rest -> too_many outer s rest | Some t :: rest -> let s = grow outer t.lines s in 10_000_000Z < grown_sum s || too_many outer s rest

(* {1 Values} *)

(* What a table gives for the column, if it has it. *)
let[@def] rec value_in (name : letters) (names : letters list) (given : letters option list) : letters option =
  match names, given with n :: names, v :: given -> if same_text name n then v else value_in name names given | _ -> None
let[@def] rec chosen (latest : bool) (name : letters) (l : gift list) : letters option =
  match l with
  | [] -> None
  | g :: rest ->
    if latest then (match chosen latest name rest with None -> value_in name g.names g.given | v -> v)
    else (match value_in name g.names g.given with None -> chosen latest name rest | v -> v)
let[@def] rec some_unlike (v : letters) (name : letters) (l : gift list) : bool =
  match l with [] -> false | g :: rest -> (match value_in name g.names g.given with None -> false | Some w -> not (same_text v w)) || some_unlike v name rest
let[@def] in_doubt (name : letters) (l : gift list) : bool = match chosen false name l with None -> false | Some v -> some_unlike v name l

(* The columns of the first table, and then those of each table that are not there yet. *)
let[@def] rec add_last (l : letters list) (n : letters) : letters list = match l with [] -> [ n ] | m :: rest -> m :: add_last rest n
let[@def] rec add_columns (l : letters list) (more : letters list) : letters list = match more with [] -> l | n :: rest -> add_columns (if has_text n l then l else add_last l n) rest
let[@def] rec all_columns (l : letters list) (tables : table option list) : letters list =
  match tables with [] -> l | None :: rest -> all_columns l rest | Some t :: rest -> all_columns (add_columns l t.columns) rest

(* {1 The answer} *)

let[@def] rec values_written (latest : bool) (columns : letters list) (l : gift list) (more : t list) : t list =
  match columns with [] -> more | n :: rest -> name_written (chosen latest n l) (values_written latest rest l more)
let[@def] rec doubts (columns : letters list) (l : gift list) : letters list = match columns with [] -> [] | n :: rest -> if in_doubt n l then n :: doubts rest l else doubts rest l
let[@def] rec rows_written (latest : bool) (columns : letters list) (rows : row list) (more : t list) : t list =
  match rows with
  | [] -> more
  | r :: rest -> let d = doubts columns r.gifts in name_written r.of_key (values_written latest columns r.gifts (long_ d :: texts_written d (rows_written latest columns rest more)))
let[@def] rec absent_from (i : t) (tables : table option list) : t list = match tables with [] -> [] | None :: rest -> i :: absent_from (i + 1Z) rest | Some _ :: rest -> absent_from (i + 1Z) rest
let[@def] joined_answer (outer : bool) (latest : bool) (first : table) (tables : table option list) : t list =
  let columns = all_columns first.columns tables in let rows = all_rows outer first.columns first.lines tables in
  long_ columns :: texts_written columns (long_ rows :: rows_written latest columns rows (list_written (absent_from 1Z tables) []))

(* {1 Refusals} *)

let[@def] table_long (t : table) : bool = 1_000Z < long_ t.columns || 1_000_000Z < long_ t.lines
let[@def] rec tables_long (l : table option list) : bool = match l with [] -> false | None :: rest -> tables_long rest | Some t :: rest -> table_long t || tables_long rest
let[@def] rec tables_apart (l : table option list) : bool = match l with [] -> true | None :: rest -> tables_apart rest | Some t :: rest -> all_apart t.columns && tables_apart rest
let[@def] rec tables_filled (l : table option list) : bool = match l with [] -> true | None :: rest -> tables_filled rest | Some t :: rest -> lines_filled (long_ t.columns) t.lines && tables_filled rest
(* The place of the first table with a key on two lines, 0 for none. *)
let[@def] rec first_twice (i : t) (l : table option list) : t = match l with [] -> 0Z | None :: rest -> first_twice (i + 1Z) rest | Some t :: rest -> if key_twice t.lines then i else first_twice (i + 1Z) rest
