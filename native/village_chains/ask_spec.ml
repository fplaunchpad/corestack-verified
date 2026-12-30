(* What the four questions of this folder share: their arguments, their tables and their cells. Definition. A layer, a line and a bag are those of
   native/village_texts. README.md has the formats as tables. *)
open Bigint
open Cell_spec
open Question_spec

(* {1 Arguments}  They stand in front of the tables, the first word of the line at place 0. *)

let[@def] rec arg (l : word list) (i : t) : t = match l with [] -> 0Z | w :: rest -> if i <= 0Z then number w else arg rest (i - 1Z)
let[@def] rec is_odd_arg (l : word list) (i : t) : bool = match l with [] -> false | w :: rest -> if i <= 0Z then is_odd w else is_odd_arg rest (i - 1Z)
let[@def] rec odd_args (l : word list) (i : t) (stop : t) : bool = i < stop && (is_odd_arg l i || odd_args l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* An argument that is one of two words. *)
let[@def] is_choice (v : t) : bool = v = 0Z || v = 1Z

(* {1 Tables} *)

(* How many numbers and how many bags the lines of a table have. *)
type shape = { g : t; h : t }
type tables = Tables of layer list | No_tables
(* A table for each shape, and nothing behind them. *)
let[@def] rec tables_of (shapes : shape list) (l : word list) : tables =
  match shapes with
  | [] -> (match l with [] -> Tables [] | _ -> No_tables)
  | s :: shapes -> (match layer_of s.g s.h l with No_layer -> No_tables | Layer (x, l) -> (match tables_of shapes l with Tables xs -> Tables (x :: xs) | No_tables -> No_tables))
(* The tables behind the first [n] words. *)
let[@def] tables_behind (n : t) (shapes : shape list) (l : word list) : tables = match split n l with Split (_, rest) -> tables_of shapes rest | Short -> No_tables

(* {1 Cells}  A cell is two numbers, a value and a reason, and the value is M when the reason is not 0. *)

let[@def] rec cells_of (l : t list) : figure list = match l with v :: more -> (match more with why :: rest -> { v; why } :: cells_of rest | [] -> []) | [] -> []
let[@def] cell_right (low : t) (high : t) (c : figure) : bool = if c.why = 0Z then from_to low c.v high else from_to 1Z c.why 5Z && c.v = m ()
let[@def] rec cells_right (low : t) (high : t) (l : figure list) : bool = match l with [] -> true | c :: rest -> cell_right low high c && cells_right low high rest

(* [absent] is 0 for missing and 1 for zero: a cell without a line is the known number 0. *)
let[@def] filled (absent : t) (c : figure) : figure = if absent = 1Z && c.why = 2Z then known 0Z else c
let[@def] rec all_filled (absent : t) (l : figure list) : figure list = match l with [] -> [] | c :: rest -> filled absent c :: all_filled absent rest
(* The sum of the known ones, and the total: 0 strict and 1 skip. *)
let[@def] rec sum (l : figure list) : t = match l with [] -> 0Z | c :: rest -> (if c.why = 0Z then c.v else 0Z) + sum rest
let[@def] total (gaps : t) (l : figure list) : figure = over (gap_reason gaps l) (sum l)

(* {1 Refusals}  2 no question, 11 Argument, 12 Size and 13 Range, the first that holds, and else 0 and the numbers of the answer. *)

let[@def] rec none_odd (l : line list) : bool = match l with [] -> true | x :: rest -> not x.odd && none_odd rest
let[@def] reason (argument : bool) (size : bool) (range : bool) : t = if not argument then 11Z else if not size then 12Z else if not range then 13Z else 0Z
