(* Sections 1 and 2 of the rule: whole numbers, and one way to treat what is missing. Definition. The other sections use this block.

   A missing value is None and no number, so nothing that is worked out can be equal to it. *)
open Bigint
open Word_spec

(* {1 Numbers} *)

(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z
(* The condition [x op y]. [op] is 1 for =, 2 for not =, 3 for >, 4 for <, 5 for >= and 6 for <=. *)
let[@def] holds (op : t) (x : t) (y : t) : bool =
  if op = 1Z then x = y else if op = 2Z then x <> y else if op = 3Z then y < x else if op = 4Z then x < y else if op = 5Z then y <= x else x <= y

(* {1 Words} *)

let[@def] rec words (l : word list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + words rest
(* The whole number that a word is, and 0 when it is none. *)
let[@def] number (w : word) : t = match w with Word (Some v) -> v | Word None | Odd -> 0Z
(* An argument has to be a whole number of its range. *)
let[@def] is_from_to (low : t) (w : word) (high : t) : bool = match w with Word (Some v) -> low <= v && v <= high | Word None | Odd -> false
(* An answer of one number: a reason why there is no other. 2 is no question, 11 Argument, 12 Size and 13 Range. *)
let[@def] refuse (why : t) : t option list = [ Some why ]

(* {1 Cells and figures}  A value and a reason: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer. *)

type cell = { v : t option; why : t }
let[@def] known (v : t) : cell = { v = Some v; why = 0Z }
let[@def] missing (why : t) : cell = { v = None; why }
(* The reason decides whether there is a value. *)
let[@def] over (why : t) (v : t) : cell = if why <> 0Z then missing why else known v
let[@def] num (c : cell) : t = match c.v with Some v -> v | None -> 0Z

(* Two words: the value and the reason. The reason -1, which no cell may have, stands for words that are neither. *)
let[@def] cell_of (v : word) (r : word) : cell = match v, r with Word v, Word (Some why) -> { v; why } | _ -> { v = None; why = -1Z }
let[@def] rec cells_of (l : word list) : cell list = match l with v :: r :: rest -> cell_of v r :: cells_of rest | _ -> []
(* The value is missing exactly when the reason is not 0, the reason is one of the six, and a known value is in its range. *)
let[@def] is_cell (low : t) (high : t) (c : cell) : bool =
  0Z <= c.why && c.why <= 5Z && (match c.v with None -> c.why <> 0Z | Some v -> c.why = 0Z && low <= v && v <= high)
let[@def] rec are_cells (low : t) (high : t) (l : cell list) : bool = match l with [] -> true | c :: rest -> is_cell low high c && are_cells low high rest

let[@def] rec count (l : cell list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + count rest
let[@def] rec knowns (l : cell list) : t = match l with [] -> 0Z | c :: rest -> one_if (c.why = 0Z) + knowns rest
(* The first [n] cells, and those behind them. *)
let[@def] rec first_cells (n : t) (l : cell list) : cell list = if n <= 0Z then [] else match l with [] -> [] | c :: rest -> c :: first_cells (n - 1Z) rest
let[@def] rec cells_behind (n : t) (l : cell list) : cell list = if n <= 0Z then l else match l with [] -> [] | _ :: rest -> cells_behind (n - 1Z) rest
(* The reason of the first missing cell, 0 when all are known. *)
let[@def] rec first_missing (l : cell list) : t = match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else first_missing rest
let[@def] rec sum (l : cell list) : t = match l with [] -> 0Z | c :: rest -> num c + sum rest
(* A figure that names some cells, and can be without an answer. *)
let[@def] figure (cells : cell list) (answer : bool) (v : t) : cell = let why = first_missing cells in over (if why <> 0Z then why else if answer then 0Z else 5Z) v
(* A list with gaps: why a figure over it is missing, 0 when it is not. [gaps] is 0 for strict and 1 for skip. *)
let[@def] gap_reason (gaps : t) (l : cell list) : t =
  match l with [] -> 5Z | _ :: _ -> let why = first_missing l in if why <> 0Z && gaps = 1Z && knowns l <> 0Z then 0Z else why

(* {1 Numbers of an answer} *)

let[@def] put (f : cell) (rest : t option list) : t option list = f.v :: Some f.why :: rest
