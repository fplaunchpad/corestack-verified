(* Sections 1 and 2 of the rule: whole numbers, and one way to treat what is missing. Definition.

   This is the block that all other sections use. What it guarantees: a missing value is never a number that could be taken for a known one; a figure
   that names a missing cell is missing itself, and says why; and the reason is that of the first missing cell in the order in which the figure
   names them. heart_laws.ml proves this for each figure. *)
open Bigint

(* {1 Numbers} *)

(* The mark M for a missing value. *)
let[@def transparent] m (u : unit) : t = -1_000_000_000_000Z
(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z
let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest

(* {1 Layers} *)

(* What stands in a field: nothing, a number, or a list of numbers, in which M can be. *)
type value = Blank | Num of t | Entries of t list
(* [odd]: some word of the line is no whole number. In [key] and [fields] it is M, and the question is refused. *)
type line = { key : t; fields : value list; odd : bool }
type layer = Absent | Lines of line list

let[@def] rec same_list (a : t list) (b : t list) : bool =
  match a, b with [], [] -> true | v :: a, w :: b -> v = w && same_list a b | _ -> false
let[@def] same_value (a : value) (b : value) : bool =
  match a, b with Blank, Blank -> true | Num v, Num w -> v = w | Entries v, Entries w -> same_list v w | _ -> false

(* {1 Cells} *)

(* The value is [Blank] exactly when the reason is not 0. *)
type cell = { value : value; why : t }
let[@def] missing (why : t) : cell = { value = Blank; why }

(* Field [j] of a line, the first is 0. *)
let[@def] rec field (l : value list) (j : t) : value = match l with [] -> Blank | v :: rest -> if j <= 0Z then v else field rest (j - 1Z)
(* What the lines with the key have in field [j]. *)
let[@def] rec found (key : t) (j : t) (l : line list) : value list =
  match l with [] -> [] | x :: rest -> if x.key = key then field x.fields j :: found key j rest else found key j rest
let[@def] rec all_same (v : value) (l : value list) : bool = match l with [] -> true | w :: rest -> same_value v w && all_same v rest

(* 1 no layer, 2 no line, 3 differ, 4 blank, 0 known. *)
let[@def] cell (layer : layer) (key : t) (j : t) : cell =
  match layer with
  | Absent -> missing 1Z
  | Lines l ->
    (match found key j l with
     | [] -> missing 2Z
     | v :: rest -> if not (all_same v rest) then missing 3Z else (match v with Blank -> missing 4Z | Num _ | Entries _ -> { value = v; why = 0Z }))

(* The cells of the fields from [j] up to and without [n]. *)
let[@def] rec row (layer : layer) (key : t) (j : t) (n : t) : cell list = if j < n then cell layer key j :: row layer key (j + 1Z) n else []
[@@decreases if j < n then n - j else 0Z]
let[@def] rec at (l : cell list) (j : t) : cell = match l with [] -> missing 4Z | c :: rest -> if j <= 0Z then c else at rest (j - 1Z)

(* The number and the list of a known cell. *)
let[@def] num (c : cell) : t = match c.value with Num v -> v | Blank | Entries _ -> 0Z
let[@def] entries (c : cell) : t list = match c.value with Entries l -> l | Blank | Num _ -> []

(* {1 Figures} *)

(* The value is M exactly when the reason is not 0. *)
type figure = { v : t; reason : t }
let[@def] known (v : t) : figure = { v; reason = 0Z }
let[@def] none (reason : t) : figure = { v = m (); reason }

(* The reason of the first missing cell, 0 when all are known. *)
let[@def] rec first_missing (l : cell list) : t = match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else first_missing rest
(* [v] when all cells that the figure names are known. *)
let[@def] figure (cells : cell list) (v : t) : figure = let why = first_missing cells in if why <> 0Z then none why else known v
(* The same for a figure that can be without an answer, which has reason 5. *)
let[@def] figure_if (cells : cell list) (answer : bool) (v : t) : figure =
  let why = first_missing cells in if why <> 0Z then none why else if answer then known v else none 5Z
let[@def] rec sum (l : cell list) : t = match l with [] -> 0Z | c :: rest -> num c + sum rest

(* {2 Lists with gaps} *)

let[@def] rec places (l : cell list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + places rest
let[@def] rec knowns (l : cell list) : t = match l with [] -> 0Z | c :: rest -> one_if (c.why = 0Z) + knowns rest
let[@def] rec known_sum (l : cell list) : t = match l with [] -> 0Z | c :: rest -> (if c.why = 0Z then num c else 0Z) + known_sum rest
(* Why a figure over such a list is missing: [gaps] is 0 for strict and 1 for skip. *)
let[@def] gap_reason (gaps : t) (l : cell list) : t =
  if places l = 0Z then 5Z else if gaps = 1Z then (if knowns l = 0Z then first_missing l else 0Z) else first_missing l

(* {1 Reading and writing a column} *)

let[@def] rec is_in (v : t) (l : t list) : bool = match l with [] -> false | w :: rest -> v = w || is_in v rest
(* A blank is given as M here. *)
let[@def] rec read_marks (marks : t list) (l : t list) : t list =
  match l with [] -> [] | x :: rest -> (if is_in x marks then m () else x) :: read_marks marks rest
(* Each value as two numbers: 1 and the value, or 0 and 0 for a blank. [marked]: a missing value is written as [mark], else as blank. *)
let[@def] rec write_marks (marked : bool) (mark : t) (l : t list) : t list =
  match l with
  | [] -> []
  | x :: rest -> if x <> m () then 1Z :: x :: write_marks marked mark rest else if marked then 1Z :: mark :: write_marks marked mark rest else 0Z :: 0Z :: write_marks marked mark rest
