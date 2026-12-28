(* Sections 1 and 2 of the rule: whole numbers, layers, cells, and one way to treat what is missing. Definition. The sections 3 to 8 use this block. *)
open Bigint

(* {1 Numbers} *)

(* The mark M for a missing value. *)
let[@def transparent] m (u : unit) : t = -1_000_000_000_000Z
(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z
let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let[@def] rec is_in (v : t) (l : t list) : bool = match l with [] -> false | w :: rest -> v = w || is_in v rest

(* {1 Layers} *)

(* [odd]: some word of the line is no whole number. In [key] and [fields] it is M, and the question is refused. *)
type line = { key : t; fields : t list; odd : bool }
type layer = Absent | Lines of line list

(* {1 Figures}  A value and a reason: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer, 7 no number. The value is M exactly when the reason
   is not 0. A cell is a figure too. *)

type figure = { v : t; why : t }
let[@def] known (v : t) : figure = { v; why = 0Z }
let[@def] missing (why : t) : figure = { v = m (); why }

(* {1 Cells} *)

(* Field [j] of a line, the first is 0. *)
let[@def] rec field (l : t list) (j : t) : t = match l with [] -> m () | v :: rest -> if j <= 0Z then v else field rest (j - 1Z)
(* What the lines with the key have in field [j]. *)
let[@def] rec found (key : t) (j : t) (l : line list) : t list =
  match l with [] -> [] | x :: rest -> if x.key = key then field x.fields j :: found key j rest else found key j rest
let[@def] rec all_same (v : t) (l : t list) : bool = match l with [] -> true | w :: rest -> v = w && all_same v rest
let[@def] cell (layer : layer) (key : t) (j : t) : figure =
  match layer with
  | Absent -> missing 1Z
  | Lines l ->
    if key < 1Z then missing 7Z
    else (match found key j l with [] -> missing 2Z | v :: rest -> if not (all_same v rest) then missing 3Z else if v = m () then missing 4Z else known v)

let[@def] rec has_line (key : t) (l : line list) : bool = match l with [] -> false | x :: rest -> x.key = key || has_line key rest
(* Whether a number is matched: 0, or the reason why it is not. *)
let[@def] state (layer : layer) (key : t) : t = match layer with Absent -> 1Z | Lines l -> if key < 1Z then 7Z else if has_line key l then 0Z else 2Z

(* What a layer has for one number: its state, and the cells of the first [n] fields. *)
type look = { key_ : t; state_ : t; cells : figure list }
let[@def] rec row (layer : layer) (key : t) (j : t) (n : t) : figure list = if j < n then cell layer key j :: row layer key (j + 1Z) n else []
[@@decreases if j < n then n - j else 0Z]
let[@def] look (layer : layer) (n : t) (key : t) : look = { key_ = key; state_ = state layer key; cells = row layer key 0Z n }
let[@def] rec looks (layer : layer) (n : t) (keys : t list) : look list = match keys with [] -> [] | key :: rest -> look layer n key :: looks layer n rest
let[@def] rec at (l : figure list) (j : t) : figure = match l with [] -> missing 4Z | c :: rest -> if j <= 0Z then c else at rest (j - 1Z)

(* {1 Figures over several cells} *)

let[@def] rec count (l : figure list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + count rest
let[@def] rec knowns (l : figure list) : t = match l with [] -> 0Z | c :: rest -> one_if (c.why = 0Z) + knowns rest
let[@def] rec known_sum (l : figure list) : t = match l with [] -> 0Z | c :: rest -> (if c.why = 0Z then c.v else 0Z) + known_sum rest
(* The reason of the first missing one, 0 when all are known. *)
let[@def] rec first_missing (l : figure list) : t = match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else first_missing rest
(* The sum of the cells that a figure names. *)
let[@def] total (l : figure list) : figure = let why = first_missing l in if why <> 0Z then missing why else known (known_sum l)

(* Lists with gaps. Why a figure over such a list is missing, 0 when it is not: [gaps] is 0 for strict and 1 for skip. *)
let[@def] gap_reason (gaps : t) (l : figure list) : t = if count l = 0Z then 5Z else if gaps = 1Z && knowns l <> 0Z then 0Z else first_missing l
let[@def] over (why : t) (v : t) : figure = if why <> 0Z then missing why else known v

(* {1 Numbers of an answer} *)

let[@def] put (f : figure) (rest : t list) : t list = f.v :: f.why :: rest
