(* Sections 1 and 2 of the rule: whole numbers, layers, cells, and one way to treat what is missing. Definition. The other sections use this block. *)
open Bigint

(* {1 Numbers} *)

(* The mark M for a missing value. *)
let[@def transparent] m (u : unit) : t = -1_000_000_000_000Z
(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z
let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let[@def] rec is_in (v : t) (l : t list) : bool = match l with [] -> false | w :: rest -> v = w || is_in v rest

(* {1 Lines and layers}  A line has some numbers, of which the first is its key when it has one, and up to two bags. A bag is a list of numbers or M: a text is
   the list of its characters, each as its number in Unicode, and a list of villages or watersheds is one too. [odd]: some word of the line is no whole number.
   There it is M, and the question is refused. *)

type bag = Blank | Full of t list
type line = { nums : t list; one : bag; two : bag; odd : bool }
type layer = Absent | Lines of line list

(* Number [j] of a line, the first is 0. *)
let[@def] rec field (l : t list) (j : t) : t = match l with [] -> m () | v :: rest -> if j <= 0Z then v else field rest (j - 1Z)
let[@def] key (x : line) : t = field x.nums 0Z
let[@def] rec how_many (l : line list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let[@def] lines_in (l : layer) : line list = match l with Absent -> [] | Lines l -> l

(* {1 Figures}  A value and a reason: 0 known, 1 no layer, 2 no line, 3 differ, 4 blank, 5 no answer, 6 not in a list of names. The value is M exactly when
   the reason is not 0. A cell is a figure too. *)

type figure = { v : t; why : t }
let[@def] known (v : t) : figure = { v; why = 0Z }
let[@def] missing (why : t) : figure = { v = m (); why }
(* A plain value: M has the reason 4. *)
let[@def] plain (v : t) : figure = if v = m () then missing 4Z else known v

(* {1 Cells} *)

(* What the lines with the key have as number [j]. *)
let[@def] rec found (k : t) (j : t) (l : line list) : t list = match l with [] -> [] | x :: rest -> if key x = k then field x.nums j :: found k j rest else found k j rest
let[@def] rec all_same (v : t) (l : t list) : bool = match l with [] -> true | w :: rest -> v = w && all_same v rest
let[@def] cell (layer : layer) (k : t) (j : t) : figure =
  match layer with
  | Absent -> missing 1Z
  | Lines l -> (match found k j l with [] -> missing 2Z | v :: rest -> if not (all_same v rest) then missing 3Z else if v = m () then missing 4Z else known v)

(* The same for a bag: the bag that the lines with the key have, and Blank when it is missing. *)
let[@def] rec same_list (a : t list) (b : t list) : bool = match a, b with [], [] -> true | v :: a, w :: b -> v = w && same_list a b | _ -> false
let[@def] same_bag (a : bag) (b : bag) : bool = match a, b with Blank, Blank -> true | Full a, Full b -> same_list a b | _ -> false
let[@def] rec bags_found (k : t) (l : line list) : bag list = match l with [] -> [] | x :: rest -> if key x = k then x.one :: bags_found k rest else bags_found k rest
let[@def] rec all_same_bags (b : bag) (l : bag list) : bool = match l with [] -> true | c :: rest -> same_bag b c && all_same_bags b rest
let[@def] bag_cell (layer : layer) (k : t) : bag =
  match layer with Absent -> Blank | Lines l -> (match bags_found k l with [] -> Blank | b :: rest -> if all_same_bags b rest then b else Blank)

(* {1 Figures over several cells} *)

let[@def] rec count (l : figure list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + count rest
let[@def] rec knowns (l : figure list) : t = match l with [] -> 0Z | c :: rest -> one_if (c.why = 0Z) + knowns rest
(* The reason of the first missing one, 0 when all are known. *)
let[@def] rec first_missing (l : figure list) : t = match l with [] -> 0Z | c :: rest -> if c.why <> 0Z then c.why else first_missing rest
(* Lists with gaps. Why a figure over such a list is missing, 0 when it is not: [gaps] is 0 for strict and 1 for skip. *)
let[@def] gap_reason (gaps : t) (l : figure list) : t = if count l = 0Z then 5Z else if gaps = 1Z && knowns l <> 0Z then 0Z else first_missing l
let[@def] over (why : t) (v : t) : figure = if why <> 0Z then missing why else known v

(* {1 Numbers of an answer} *)

let[@def] put (f : figure) (rest : t list) : t list = f.v :: f.why :: rest
