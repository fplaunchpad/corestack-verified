(* A table from pairs of codes to one code.

   Line [i] of the table belongs to the first code [first_a + i], and column [j] to the second
   code [first_b + j]. When either code is unknown, the answer is the one that the table
   states. The two codes are looked up one after the other, so an unknown code can never be
   taken for another pair. *)
open Values

(* {1 Specification} *)

type table = { first_a : int; first_b : int; lines : int iarray iarray; other : int }

let[@def transparent] known_a (t : table) (a : int) =
  t.first_a <= a && 0 <= a - t.first_a && a - t.first_a < Iarray.length t.lines

(* The line of the first code [a], as a table of the second code. *)
let[@def] line (t : table) (a : int) =
  if known_a t a then
    let i : {i : int | 0 <= i && i < Iarray.length t.lines} = a - t.first_a in
    Some { Codes.first = t.first_b; answers = Iarray.Refined.get t.lines i; other = t.other }
  else None

let[@def] answer (t : table) (a : int) (b : int) =
  match line t a with
  | None -> t.other
  | Some l -> Codes.answer l b

(* {1 Laws} *)

(* The line of the code that comes [i] places after [first_a] is line [i]. *)
let (line_is @ total) (t : table) (i : {i : int | 0 <= i && i < Iarray.length t.lines})
    (a : {a : int | t.first_a <= a && a - t.first_a = i}) :
    {u : unit | match line t a with Some l -> l.answers === Iarray.Refined.get t.lines i | None -> false} =
  line_def t a

(* Column [j] of that line is the answer to the pair [a], [first_b + j]. *)
let (cell @ total) (t : table) (a : int) (l : {l : Codes.table | line t a === Some l})
    (j : {j : int | 0 <= j && j < Iarray.length l.answers && t.first_b <= t.first_b + j}) :
    {u : unit | answer t a (t.first_b + j) = item l.answers j} =
  line_def t a; answer_def t a (t.first_b + j); Codes.line l j

(* Every other pair has the stated answer, whichever of the two codes is unknown. *)
let (unknown_a @ total) (t : table) (a : {a : int | not (known_a t a)}) (b : int) :
    {u : unit | answer t a b = t.other} =
  answer_def t a b; line_def t a

let (unknown_b @ total) (t : table) (a : int) (l : {l : Codes.table | line t a === Some l})
    (b : {b : int | not (Codes.listed l b)}) : {u : unit | answer t a b = t.other} =
  answer_def t a b; line_def t a; Codes.unknown l b

(* {1 Code} *)

let (look_up @ total) (t : table) (a : int) (b : int) : {v : int | v = answer t a b} =
  ghost_ (answer_def t a b; line_def t a);
  if t.first_a <= a && 0 <= a - t.first_a && a - t.first_a < Iarray.length t.lines then
    let i : {i : int | 0 <= i && i < Iarray.length t.lines} = a - t.first_a in
    Codes.look_up { Codes.first = t.first_b; answers = Iarray.Refined.get t.lines i; other = t.other } b
  else t.other
