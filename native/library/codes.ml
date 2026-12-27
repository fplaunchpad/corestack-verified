(* A table from codes to codes.

   Answer [i] of the table belongs to code [first + i]. Every other code has the answer
   that the table states for unknown codes. A missing value is an unknown code: for an
   answer of its own it needs a line in the table. Codes near the largest [int] work: a
   line whose code would not fit in an [int] belongs to no code. *)
open Values

(* {1 Specification} *)

type table = { first : int; answers : int iarray; other : int }

(* The table has a line for the code. *)
let[@def] listed (t : table) (c : int) = t.first <= c && c - t.first < Iarray.length t.answers && 0 <= c - t.first

let[@def] answer (t : table) (c : int) = if listed t c then item t.answers (c - t.first) else t.other

(* From line [i] on, the answers lie between [low] and [high]. *)
let[@def] rec answers_within (t : table) (low : int) (high : int) (i : int) =
  if 0 <= i && i < Iarray.length t.answers then
    low <= item t.answers i && item t.answers i <= high && answers_within t low high (i + 1)
  else true
[@@decreases let i : int = i in
  if 0 <= i && i < Iarray.length t.answers then Iarray.length t.answers - i else 0]

(* {1 Laws} *)

let rec (one_within @ total) (t : table) (low : int) (high : int)
    (i : {i : int | 0 <= i && answers_within t low high i})
    (k : {k : int | i <= k && k < Iarray.length t.answers}) :
    {u : unit | low <= item t.answers k && item t.answers k <= high} =
  answers_within_def t low high i;
  if k = i then () else one_within t low high (i + 1) k
[@@decreases let i : int = i in
  if 0 <= i && i < Iarray.length t.answers then Iarray.length t.answers - i else 0]

(* Every number has an answer, and it is one of the table or the stated one: when those lie
   between two bounds, so does the answer to any code. *)
let (total_within @ total) (t : table) (low : int)
    (high : {h : int | answers_within t low h 0 && low <= t.other && t.other <= h}) (c : int) :
    {u : unit | low <= answer t c && answer t c <= high} =
  answer_def t c; listed_def t c;
  if listed t c then one_within t low high 0 (c - t.first) else ()

(* Line [i] is the answer to code [first + i]. *)
let (line @ total) (t : table)
    (i : {i : int | 0 <= i && i < Iarray.length t.answers && t.first <= t.first + i}) :
    {u : unit | answer t (t.first + i) = item t.answers i} =
  answer_def t (t.first + i); listed_def t (t.first + i)

let (below @ total) (t : table) (c : {c : int | c < t.first}) : {u : unit | answer t c = t.other} =
  answer_def t c; listed_def t c

let (unknown @ total) (t : table) (c : {c : int | not (listed t c)}) : {u : unit | answer t c = t.other} =
  answer_def t c

(* {1 Code} *)

let[@inline] (look_up @ total) (t : table) (c : int) : {v : int | v = answer t c} =
  ghost_ (answer_def t c; listed_def t c; item_def t.answers (c - t.first));
  let i = c - t.first in
  if t.first <= c && 0 <= i && i < Iarray.length t.answers then Iarray.Refined.get t.answers i else t.other

let rec (check_within @ total) (t : table) (low : int) (high : int) (i : {i : int | 0 <= i}) :
    {b : bool | b = answers_within t low high i} =
  ghost_ (answers_within_def t low high i);
  if i < Iarray.length t.answers then
    let v = get t.answers i in
    low <= v && v <= high && check_within t low high (i + 1)
  else true
[@@decreases let i : int = i in if i < Iarray.length t.answers then Iarray.length t.answers - i else 0]
