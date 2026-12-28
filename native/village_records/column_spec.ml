(* Section 5 of the rule: are the entries of a column allowed. Definition. A text is a list of signs, each as its number in Unicode. *)
open Bigint
open Cell_spec

(* {1 Numbers}  An entry is a line: its key is 0 for M, 1 for a number and 2 for N, and its field is the number. A limit is there when its flag is 1. *)

(* 0 allowed, 1 missing, 2 no number, 3 below, 4 above. *)
let[@def] fault (has_low : t) (low : t) (has_high : t) (high : t) (x : line) : t =
  let v = field x.fields 0Z in
  if x.key = 0Z then 1Z else if x.key = 2Z then 2Z else if has_low = 1Z && v < low then 3Z else if has_high = 1Z && v > high then 4Z else 0Z
let[@def] rec faults (has_low : t) (low : t) (has_high : t) (high : t) (l : line list) : t list =
  match l with [] -> [] | x :: rest -> fault has_low low has_high high x :: faults has_low low has_high high rest
let[@def] rec how_often (k : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (v = k) + how_often k rest
(* The place of the first that is [k] or more, when the first of the list has place [i], and 0 for none. *)
let[@def] rec first_from (k : t) (i : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> if k <= v then i else first_from k (i + 1Z) rest
let[@def] checked_numbers (has_low : t) (low : t) (has_high : t) (high : t) (column : layer) : t list =
  match column with
  | Absent -> put (missing 1Z) []
  | Lines l ->
    let f = faults has_low low has_high high l in let first = first_from 2Z 1Z f in
    put (known (one_if (first = 0Z))) [ how_often 1Z f; how_often 2Z f; how_often 3Z f; how_often 4Z f; first ]

(* {1 Cleaning a text} *)

(* A letter A to Z becomes a to z, and the signs 45, 95, 9, 10 and 13 a space. *)
let[@def] plain_sign (c : t) : t = if 65Z <= c && c <= 90Z then c + 32Z else if c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z then 32Z else c
let[@def] rec plain_signs (l : t list) : t list = match l with [] -> [] | c :: rest -> plain_sign c :: plain_signs rest
(* Several spaces in a row become one. *)
let[@def] rec one_space (l : t list) : t list =
  match l with [] -> [] | c :: rest -> (match one_space rest with d :: more -> if c = 32Z && d = 32Z then d :: more else c :: d :: more | [] -> [ c ])
let[@def] front_off (l : t list) : t list = match l with [] -> [] | c :: rest -> if c = 32Z then rest else l
let[@def] rec end_off (l : t list) : t list = match l with [] -> [] | c :: rest -> (match rest with [] -> if c = 32Z then [] else l | _ -> c :: end_off rest)
let[@def] tidy (l : t list) : t list = end_off (front_off (one_space (plain_signs l)))

(* {1 Names}  An entry is a line: its key is 0 for M and 1 for a text, and its fields are the signs. *)

let[@def] rec same_text (a : t list) (b : t list) : bool = match a, b with [], [] -> true | v :: a, w :: b -> v = w && same_text a b | _ -> false
let[@def] no_data (u : unit) : t list = [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ] (* no data *)
(* What an entry is called: nothing when it is missing. *)
let[@def] called (x : line) : t list = if x.key = 0Z then [] else let t = tidy x.fields in if same_text t (no_data ()) then [] else t
let[@def] rec all_called (l : line list) : t list list = match l with [] -> [] | x :: rest -> called x :: all_called rest
let[@def] rec is_among (t : t list) (names : t list list) : bool = match names with [] -> false | n :: rest -> same_text n t || is_among t rest
let[@def] rec named (t : t list) (l : t list list) : t = match l with [] -> 0Z | u :: rest -> one_if (same_text u t) + named t rest
(* How often each name stands in the column, in the order of the names. *)
let[@def] rec each_named (names : t list list) (l : t list list) (rest : t list) : t list = match names with [] -> rest | n :: names -> named n l :: each_named names l rest
let[@def] is_other (names : t list list) (t : t list) : bool = (match t with [] -> false | _ -> true) && not (is_among t names)
let[@def] rec others (names : t list list) (l : t list list) : t = match l with [] -> 0Z | t :: rest -> one_if (is_other names t) + others names rest
let[@def] rec first_other (names : t list list) (i : t) (l : t list list) : t = match l with [] -> 0Z | t :: rest -> if is_other names t then i else first_other names (i + 1Z) rest
let[@def] checked_names (names : line list) (column : layer) : t list =
  match column with
  | Absent -> put (missing 1Z) []
  | Lines l ->
    let names = all_called names in let l = all_called l in let first = first_other names 1Z l in
    put (known (one_if (first = 0Z))) (each_named names l [ named [] l; others names l; first ])

(* Some name is missing, or two are the same. *)
let[@def] rec names_right (l : t list list) : bool = match l with [] -> true | t :: rest -> (match t with [] -> false | _ -> true) && not (is_among t rest) && names_right rest
