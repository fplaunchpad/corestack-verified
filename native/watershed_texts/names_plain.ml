(* Section 16 a second time: the code of a kind from its name. Places: 1 table, 2 the number of names, and the names from 3 on. A name is two words, 1 and how many
   characters it has, and then these; or 0 and the reason why it is absent. *)
open Bigint
open Word_spec
open Plain

(* {1 Where the names stand} *)

let[@def] name_end (l : word list) (p : t) : t = if number_at l p = 0Z then p + 2Z else p + 2Z + number_at l (p + 1Z)
let[@def] is_name (l : word list) (p : t) : bool = is_number l p && (number_at l p = 0Z || (number_at l p = 1Z && is_number l (p + 1Z) && 0Z <= number_at l (p + 1Z))) && p + 2Z <= amount l && name_end l p <= amount l
let[@def] rec names_fit (l : word list) (p : t) (n : t) : bool = n <= 0Z || (is_name l p && names_fit l (name_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
(* The place behind [n] names. *)
let[@def] rec names_end (l : word list) (p : t) (n : t) : t = if n <= 0Z then p else names_end l (name_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec some_long_name (l : word list) (p : t) (n : t) : bool = 1Z <= n && ((number_at l p = 1Z && 1_001Z <= number_at l (p + 1Z)) || some_long_name l (name_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec bad_letters (l : word list) (q : t) (stop : t) : bool = q < stop && (bad_argument l q 0Z 1_114_111Z || bad_letters l (q + 1Z) stop)
[@@decreases if q < stop then stop - q else 0Z]
let[@def] rec some_bad_name (l : word list) (p : t) (n : t) : bool =
  1Z <= n && ((if number_at l p = 0Z then bad_argument l (p + 1Z) 1Z 5Z else bad_letters l (p + 2Z) (name_end l p)) || some_bad_name l (name_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]

(* {1 What a name spells} *)

let[@def] is_gap (c : t) : bool = c = 32Z || c = 45Z || c = 95Z || c = 9Z || c = 10Z || c = 13Z
let[@def] is_letter (c : t) (small : t) : bool = c = small && not (is_gap c) && (c < 65Z || 91Z <= c) || (65Z <= c && c <= 90Z && c + 32Z = small)
(* The characters from place [q] on spell the rest of a name. [place] is 0 in front of its first letter, 1 behind a letter, and 2 behind a letter and a gap. *)
let[@def] rec spells (l : word list) (q : t) (stop : t) (place : t) (name : t list) : bool =
  if stop <= q then (match name with [] -> true | _ :: _ -> false)
  else if is_gap (number_at l q) then spells l (q + 1Z) stop (if place = 0Z then 0Z else 2Z) name
  else match name with
    | [] -> false
    | c :: rest -> if place = 2Z then c = 32Z && (match rest with [] -> false | d :: rest -> is_letter (number_at l q) d && spells l (q + 1Z) stop 1Z rest) else is_letter (number_at l q) c && spells l (q + 1Z) stop 1Z rest
[@@decreases if q < stop then stop - q else 0Z]
let[@def] is_spelled (l : word list) (q : t) (stop : t) (name : t list) : bool = spells l q stop 0Z name

(* hard rock; alluvium; alluvial *)
let[@def] aquifer_code (l : word list) (q : t) (stop : t) : t =
  if is_spelled l q stop [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ] then 0Z
  else if is_spelled l q stop [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ] || is_spelled l q stop [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ] then 1Z else -1Z
(* safe; semi critical; critical; over exploited; not assessed; not accessed *)
let[@def] class_code (l : word list) (q : t) (stop : t) : t =
  if is_spelled l q stop [ 115Z; 97Z; 102Z; 101Z ] then 0Z
  else if is_spelled l q stop [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] then 1Z
  else if is_spelled l q stop [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] then 2Z
  else if is_spelled l q stop [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ] then 3Z
  else if is_spelled l q stop [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ] || is_spelled l q stop [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] then 4Z else -1Z
(* Nothing, or: no data *)
let[@def] says_nothing (l : word list) (q : t) (stop : t) : bool = is_spelled l q stop [] || is_spelled l q stop [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ]
(* The code of the name at place [p], and why it has none. *)
let[@def] code_at (l : word list) (table : t) (p : t) : t = if table = 0Z then aquifer_code l (p + 2Z) (name_end l p) else class_code l (p + 2Z) (name_end l p)
let[@def] code_reason (l : word list) (table : t) (p : t) : t =
  if number_at l p = 0Z then number_at l (p + 1Z) else if says_nothing l (p + 2Z) (name_end l p) then 4Z else no_answer_if (code_at l table p < 0Z)

(* {1 A question} *)

let[@def] names_question (l : word list) : bool = 3Z <= amount l && is_number l 2Z && 0Z <= number_at l 2Z && names_fit l 3Z (number_at l 2Z) && names_end l 3Z (number_at l 2Z) = amount l
let[@def] names_argument (l : word list) : bool = bad_argument l 1Z 0Z 1Z
let[@def] names_size (l : word list) : bool = outside 1Z (number_at l 2Z) 100_000Z || some_long_name l 3Z (number_at l 2Z)
let[@def] names_range (l : word list) : bool = some_bad_name l 3Z (number_at l 2Z)
let[@def] name_says (l : word list) (a : t option list) (p : t) (o : t) : bool =
  let r = code_reason l (number_at l 1Z) p in let c = code_at l (number_at l 1Z) p in is_figure a o r c && Rows_plain.is_fraction a (o + 2Z) r c 1Z
let[@def] rec names_say (l : word list) (a : t option list) (p : t) (n : t) (o : t) : bool = n <= 0Z || (name_says l a p o && names_say l a (name_end l p) (n - 1Z) (o + 5Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] names_says (l : word list) (a : t option list) : bool = size a = 1Z + 5Z * number_at l 2Z && names_say l a 3Z (number_at l 2Z) 1Z
