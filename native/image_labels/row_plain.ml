(* What the sections of rule_4.md share in the second statement: words and lists of words by their places. Nothing of the definition is used. Number 0 is the
   first word of a line. [l] are the words of a line. *)
open Bigint
open Word_spec
open Plain

let[@def] is_word (l : word list) (i : t) : bool = is_number l i || is_mark l i
(* Words from place [i] on, [n] of them, are numbers or marks. *)
let[@def] rec all_words (l : word list) (i : t) (n : t) : bool = n <= 0Z || (is_word l i && all_words l (i + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
(* A number at place [i] is outside a range. The mark is not. *)
let[@def] wrong_at (l : word list) (i : t) (low : t) (high : t) : bool = is_number l i && outside low (number_at l i) high
let[@def] rec some_wrong (l : word list) (i : t) (n : t) (low : t) (high : t) : bool = 1Z <= n && (wrong_at l i low high || some_wrong l (i + 1Z) (n - 1Z) low high)
[@@decreases if n < 0Z then 0Z else n]
(* What stands at place [i], and at [n] places from there on. *)
let[@def] value_at (l : word list) (i : t) : t option = if is_number l i then Some (number_at l i) else None
let[@def] rec values_at (l : word list) (i : t) (n : t) : t option list = if n <= 0Z then [] else value_at l i :: values_at l (i + 1Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
(* [v] is one of [n] numbers from place [i] on. *)
let[@def] rec one_of (l : word list) (i : t) (n : t) (v : t) : bool = 1Z <= n && (number_at l i = v || one_of l (i + 1Z) (n - 1Z) v)
[@@decreases if n < 0Z then 0Z else n]

(* {1 Values of an answer} *)

let[@def] is_gone (v : t option) : bool = match v with Some _ -> false | None -> true
let[@def] is_value (v : t option) (w : t) : bool = match v with Some v -> v = w | None -> false
let[@def] is_same (v : t option) (w : t option) : bool = match w with Some w -> is_value v w | None -> is_gone v
