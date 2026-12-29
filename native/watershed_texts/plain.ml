(* The rule a second time, about the words of a line and the values of the line that is given out for it. This file has what all sections use. Nothing of the
   definition is used, not its types either, but the type of a word: what a number means is said by its place alone. Number 0 is the first of a line. The laws
   join the two.

   [l] are the words of a line of the input. [a] are the values of its answer, with the 0 in front. A cell is two words, its value at place [p] and its reason
   at place [p + 1], and a list of cells is said by the place of its first and the place behind its last. *)
open Bigint
open Word_spec

(* {1 The words of a line} *)

let[@def] rec amount (l : word list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
let[@def] rec word_at (l : word list) (i : t) : word = match l with [] -> Odd | w :: rest -> if i <= 0Z then w else word_at rest (i - 1Z)
let[@def] is_number (l : word list) (i : t) : bool = match word_at l i with Word (Some _) -> true | _ -> false
let[@def] is_mark (l : word list) (i : t) : bool = match word_at l i with Word None -> true | _ -> false
(* 0 where no number stands. *)
let[@def] number_at (l : word list) (i : t) : t = match word_at l i with Word (Some v) -> v | _ -> 0Z
let[@def] outside (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def] bad_argument (l : word list) (i : t) (low : t) (high : t) : bool = not (is_number l i) || outside low (number_at l i) high

(* {1 The values of an answer} *)

let[@def] rec size (a : t option list) : t = match a with [] -> 0Z | _ :: rest -> size rest + 1Z
let[@def] rec out (a : t option list) (i : t) : t option = match a with [] -> None | v :: rest -> if i <= 0Z then v else out rest (i - 1Z)
(* The number [v] stands at place [o]. *)
let[@def] gives (a : t option list) (o : t) (v : t) : bool = match out a o with Some w -> w = v | None -> false
let[@def] is_none (a : t option list) (o : t) : bool = match out a o with Some _ -> false | None -> true
(* A figure at place [o]: its value, or the mark, and then its reason. *)
let[@def] is_figure (a : t option list) (o : t) (reason : t) (v : t) : bool = gives a (o + 1Z) reason && (if reason = 0Z then gives a o v else is_none a o)
(* [r] is the whole number nearest to p / q, a half up: p / q - 1/2 < r <= p / q + 1/2. *)
let[@def] is_nearest (p : t) (q : t) (r : t) : bool = 2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q
(* The same for a figure that is a quotient. *)
let[@def] is_quotient (a : t option list) (o : t) (reason : t) (p : t) (q : t) : bool =
  gives a (o + 1Z) reason && (match out a o with None -> reason <> 0Z | Some r -> reason = 0Z && is_nearest p q r)

(* {1 Cells} *)

let[@def] why (l : word list) (p : t) : t = number_at l (p + 1Z)
(* A cell that may not stand at place [p]: a word that is neither a number nor the mark, a reason that is none of the six, a mark without a reason, a number with
   one, or a number outside its range. *)
let[@def] bad_cell (l : word list) (p : t) (low : t) (high : t) : bool =
  bad_argument l (p + 1Z) 0Z 5Z || (if is_mark l p then why l p = 0Z else why l p <> 0Z || bad_argument l p low high)
let[@def] rec some_bad (l : word list) (p : t) (stop : t) (low : t) (high : t) : bool = p < stop && (bad_cell l p low high || some_bad l (p + 2Z) stop low high)
[@@decreases if p < stop then stop - p else 0Z]
(* The reason of the first missing one, 0 when there is none. *)
let[@def] rec first_why (l : word list) (p : t) (stop : t) : t = if stop <= p then 0Z else if why l p <> 0Z then why l p else first_why l (p + 2Z) stop
[@@decreases if p < stop then stop - p else 0Z]
let[@def] rec known_count (l : word list) (p : t) (stop : t) : t = if stop <= p then 0Z else known_count l (p + 2Z) stop + (if why l p = 0Z then 1Z else 0Z)
[@@decreases if p < stop then stop - p else 0Z]
(* What the known ones add up to. *)
let[@def] rec known_total (l : word list) (p : t) (stop : t) : t = if stop <= p then 0Z else known_total l (p + 2Z) stop + (if why l p = 0Z then number_at l p else 0Z)
[@@decreases if p < stop then stop - p else 0Z]
(* The first reason, or the second when there is no first. *)
let[@def] or_else (r : t) (s : t) : t = if r = 0Z then s else r
let[@def] no_answer_if (b : bool) : t = if b then 5Z else 0Z
(* Why a figure over a list with gaps is missing. [gaps] is 1 when missing ones may be passed over. *)
let[@def] why_list (l : word list) (gaps : t) (p : t) (stop : t) : t =
  if stop <= p then 5Z else if gaps = 1Z && 1Z <= known_count l p stop then 0Z else first_why l p stop

(* {1 Conditions}  By which of the three can be: smaller, equal, larger. The signs are 1 =, 2 not =, 3 >, 4 <, 5 >= and 6 <=. *)

let[@def] satisfies (op : t) (x : t) (y : t) : bool =
  if x < y then op = 2Z || op = 4Z || op = 6Z else if y < x then op = 2Z || op = 3Z || op = 5Z else op = 1Z || op = 5Z || op = 6Z
let[@def] flag (b : bool) : t = if b then 1Z else 0Z

(* {1 What a line gives}  2 alone when it is no question, 11, 12 or 13 alone for Argument, Size and Range, the first of them that holds, and otherwise a 0 and
   the figures. *)

let[@def] alone (a : t option list) (why : t) : bool = size a = 1Z && gives a 0Z why
let[@def] settled (is_question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : t option list) : bool =
  if not is_question then alone a 2Z else if argument then alone a 11Z else if length then alone a 12Z else if range then alone a 13Z else gives a 0Z 0Z && says
(* The number at a place of an answer, 0 for the mark. *)
let[@def] value (a : t option list) (o : t) : t = match out a o with Some v -> v | None -> 0Z
(* A figure whose value is said in some other way: [says] has to hold of it when there is no reason. *)
let[@def] is_figure_that (a : t option list) (o : t) (reason : t) (says : bool) : bool = gives a (o + 1Z) reason && (if reason = 0Z then not (is_none a o) && says else is_none a o)
