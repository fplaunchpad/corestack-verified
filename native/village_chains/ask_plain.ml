(* The second statement of what the four questions share, about the numbers of a line and their places, as in plain.ml of native/village_texts. Nothing of the
   definition is used in the files that end with _plain. [l] are the words of the line, [a] the numbers of its answer, and [o] is a place of the answer. *)
open Bigint
open Plain

(* {1 Cells}  A cell stands at the places [i] and [i + 1]: its value, and its reason. *)

let[@def] is_wrong_cell (l : t option list) (i : t) (low : t) (high : t) : bool =
  let r = number_at l (i + 1Z) in if r = 0Z then outside low (number_at l i) high else outside 1Z r 5Z || number_at l i <> gone ()
let[@def] rec some_wrong_cell (l : t option list) (i : t) (stop : t) (low : t) (high : t) : bool = i < stop && (is_wrong_cell l i low high || some_wrong_cell l (i + 2Z) stop low high)
[@@decreases if i < stop then stop - i else 0Z]
(* Why the cell is not known. With [absent] = 1 one without a line is known, and adds nothing. *)
let[@def] lack (l : t option list) (i : t) (absent : t) : t = let r = number_at l (i + 1Z) in if absent = 1Z && r = 2Z then 0Z else r
let[@def] worth (l : t option list) (i : t) : t = if number_at l (i + 1Z) = 0Z then number_at l i else 0Z
(* The cells from place [i] up to and without [stop]: how many are known, their sum, and why the first other one is not known. *)
let[@def] rec known_cells (l : t option list) (i : t) (stop : t) (absent : t) : t = if stop <= i then 0Z else known_cells l (i + 2Z) stop absent + Plain_answers.yes (lack l i absent = 0Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec worth_cells (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else worth_cells l (i + 2Z) stop + worth l i
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec first_lack (l : t option list) (i : t) (stop : t) (absent : t) : t = if stop <= i then 0Z else if lack l i absent = 0Z then first_lack l (i + 2Z) stop absent else lack l i absent
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Lines} *)

(* Of [m] lines from place [p] on some has a word that is no whole number. *)
let[@def] rec some_odd_line (l : t option list) (p : t) (g : t) (h : t) (m : t) : bool = 0Z < m && (let next = behind_line l p g h in some_odd l p next || some_odd_line l next g h (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]

(* {1 What is right}  2 alone when the line is no question; 11, 12 or 13 alone when an argument, a size or a range is wrong, the first of them; and else a 0 and
   the numbers of the answer. *)

let[@def] alone (a : t list) (why : t) : bool = size a = 1Z && out a 0Z = why
let[@def] settled (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) (a : t list) : bool =
  if not question then alone a 2Z else if argument then alone a 11Z else if length then alone a 12Z else if range then alone a 13Z else out a 0Z = 0Z && says
