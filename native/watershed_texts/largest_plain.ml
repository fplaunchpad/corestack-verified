(* Section 6 a second time: the largest features. Places: 1 least, 2 top, 3 there, 4 n, and the features from 5 on. Nothing is put in order here: the j-th
   chosen feature is the one that has j - 1 others in front of it. *)
open Bigint
open Word_spec
open Plain

let[@def] largest_question (l : word list) : bool =
  5Z <= amount l && is_number l 3Z && is_number l 4Z && 0Z <= number_at l 4Z && amount l = 5Z + 2Z * number_at l 4Z && (number_at l 3Z = 1Z || (number_at l 3Z = 0Z && number_at l 4Z = 0Z))
let[@def] largest_argument (l : word list) : bool = bad_argument l 1Z 0Z 100_000_000_000_000Z || bad_argument l 2Z 0Z 1_000_000Z
let[@def] largest_size (l : word list) : bool = 1_000_001Z <= number_at l 4Z
let[@def] largest_range (l : word list) : bool = some_bad l 5Z (amount l) 0Z 100_000_000_000_000Z

(* The cell at place [r] is in front of the one at place [q]: its number is larger, or the same and it stands earlier. *)
let[@def] is_ahead (l : word list) (r : t) (q : t) : bool = why l r = 0Z && (number_at l q < number_at l r || (number_at l r = number_at l q && r < q))
(* How many of the cells from place [p] on are in front of the one at place [q]. *)
let[@def] rec ahead (l : word list) (q : t) (p : t) (stop : t) : t = if stop <= p then 0Z else ahead l q (p + 2Z) stop + (if is_ahead l p q then 1Z else 0Z)
[@@decreases if p < stop then stop - p else 0Z]
(* Some cell from place [p] on is known, has the number of the one at place [q], and stands behind it. *)
let[@def] rec same_behind (l : word list) (q : t) (p : t) (stop : t) : bool = p < stop && ((q < p && why l p = 0Z && number_at l p = number_at l q) || same_behind l q (p + 2Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] is_large (l : word list) (p : t) : bool = why l p = 0Z && not (number_at l p < number_at l 1Z)
let[@def] rec large_count (l : word list) (p : t) (stop : t) : t = if stop <= p then 0Z else large_count l (p + 2Z) stop + (if is_large l p then 1Z else 0Z)
[@@decreases if p < stop then stop - p else 0Z]

(* Feature [x] stands at place 3 + 2 x. *)
let[@def] is_chosen (l : word list) (j : t) (x : t) : bool = 1Z <= x && x <= number_at l 4Z && is_large l (3Z + 2Z * x) && ahead l (3Z + 2Z * x) 5Z (amount l) = j - 1Z
(* The values from place 8 + [j] on, up to 8 + [last], are the chosen features. *)
let[@def] rec chosen_say (l : word list) (a : t option list) (j : t) (last : t) : bool =
  last < j || (not (is_none a (8Z + j)) && is_chosen l j (value a (8Z + j)) && chosen_say l a (j + 1Z) last)
[@@decreases if last < j then 0Z else last - j + 1Z]
let[@def] smaller (v : t) (w : t) : t = if v < w then v else w
let[@def] largest_says (l : word list) (a : t option list) : bool =
  let stop = amount l in let all = large_count l 5Z stop in let last = smaller (number_at l 2Z) all in
  if number_at l 3Z = 0Z then size a = 9Z && is_figure a 1Z 1Z 0Z && is_figure a 3Z 1Z 0Z && is_figure a 5Z 1Z 0Z && is_figure a 7Z 1Z 0Z
  else
    size a = 9Z + last && is_figure a 1Z 0Z (number_at l 4Z) && is_figure a 3Z 0Z all && is_figure a 5Z 0Z (number_at l 4Z - known_count l 5Z stop)
    && is_figure a 7Z 0Z (flag (1Z <= last && same_behind l (3Z + 2Z * value a (8Z + last)) 5Z stop)) && chosen_say l a 1Z last
