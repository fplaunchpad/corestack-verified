(* Section 7 a second time: the mix of landforms. Places: 1 on, 2 limit, 3 n and 4 m, which have to be 5, the shares of the watershed from 5 to 13 and those of
   the tehsil from 15 to 23. The numbers of numbers_spec.ml are taken over from there: lean/Asked.lean says what [verdict] means. *)
open Bigint
open Word_spec
open Plain

let[@def] mix_question (l : word list) : bool =
  5Z <= amount l && is_number l 3Z && is_number l 4Z && 0Z <= number_at l 3Z && 0Z <= number_at l 4Z && amount l = 5Z + 2Z * number_at l 3Z + 2Z * number_at l 4Z
let[@def] mix_argument (l : word list) : bool = bad_argument l 1Z 0Z 1Z || bad_argument l 2Z 0Z 1_000Z
let[@def] mix_size (l : word list) : bool = not (number_at l 3Z = 5Z && number_at l 4Z = 5Z)
let[@def] mix_range (l : word list) : bool = some_bad l 5Z (amount l) 0Z 1_000_000Z

(* {1 Whether the two differ} *)

let[@def] watershed_total (l : word list) : t = known_total l 5Z 15Z
let[@def] tehsil_total (l : word list) : t = known_total l 15Z 25Z
(* What D is compared with, in millionths: the square of the limit for distance, and the limit for divergence. *)
let[@def] threshold (l : word list) : t = if number_at l 1Z = 0Z then number_at l 2Z * number_at l 2Z else number_at l 2Z * 1_000Z
(* The two shares that start at place [p] and 10 places behind it are the same part of their sums. *)
let[@def] same_part (l : word list) (p : t) : bool = number_at l p * tehsil_total l = number_at l (p + 10Z) * watershed_total l
let[@def] same_parts (l : word list) : bool = same_part l 5Z && same_part l 7Z && same_part l 9Z && same_part l 11Z && same_part l 13Z
(* 1 when they differ, 0 when they do not, and 2 when the bounds of the logarithms do not tell. *)
let[@def] differs (l : word list) : t =
  if threshold l = 0Z then flag (not (same_parts l))
  else Numbers_spec.verdict (number_at l 5Z) (number_at l 7Z) (number_at l 9Z) (number_at l 11Z) (number_at l 13Z) (number_at l 15Z) (number_at l 17Z) (number_at l 19Z) (number_at l 21Z) (number_at l 23Z) (threshold l)
let[@def] differ_reason (l : word list) : t = or_else (or_else (first_why l 5Z 25Z) (no_answer_if (watershed_total l = 0Z || tehsil_total l = 0Z))) (if differs l = 2Z then 6Z else 0Z)

(* {1 The two largest}  Landform [x] of the list from place [p] on stands at place p + 2 x - 2. *)

(* Share [r] is in front of share [q]: it is larger, or the same and stands earlier. *)
let[@def] leads_over (l : word list) (r : t) (q : t) : t = if number_at l q < number_at l r || (number_at l r = number_at l q && r < q) then 1Z else 0Z
(* How many of the five are in front of it. *)
let[@def] in_front_of (l : word list) (p : t) (q : t) : t = leads_over l p q + leads_over l (p + 2Z) q + leads_over l (p + 4Z) q + leads_over l (p + 6Z) q + leads_over l (p + 8Z) q
let[@def] is_ranked (l : word list) (p : t) (rank : t) (x : t) : bool = 1Z <= x && x <= 5Z && in_front_of l p (p + 2Z * x - 2Z) = rank
let[@def] equal_count (l : word list) (p : t) (v : t) : t =
  flag (number_at l p = v) + flag (number_at l (p + 2Z) = v) + flag (number_at l (p + 4Z) = v) + flag (number_at l (p + 6Z) = v) + flag (number_at l (p + 8Z) = v)
let[@def] leaders_say (l : word list) (a : t option list) (p : t) (o : t) : bool =
  let r = or_else (first_why l p (p + 10Z)) (no_answer_if (known_total l p (p + 10Z) = 0Z)) in
  is_figure_that a o r (is_ranked l p 0Z (value a o)) && is_figure_that a (o + 2Z) r (is_ranked l p 1Z (value a (o + 2Z)))
  && is_figure a (o + 4Z) r (equal_count l p (number_at l (p + 2Z * value a o - 2Z)))
let[@def] mix_says (l : word list) (a : t option list) : bool = size a = 15Z && is_figure a 1Z (differ_reason l) (differs l) && leaders_say l a 5Z 3Z && leaders_say l a 15Z 9Z
