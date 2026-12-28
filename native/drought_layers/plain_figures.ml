(* The rule a second time, second half: what the numbers of an answer to section 3 or 4 have to be. [l] are the numbers of a line of the input, [a] those of
   the line that is given out for it, with the 0 in front. *)
open Bigint
open Figure_spec
open Plain

(* {1 Section 3}  [3 figure turn times G n], then the members. Group g has the numbers 2 g - 1 and 2 g of the answer: 1 and the figure, or 0 and 0. *)

let[@def] has_value (v : value) : bool = match v with Known _ -> true | Missing -> false
let[@def] worth (v : value) : t = match v with Known a -> a | Missing -> 0Z
let[@def] counts (ratio : bool) (g : t) (m : member) : bool = not (m.group < g || g < m.group) && has_value m.first && (has_value m.second || not ratio)
let[@def] rec tally (ratio : bool) (g : t) (l : member list) : t = match l with [] -> 0Z | m :: rest -> tally ratio g rest + (if counts ratio g m then 1Z else 0Z)
(* What stands above and below the line of the fraction. *)
let[@def] rec above (ratio : bool) (g : t) (l : member list) : t =
  match l with [] -> 0Z | m :: rest -> above ratio g rest + (if counts ratio g m then (if ratio then worth m.first else worth m.first * m.weight) else 0Z)
let[@def] rec below (ratio : bool) (g : t) (l : member list) : t = match l with [] -> 0Z | m :: rest -> below ratio g rest + (if counts ratio g m then (if ratio then worth m.second else m.weight) else 0Z)
(* The weights of the values below [v], and above it. *)
let[@def] rec lighter (g : t) (l : member list) (v : t) : t = match l with [] -> 0Z | m :: rest -> lighter g rest v + (if counts false g m && worth m.first < v then m.weight else 0Z)
let[@def] rec heavier (g : t) (l : member list) (v : t) : t = match l with [] -> 0Z | m :: rest -> heavier g rest v + (if counts false g m && v < worth m.first then m.weight else 0Z)
let[@def] rec occurs (g : t) (l : member list) (v : t) : bool = match l with [] -> false | m :: rest -> occurs g rest v || (counts false g m && worth m.first = v)

(* [x] is n / d in whole numbers: the nearest with a half up, the largest that is at most n / d, or the smallest that is at least n / d. *)
let[@def] turned (turn : t) (n : t) (d : t) (x : t) : bool =
  let v = x * d in if turn = 0Z then 2Z * n - d < 2Z * v && 2Z * v <= 2Z * n + d else if turn = 1Z then v <= n && n < v + d else n <= v && v < n + d
let[@def] figure_says (l : t list) (m : member list) (g : t) (is_there : t) (x : t) : bool =
  let figure = number_at l 1Z in let ratio = figure = 2Z in
  if tally ratio g m = 0Z || (ratio && below true g m <= 0Z) then is_there = 0Z && x = 0Z
  else
    is_there = 1Z
    && (if figure = 3Z then
          (* The values above x have at most half of the weight, and those below it less than half. *)
          occurs g m x && 2Z * heavier g m x <= below false g m && 2Z * lighter g m x < below false g m
        else turned (number_at l 2Z) (number_at l 3Z * above ratio g m) (below ratio g m) x)
let[@def] rec groups_say (l : t list) (m : member list) (a : t list) (g : t) : bool =
  let last = number_at l 4Z in last < g || (figure_says l m g (number_at a (2Z * g - 1Z)) (number_at a (2Z * g)) && groups_say l m a (g + 1Z))
[@@decreases let last = number_at l 4Z in if g <= last then last + 1Z - g else 0Z]
let[@def] figures_answer (l : t list) (a : t list) : bool = amount a = 2Z * number_at l 4Z + 1Z && groups_say l (members_from l (width_of l) 6Z (number_at l 5Z)) a 1Z

(* {1 Section 4}  [4 half kind scale limit a b n], then the values. Value i, from 0, has the numbers from 5 i + 1 on: what is stored, the word, whether it is
   moved, and what is read back: 1 and the number over scale, or 0 and 0. *)

let[@def] bottom (l : t list) : t = if number_at l 2Z = 0Z then -32_767Z else 0Z
let[@def] top (l : t list) : t = if number_at l 2Z = 0Z then 32_767Z else 65_534Z
let[@def] is_odd (v : t) : bool = 2Z * (v / 2Z) < v
(* p / q times scale is below k - 1/2, or just there and goes down. A half goes down when it goes to an even number and [k] is odd. *)
let[@def] rounds_below (l : t list) (p : t) (q : t) (k : t) : bool = let v = 2Z * (p * number_at l 3Z) + q in v < 2Z * (k * q) || (v = 2Z * (k * q) && number_at l 1Z = 0Z && is_odd k)
(* p / q is below the limit a / b, or at most that with the limit 2. *)
let[@def] on_this_side (l : t list) (p : t) (q : t) : bool = let v = number_at l 5Z * q - p * number_at l 6Z in 0Z < v || (v = 0Z && number_at l 4Z = 2Z)
let[@def transparent] differ_ (a : bool) (b : bool) = (a || b) && not (a && b)
let[@def] value_says (l : t list) (is_there : t) (p : t) (q : t) (stored : t) (word : t) (moved : t) (back : t) (again : t) : bool =
  if is_there = 0Z then stored = (if number_at l 2Z = 0Z then -32_768Z else 65_535Z) && word = 0Z && moved = 0Z && back = 0Z && again = 0Z
  else
    (if rounds_below l p q (bottom l) then word = 1Z && stored = bottom l
     else if not (rounds_below l p q (top l + 1Z)) then word = 2Z && stored = top l
     else word = 3Z && not (rounds_below l p q stored) && rounds_below l p q (stored + 1Z))
    && moved = (if number_at l 4Z <> 0Z && differ_ (on_this_side l p q) (on_this_side l stored (number_at l 3Z)) then 1Z else 0Z) && back = 1Z && again = stored
let[@def] rec values_say (l : t list) (a : t list) (i : t) : bool =
  number_at l 7Z <= i
  || (let p = 8Z + 3Z * i in let o = 5Z * i + 1Z in
      value_says l (number_at l p) (number_at l (p + 1Z)) (number_at l (p + 2Z)) (number_at a o) (number_at a (o + 1Z)) (number_at a (o + 2Z)) (number_at a (o + 3Z)) (number_at a (o + 4Z))
      && values_say l a (i + 1Z))
[@@decreases let n = number_at l 7Z in if i < n then n - i else 0Z]
let[@def] stored_answer (l : t list) (a : t list) : bool = amount a = 5Z * number_at l 7Z + 1Z && values_say l a 0Z
