(* Section 5 a second time: the figures of a watershed, its patterns, and those of the tehsil, by the places of a line. *)
open Bigint
open Word_spec
open Plain
open Rows_plain
open Names_plain
open Grid_plain
open Pattern_plain
open Lines_plain

(* {1 Rows} *)

(* The first cell of watershed [w] in column [c]. *)
let[@def] row_place (l : word list) (c : t) (w : t) : t = column_at l c + 1Z + 2Z * (years_in l c * (w - 1Z))
(* The cells of one column, and those of one with those of another. *)
let[@def] alone_ (l : word list) (c : t) (w : t) : row = { x = row_place l c w; x_step = 2Z; y = -1Z; y_step = 0Z; n = years_in l c }
let[@def] against (l : word list) (c : t) (d : t) (w : t) : row = { x = row_place l c w; x_step = 2Z; y = row_place l d w; y_step = 2Z; n = years_in l c }

(* {1 Sums over the columns of a figure}  Their numbers stand from place [i] up to [stop]. *)

let[@def] rec known_in (l : word list) (w : t) (i : t) (stop : t) : t = if stop <= i then 0Z else known_in l w (i + 1Z) stop + used_from l (alone_ l (number_at l i) w) 1Z
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec sum_in (l : word list) (w : t) (i : t) (stop : t) : t = if stop <= i then 0Z else sum_in l w (i + 1Z) stop + worths l (alone_ l (number_at l i) w) 1Z
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec lack_in (l : word list) (w : t) (i : t) (stop : t) : t = if stop <= i then 0Z else or_else (lack_from l (alone_ l (number_at l i) w) 1Z) (lack_in l w (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* Year [j] over these columns: what its cells add up to, and why one of them is missing. *)
let[@def] rec year_sum (l : word list) (w : t) (j : t) (i : t) (stop : t) : t = if stop <= i then 0Z else year_sum l w j (i + 1Z) stop + number_at l (row_place l (number_at l i) w + 2Z * (j - 1Z))
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec year_lack (l : word list) (w : t) (j : t) (i : t) (stop : t) : t = if stop <= i then 0Z else or_else (why l (row_place l (number_at l i) w + 2Z * (j - 1Z))) (year_lack l w j (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* Of the years from [j] on: how many are known, how many of these reach the limit, and why the first of the others is not known. *)
let[@def] rec years_known (l : word list) (w : t) (i : t) (stop : t) (j : t) (last : t) : t = if last < j then 0Z else years_known l w i stop (j + 1Z) last + flag (year_lack l w j i stop = 0Z)
[@@decreases if last < j then 0Z else last - j + 1Z]
let[@def] rec years_reaching (l : word list) (w : t) (limit : t) (i : t) (stop : t) (j : t) (last : t) : t =
  if last < j then 0Z else years_reaching l w limit i stop (j + 1Z) last + flag (year_lack l w j i stop = 0Z && limit <= year_sum l w j i stop)
[@@decreases if last < j then 0Z else last - j + 1Z]
let[@def] rec years_lack (l : word list) (w : t) (i : t) (stop : t) (j : t) (last : t) : t = if last < j then 0Z else or_else (year_lack l w j i stop) (years_lack l w i stop (j + 1Z) last)
[@@decreases if last < j then 0Z else last - j + 1Z]

(* {1 A figure of one number}  It stands at place [p]: why it is missing, and else its two parts. *)

let[@def] code_why (l : word list) (table : t) (p : t) : t = let r = code_reason l table p in if r = 0Z && table = 1Z && number_at l 4Z = 1Z && code_at l table p = 4Z then 4Z else r
let[@def] skipping (gaps : t) (known : t) (first : t) : t = if gaps = 1Z && 1Z <= known then 0Z else first
let[@def] number_why (l : word list) (w : t) (p : t) : t =
  let kind = number_at l p in let gaps = number_at l (p + 1Z) in let i = p + 4Z in let stop = wanted_end l p in let c = number_at l i in let r = alone_ l c w in
  if kind = 1Z then row_why l r gaps
  else if kind = 2Z then trend_why l r 1Z gaps
  else if kind = 3Z then (let r = against l c (number_at l (p + 5Z)) w in or_else (row_why l r gaps) (no_answer_if (quotient_count l r 1Z = 0Z)))
  else if kind = 4Z then skipping gaps (known_in l w i stop) (lack_in l w i stop)
  else if kind = 5Z then skipping gaps (years_known l w i stop 1Z (years_in l c)) (years_lack l w i stop 1Z (years_in l c))
  else if kind = 6Z then (let r = why l (row_place l c w) in if r = 0Z || (2Z <= r && r <= 4Z) then 0Z else r)
  else code_why l (number_at l (p + 2Z)) (name_place l c w)
let[@def] number_top (l : word list) (w : t) (p : t) : t =
  let kind = number_at l p in let i = p + 4Z in let stop = wanted_end l p in let c = number_at l i in let r = alone_ l c w in
  if kind = 1Z then worths l r 1Z
  else if kind = 2Z then trend l r 1Z (number_at l 5Z)
  else if kind = 3Z then (let r = against l c (number_at l (p + 5Z)) w in quotient_total l r (shared l r 1Z) 1Z)
  else if kind = 4Z then sum_in l w i stop
  else if kind = 5Z then years_reaching l w (number_at l (p + 2Z)) i stop 1Z (years_in l c)
  else if kind = 6Z then flag (why l (row_place l c w) <> 2Z)
  else code_at l (number_at l (p + 2Z)) (name_place l c w)
let[@def] number_under (l : word list) (w : t) (p : t) : t =
  let kind = number_at l p in let c = number_at l (p + 4Z) in
  if kind = 1Z then used_from l (alone_ l c w) 1Z else if kind = 3Z then (let r = against l c (number_at l (p + 5Z)) w in quotient_count l r 1Z * shared l r 1Z) else 1Z

(* {1 The villages of a watershed, and their amounts} *)

(* The place of the first of [n] lines from place [p] on that has the key, and -1 when none has. *)
let[@def] rec list_home (l : word list) (k : t) (p : t) (n : t) : t = if n <= 0Z then -1Z else if number_at l p = k then p else list_home l k (list_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] alike (l : word list) (p : t) (q : t) : bool = if is_mark l p then is_mark l q else if is_number l p then is_number l q && number_at l p = number_at l q else not (is_mark l q) && not (is_number l q)
let[@def] rec all_alike (l : word list) (p : t) (q : t) (n : t) : bool = n <= 0Z || (alike l p q && all_alike l (p + 1Z) (q + 1Z) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
(* The lines at the places [p] and [q] have the same list. *)
let[@def] same_lists (l : word list) (p : t) (q : t) : bool = alike l (p + 1Z) (q + 1Z) && all_alike l (p + 2Z) (q + 2Z) (number_at l (p + 1Z))
let[@def] rec other_list (l : word list) (k : t) (q : t) (p : t) (n : t) : bool = 1Z <= n && ((number_at l p = k && not (same_lists l q p)) || other_list l k q (list_end l p) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] home_of (l : word list) (w : t) : t = list_home l w (lists_at l + 2Z) (how_many_lists l)
let[@def] list_why (l : word list) (w : t) : t =
  let q = home_of l w in
  if number_at l (lists_at l) = 0Z then 1Z else if q < 0Z then 2Z else if other_list l w q (lists_at l + 2Z) (how_many_lists l) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z
let[@def] rec value_home (l : word list) (k : t) (p : t) (n : t) : t = if n <= 0Z then -1Z else if number_at l p = k then p else value_home l k (p + 2Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec other_value (l : word list) (k : t) (q : t) (p : t) (n : t) : bool = 1Z <= n && ((number_at l p = k && not (alike l (q + 1Z) (p + 1Z))) || other_value l k q (p + 2Z) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
(* The amount of village [k] in the layer at place [p]: why it is missing, and else the amount. *)
let[@def] amount_place (l : word list) (p : t) (k : t) : t = value_home l k (p + 2Z) (number_at l (p + 1Z)) + 1Z
let[@def] amount_why (l : word list) (p : t) (k : t) : t =
  let q = value_home l k (p + 2Z) (number_at l (p + 1Z)) in
  if number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z

(* {1 A condition}  Its four words stand at place [c]. *)

let[@def] fulfils (l : word list) (c : t) (top : t) (under : t) : bool = satisfies (number_at l (c + 1Z)) (top * number_at l (c + 3Z)) (number_at l (c + 2Z) * under)
(* A village among the entries from place [i] up to [stop] fulfils it. An entry below 1 is no village, and one that comes twice does no harm. *)
let[@def] rec one_fulfils (l : word list) (c : t) (p : t) (i : t) (stop : t) : bool =
  i < stop && ((1Z <= number_at l i && amount_why l p (number_at l i) = 0Z && fulfils l c (number_at l (amount_place l p (number_at l i))) 1Z) || one_fulfils l c p (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec first_silent (l : word list) (p : t) (i : t) (stop : t) : t =
  if stop <= i then 0Z else or_else (if 1Z <= number_at l i then amount_why l p (number_at l i) else 0Z) (first_silent l p (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] asks (l : word list) (c : t) : t = wanted_at l (number_at l c)
let[@def] is_fulfilled (l : word list) (w : t) (c : t) : bool =
  let p = asks l c in
  if number_at l p = 8Z then (let q = home_of l w in list_why l w = 0Z && one_fulfils l c (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q))
  else number_why l w p = 0Z && fulfils l c (number_top l w p) (number_under l w p)
(* Why it is unknown, 0 when it holds or fails. *)
let[@def] unknown_why (l : word list) (w : t) (c : t) : t =
  let p = asks l c in
  if number_at l 3Z = 1Z || is_fulfilled l w c then 0Z
  else if number_at l p = 8Z then (let q = home_of l w in or_else (list_why l w) (first_silent l (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q)))
  else number_why l w p

(* {1 A pattern}  Its conditions stand from place [c] up to [stop]. *)

let[@def] rec fulfilled (l : word list) (w : t) (c : t) (stop : t) : t = if stop <= c then 0Z else fulfilled l w (c + 4Z) stop + flag (is_fulfilled l w c)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] rec one_fails (l : word list) (w : t) (c : t) (stop : t) : bool = c < stop && ((not (is_fulfilled l w c) && unknown_why l w c = 0Z) || one_fails l w (c + 4Z) stop)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] rec first_unclear (l : word list) (w : t) (c : t) (stop : t) : t = if stop <= c then 0Z else or_else (unknown_why l w c) (first_unclear l w (c + 4Z) stop)
[@@decreases if c < stop then stop - c else 0Z]
let[@def] fails_in (l : word list) (w : t) (p : t) : bool = one_fails l w (p + 2Z) (pattern_end l p)
let[@def] unclear_in (l : word list) (w : t) (p : t) : t = if fails_in l w p then 0Z else first_unclear l w (p + 2Z) (pattern_end l p)
let[@def] holds_at (l : word list) (w : t) (p : t) : bool = not (fails_in l w p) && unclear_in l w p = 0Z

(* {1 The answer}  Of [n] patterns from place [p] on. *)

let[@def] rec intensity (l : word list) (w : t) (p : t) (n : t) : t = if n <= 0Z then 0Z else flag (number_at l p = 1Z && holds_at l w p) + intensity l w (pattern_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec unclear (l : word list) (w : t) (p : t) (n : t) : t = if n <= 0Z then 0Z else flag (number_at l p = 1Z && unclear_in l w p <> 0Z) + unclear l w (pattern_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec pattern_items (l : word list) (w : t) (p : t) (n : t) (rest : item list) : item list =
  if n <= 0Z then rest else Figure (unclear_in l w p, flag (holds_at l w p), 1Z) :: Number (fulfilled l w (p + 2Z) (pattern_end l p)) :: pattern_items l w (pattern_end l p) (n - 1Z) rest
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec watershed_items (l : word list) (w : t) (rest : item list) : item list =
  if number_at l 2Z < w then rest
  else
    let p = patterns_at l in let n = number_at l 10Z in
    pattern_items l w p n (Number (intensity l w p n) :: Number (unclear l w p n) :: watershed_items l (w + 1Z) rest)
[@@decreases if number_at l 2Z < w then 0Z else number_at l 2Z - w + 1Z]
(* In how many watersheds from [w] on the pattern at place [p] holds, and in how many it is unknown. *)
let[@def] rec places_held (l : word list) (p : t) (w : t) : t = if number_at l 2Z < w then 0Z else places_held l p (w + 1Z) + flag (holds_at l w p)
[@@decreases if number_at l 2Z < w then 0Z else number_at l 2Z - w + 1Z]
let[@def] rec places_unclear (l : word list) (p : t) (w : t) : t = if number_at l 2Z < w then 0Z else places_unclear l p (w + 1Z) + flag (unclear_in l w p <> 0Z)
[@@decreases if number_at l 2Z < w then 0Z else number_at l 2Z - w + 1Z]
let[@def] rec held_somewhere (l : word list) (p : t) (w : t) : bool = w <= number_at l 2Z && (holds_at l w p || held_somewhere l p (w + 1Z))
[@@decreases if number_at l 2Z < w then 0Z else number_at l 2Z - w + 1Z]
let[@def] rec tehsil_items (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then [] else Number (places_held l p 1Z) :: Number (places_unclear l p 1Z) :: Number (flag (held_somewhere l p 1Z)) :: tehsil_items l (pattern_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] engine_items (l : word list) : item list = watershed_items l 1Z (tehsil_items l (patterns_at l) (number_at l 10Z))
let[@def] engine_says (l : word list) (a : t option list) : bool = shows a 1Z (engine_items l)
