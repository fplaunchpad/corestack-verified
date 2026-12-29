(* Section 15 a second time: rows of figures. Places: 1 c, 2 how, 3 gaps, 4 scale, 5 crit, 6 R, 7 n, and the cells from 8 on, row by row and entry by entry. *)
open Bigint
open Word_spec
open Plain

(* {1 A row}  It has [n] entries, counted from 1. The first value stands at place [x] and each later one [x_step] places behind the one before. The same for what
   it is weighed with or divided by, which is 1 for all when [y] is below 0. *)

type row = { x : t; x_step : t; y : t; y_step : t; n : t }
let[@def] x_at (r : row) (j : t) : t = r.x + (j - 1Z) * r.x_step
let[@def] y_at (r : row) (j : t) : t = r.y + (j - 1Z) * r.y_step
(* Why entry [j] is not used, 0 when it is. *)
let[@def] lacks (l : word list) (r : row) (j : t) : t = or_else (why l (x_at r j)) (if r.y < 0Z then 0Z else why l (y_at r j))
let[@def] weight (l : word list) (r : row) (j : t) : t = if r.y < 0Z then 1Z else number_at l (y_at r j)
let[@def] worth (l : word list) (r : row) (j : t) : t = number_at l (x_at r j)

(* {1 Sums over the used entries from entry [j] on} *)

let[@def] rec used_from (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else used_from l r (j + 1Z) + (if lacks l r j = 0Z then 1Z else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec lack_from (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else or_else (lacks l r j) (lack_from l r (j + 1Z))
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec products (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else products l r (j + 1Z) + (if lacks l r j = 0Z then worth l r j * weight l r j else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec worths (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else worths l r (j + 1Z) + (if lacks l r j = 0Z then worth l r j else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec weights (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else weights l r (j + 1Z) + (if lacks l r j = 0Z then weight l r j else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
(* Why a figure over the row is missing. [gaps] is 1 when entries may be left out. *)
let[@def] row_why (l : word list) (r : row) (gaps : t) : t = if r.n <= 0Z then 5Z else if gaps = 1Z && 1Z <= used_from l r 1Z then 0Z else lack_from l r 1Z

(* The used entries with a weight above 0, for the mean of x / y. All these y multiplied are a divisor that they share, and x / y is x (shared / y) over it. *)
let[@def] has_quotient (l : word list) (r : row) (j : t) : bool = lacks l r j = 0Z && 1Z <= weight l r j
let[@def] rec quotient_count (l : word list) (r : row) (j : t) : t = if r.n < j then 0Z else quotient_count l r (j + 1Z) + (if has_quotient l r j then 1Z else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec shared (l : word list) (r : row) (j : t) : t = if r.n < j then 1Z else (if has_quotient l r j then weight l r j else 1Z) * shared l r (j + 1Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec quotient_total (l : word list) (r : row) (all : t) (j : t) : t = if r.n < j then 0Z else quotient_total l r all (j + 1Z) + (if has_quotient l r j then worth l r j * (all / weight l r j) else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]

(* {1 Trends}  The level of entry [j] is what the values up to it add up to. [turn] is 1 for the trend of the values and 2 for that of the levels. *)

let[@def] rec level (l : word list) (r : row) (j : t) : t = if j <= 0Z then 0Z else level l r (j - 1Z) + worth l r j
[@@decreases if j <= 0Z then 0Z else j]
let[@def] seen (l : word list) (r : row) (turn : t) (j : t) : t = if turn = 2Z then level l r j else worth l r j
(* How many used entries from [j] on have the value [v]. *)
let[@def] rec sharing (l : word list) (r : row) (turn : t) (v : t) (j : t) : t = if r.n < j then 0Z else sharing l r turn v (j + 1Z) + flag (lacks l r j = 0Z && seen l r turn j = v)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
(* How many used entries from [j] on are above [v], and how many are below it. *)
let[@def] rec higher (l : word list) (r : row) (turn : t) (v : t) (j : t) : t = if r.n < j then 0Z else higher l r turn v (j + 1Z) + flag (lacks l r j = 0Z && v < seen l r turn j)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec lower (l : word list) (r : row) (turn : t) (v : t) (j : t) : t = if r.n < j then 0Z else lower l r turn v (j + 1Z) + flag (lacks l r j = 0Z && seen l r turn j < v)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec rises (l : word list) (r : row) (turn : t) (j : t) : t = if r.n < j then 0Z else rises l r turn (j + 1Z) + (if lacks l r j = 0Z then higher l r turn (seen l r turn j) (j + 1Z) else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] rec falls (l : word list) (r : row) (turn : t) (j : t) : t = if r.n < j then 0Z else falls l r turn (j + 1Z) + (if lacks l r j = 0Z then lower l r turn (seen l r turn j) (j + 1Z) else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
(* What equal values take from the spread. *)
let[@def] tie (t_ : t) : t = (t_ - 1Z) * (2Z * t_ + 5Z)
let[@def] rec tied (l : word list) (r : row) (turn : t) (j : t) : t = if r.n < j then 0Z else tied l r turn (j + 1Z) + (if lacks l r j = 0Z then tie (sharing l r turn (seen l r turn j) 1Z) else 0Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] spread (k : t) : t = k * (k - 1Z) * (2Z * k + 5Z)
(* [d] pairs more go one way than the other, d above 0, and that is more than chance: the square of z, times 10^8, is above [crit]. *)
let[@def] is_clear (d : t) (v : t) (crit : t) : bool = crit * v < 1_800_000_000Z * ((d - 1Z) * (d - 1Z))
let[@def] trend (l : word list) (r : row) (turn : t) (crit : t) : t =
  let up = rises l r turn 1Z in let down = falls l r turn 1Z in let v = spread (used_from l r 1Z) - tied l r turn 1Z in
  if down < up && is_clear (up - down) v crit then 1Z else if up < down && is_clear (down - up) v crit then -1Z else 0Z
let[@def] trend_why (l : word list) (r : row) (turn : t) (gaps : t) : t = or_else (row_why l r (if turn = 2Z then 0Z else gaps)) (no_answer_if (used_from l r 1Z <= 4Z))

(* {1 The most frequent value} *)

(* No used entry from [j] on has a value that more of them have than [v], or as many and that is smaller. *)
let[@def] rec none_before (l : word list) (r : row) (v : t) (j : t) : bool =
  r.n < j || ((lacks l r j <> 0Z || (let w = worth l r j in let mine = sharing l r 1Z v 1Z in let other = sharing l r 1Z w 1Z in other < mine || (other = mine && v <= w))) && none_before l r v (j + 1Z))
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let[@def] is_frequent (l : word list) (r : row) (v : t) : bool = 1Z <= sharing l r 1Z v 1Z && none_before l r v 1Z

(* {1 The figure of a row}  A fraction. [how] is 1 total, 2 mean, 3 ratio, 4 ratios, 5 frequent, 6 trend and 7 level. *)

let[@def] row_top (l : word list) (r : row) (how : t) (crit : t) : t =
  if how <= 2Z then products l r 1Z else if how = 3Z then worths l r 1Z else if how = 4Z then quotient_total l r (shared l r 1Z) 1Z else trend l r (how - 5Z) crit
let[@def] row_under (l : word list) (r : row) (how : t) : t = if how = 2Z || how = 3Z then weights l r 1Z else if how = 4Z then quotient_count l r 1Z * shared l r 1Z else 1Z
let[@def] row_reason (l : word list) (r : row) (how : t) (gaps : t) : t =
  if 6Z <= how then trend_why l r (how - 5Z) gaps
  else or_else (row_why l r gaps) (no_answer_if (if how = 2Z || how = 3Z then weights l r 1Z <= 0Z else how = 4Z && quotient_count l r 1Z = 0Z))
(* A fraction stands at place [o]: its two parts, or two marks, and the reason. *)
let[@def] is_fraction (a : t option list) (o : t) (reason : t) (top : t) (under : t) : bool =
  gives a (o + 2Z) reason && (if reason = 0Z then gives a o top && gives a (o + 1Z) under else is_none a o && is_none a (o + 1Z))
let[@def] row_says (l : word list) (a : t option list) (r : row) (o : t) : bool =
  let how = number_at l 2Z in let reason = row_reason l r how (number_at l 3Z) in let top = if how = 5Z then value a (o + 2Z) else row_top l r how (number_at l 5Z) in let under = row_under l r how in
  is_quotient a o reason (top * number_at l 4Z) under && is_fraction a (o + 2Z) reason top under && (how <> 5Z || reason <> 0Z || is_frequent l r top) && gives a (o + 5Z) (used_from l r 1Z)

(* {1 A question} *)

(* The places from one entry to the next, and row [i], counted from 1. *)
let[@def] entry_step (l : word list) : t = 2Z * number_at l 1Z
let[@def] line_row (l : word list) (i : t) : row =
  let first = 8Z + (i - 1Z) * (number_at l 7Z * entry_step l) in { x = first; x_step = entry_step l; y = (if number_at l 1Z = 2Z then first + 2Z else -1Z); y_step = entry_step l; n = number_at l 7Z }
let[@def] rec rows_say (l : word list) (a : t option list) (i : t) : bool = number_at l 6Z < i || (row_says l a (line_row l i) (6Z * i - 5Z) && rows_say l a (i + 1Z))
[@@decreases if number_at l 6Z < i then 0Z else number_at l 6Z - i + 1Z]

let[@def] rows_question (l : word list) : bool =
  8Z <= amount l && is_number l 1Z && is_number l 6Z && is_number l 7Z && (number_at l 1Z = 1Z || number_at l 1Z = 2Z) && 0Z <= number_at l 6Z && 0Z <= number_at l 7Z
  && amount l = 8Z + 2Z * (number_at l 1Z * number_at l 7Z * number_at l 6Z)
(* A weight that is below 0. The first stands at place 10. *)
let[@def] rec some_negative (l : word list) (p : t) (stop : t) : bool = p < stop && (number_at l p < 0Z || some_negative l (p + 4Z) stop)
[@@decreases if p < stop then stop - p else 0Z]
let[@def] rows_argument (l : word list) : bool =
  bad_argument l 2Z 1Z (if number_at l 1Z = 2Z then 4Z else 7Z) || bad_argument l 3Z 0Z 1Z || bad_argument l 4Z 1Z 1_000_000Z || bad_argument l 5Z 0Z 1_000_000_000Z
  || (number_at l 1Z = 2Z && some_negative l 10Z (amount l))
let[@def] rows_size (l : word list) : bool =
  outside 1Z (number_at l 6Z) 1_000_000Z || 1_000_001Z <= number_at l 7Z || (number_at l 2Z = 4Z && 101Z <= number_at l 7Z) || (5Z <= number_at l 2Z && 1_001Z <= number_at l 7Z)
let[@def] rows_range (l : word list) : bool = some_bad l 8Z (amount l) (-100_000_000_000_000Z) 100_000_000_000_000Z
let[@def] rows_says (l : word list) (a : t option list) : bool = size a = 1Z + 6Z * number_at l 6Z && rows_say l a 1Z
