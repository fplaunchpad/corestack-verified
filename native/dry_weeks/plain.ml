(* The rule a second time, about the numbers of a line and the numbers of its answer. Nothing of the definition is used here, not its
   types either: which number is what is said by its place alone. Number 0 is the first of a line. The laws join the two.

   [l] are the numbers of a line of the input, [a] those of the line that is given out for it, with the 0 in front. Limits are given as the
   lowest and the highest whole number that are within. *)
open Bigint

(* {1 The numbers of a list} *)

let[@def] rec amount (l : t list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
(* 0 behind the end. *)
let[@def] rec number_at (l : t list) (i : t) : t = match l with [] -> 0Z | v :: rest -> if i <= 0Z then v else number_at rest (i - 1Z)
let[@def transparent] agree (a : bool) (b : bool) = if a then b else not b
let[@def transparent] within (low : t) (v : t) (high : t) = low <= v && v <= high
(* Some number from place [i] up to and without [stop] is none of [low] to [high]. *)
let[@def] rec some_outside (l : t list) (i : t) (stop : t) (low : t) (high : t) : bool =
  i < stop && (number_at l i < low || high < number_at l i || some_outside l (i + 1Z) stop low high)
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Which lines are a question} *)

let[@def] is_question (l : t list) : bool =
  let n = amount l in let kind = number_at l 0Z in
  (kind = 1Z && 5Z <= n && within 0Z (number_at l 3Z) 1Z && n = number_at l 4Z + 5Z)
  || (kind = 2Z && 5Z <= n && within 1Z (number_at l 1Z) 3Z && within 0Z (number_at l 2Z) 1Z && within 0Z (number_at l 3Z) 1Z && n = number_at l 4Z + 5Z)
  || (kind = 3Z && 2Z <= n && n = number_at l 1Z + 2Z)
  || (kind = 4Z && ((n = 2Z && number_at l 1Z = 0Z) || (n = 4Z && number_at l 1Z = 1Z)))
  || (kind = 5Z && 8Z <= n && n = 5Z * number_at l 7Z + 8Z)
  || (kind = 6Z && n = 8Z)

(* {1 Why a question is refused}  Each reason alone. *)

let[@def] odd_onset (v : t) : bool = v < -1Z || within 0Z v 18Z || 44Z <= v
(* Number [j] of the window that starts in week [s] stands at this place: 0 dry, 1 scanty, 2 SPI, 3 VCI, 4 MAI. *)
let[@def] place (s : t) (j : t) : t = 8Z + 5Z * (s - 19Z) + j
let[@def] of_window (l : t list) (s : t) (j : t) : t = number_at l (place s j)
let[@def] rec some_odd_flag (l : t list) (s : t) : bool =
  s <= 40Z && (not (within 0Z (of_window l s 0Z) 1Z) || not (within 0Z (of_window l s 1Z) 1Z) || some_odd_flag l (s + 1Z))
[@@decreases if s <= 40Z then 41Z - s else 0Z]
let[@def] rec some_odd_value (l : t list) (s : t) : bool =
  s <= 40Z
  && ((of_window l s 2Z <> -1_000_000Z && (of_window l s 2Z < -100_000Z || 100_000Z < of_window l s 2Z))
    || of_window l s 3Z <= -2Z || 10_001Z <= of_window l s 3Z || of_window l s 4Z <= -2Z || 100_001Z <= of_window l s 4Z || some_odd_value l (s + 1Z))
[@@decreases if s <= 40Z then 41Z - s else 0Z]
let[@def] odd_area (v : t) : bool = v <= -2Z || 100_000_000_000_000_001Z <= v

let[@def] wrong (l : t list) (why : t) : bool =
  let v (i : t) = number_at l i in
  if why = 10Z then v 4Z < 25Z || 25Z < v 4Z || some_outside l 5Z (amount l) 0Z 3Z
  else if why = 11Z then odd_onset (v 1Z)
  else if why = 12Z then not (within 0Z (v 2Z) 1Z)
  else if why = 20Z then v 4Z <= 0Z || 61Z <= v 4Z
  else if why = 30Z then v 1Z <= 0Z || 61Z <= v 1Z
  else if why = 31Z then some_outside l 2Z (amount l) 0Z 1Z
  else if why = 40Z then v 1Z = 1Z && v 3Z <= 0Z
  else if why = 50Z then v 7Z < 22Z || 22Z < v 7Z
  else if why = 51Z then odd_onset (v 1Z)
  else if why = 52Z then not (within 0Z (v 2Z) 1Z) || some_odd_flag l 19Z
  else if why = 53Z then odd_area (v 3Z) || odd_area (v 4Z) || some_odd_value l 19Z
  else if why = 54Z then v 5Z <= -1Z || 26Z <= v 5Z
  else if why = 55Z then v 6Z <= 0Z || 23Z <= v 6Z
  else if why = 60Z then v 1Z <= 0Z || 4Z <= v 1Z
  else if why = 61Z then not (within 0Z (v 2Z) 1Z && within 0Z (v 3Z) 1Z && within 0Z (v 4Z) 1Z) || v 2Z + v 3Z + v 4Z = 0Z
  else if why = 62Z then not (within 0Z (v 5Z) 2Z && within 0Z (v 6Z) 2Z && within 0Z (v 7Z) 2Z)
  else false

(* The reasons of question [kind] are numbered from ten times [kind] on, in the order of the rule. *)
let[@def] last_reason (kind : t) : t =
  if kind = 1Z then 12Z else if kind = 2Z then 20Z else if kind = 3Z then 31Z else if kind = 4Z then 40Z else if kind = 5Z then 55Z else 62Z
(* None of the reasons [from] to [last] holds. *)
let[@def] rec none_holds (l : t list) (from : t) (last : t) : bool = last < from || (not (wrong l from) && none_holds l (from + 1Z) last)
[@@decreases if from <= last then last + 1Z - from else 0Z]
let[@def] is_refused (l : t list) (why : t) : bool =
  let kind = number_at l 0Z in within (10Z * kind) why (last_reason kind) && wrong l why && none_holds l (10Z * kind) (why - 1Z)
let[@def] is_accepted (l : t list) : bool = let kind = number_at l 0Z in none_holds l (10Z * kind) (last_reason kind)

(* {1 The weeks of each class}  [1 onset crop empty 25 labels]. The label of week w stands at place w - 14. *)

(* From week [w] to 43: how many labels are [k], how many are above [k] - 1, and what these add up to. *)
let[@def] rec weeks_equal (l : t list) (k : t) (w : t) : t = if 43Z < w then 0Z else (if number_at l (w - 14Z) = k then 1Z else 0Z) + weeks_equal l k (w + 1Z)
[@@decreases if w <= 43Z then 44Z - w else 0Z]
let[@def] rec weeks_reaching (l : t list) (k : t) (w : t) : t = if 43Z < w then 0Z else (if number_at l (w - 14Z) < k then 0Z else 1Z) + weeks_reaching l k (w + 1Z)
[@@decreases if w <= 43Z then 44Z - w else 0Z]
let[@def] rec labels_added (l : t list) (k : t) (w : t) : t = if 43Z < w then 0Z else (if number_at l (w - 14Z) < k then 0Z else number_at l (w - 14Z)) + labels_added l k (w + 1Z)
[@@decreases if w <= 43Z then 44Z - w else 0Z]

(* [m] is the nearest whole number to 1000 [added] / [n], a half up: 1000 added / n - 1/2 < m <= 1000 added / n + 1/2. *)
let[@def] mean_says (empty : t) (n : t) (added : t) (m : t) : bool =
  if n = 0Z then (if empty = 0Z then m = -1Z else m = 0Z) else 2000Z * added - n < 2Z * (m * n) && 2Z * (m * n) <= 2000Z * added + n
let[@def] class_says (l : t list) (a : t list) (k : t) : bool =
  let onset = number_at l 1Z in
  number_at a (2Z + k) = weeks_equal l k onset && number_at a (6Z + k) = weeks_reaching l k onset
  && mean_says (number_at l 3Z) (weeks_reaching l k onset) (labels_added l k onset) (number_at a (10Z + k))
let[@def] weeks_answer (l : t list) (a : t list) : bool =
  let onset = number_at l 1Z in
  if onset < 0Z then amount a = 1Z
  else
    number_at a 1Z + onset = 44Z
    && (if number_at l 2Z = 0Z then amount a = 2Z else amount a = 14Z && class_says l a 0Z && class_says l a 1Z && class_says l a 2Z && class_says l a 3Z)

(* {1 The most frequent class}  [2 index limits empty n values], the values from place 5 on. *)

(* The lowest and the highest value of class [k]. *)
type range = { low : t; high : t }
let[@def] range_of (index : t) (limits : t) (k : t) : range =
  if index = 1Z then
    (if limits = 0Z then (if k = 1Z then { low = 6_001Z; high = 10_000Z } else if k = 2Z then { low = 4_001Z; high = 6_000Z } else { low = 0Z; high = 4_000Z })
     else (if k = 1Z then { low = 6_000Z; high = 10_000Z } else if k = 2Z then { low = 4_000Z; high = 5_999Z } else { low = 0Z; high = 3_999Z }))
  else if index = 2Z then
    (if limits = 0Z then (if k = 1Z then { low = 5_001Z; high = 10_000Z } else if k = 2Z then { low = 2_501Z; high = 5_000Z } else { low = 0Z; high = 2_500Z })
     else (if k = 1Z then { low = 7_501Z; high = 100_000Z } else if k = 2Z then { low = 5_001Z; high = 7_500Z } else { low = 0Z; high = 5_000Z }))
  else if k = 1Z then { low = 2_001Z; high = 100_000Z } else if k = 2Z then { low = 1_501Z; high = 2_000Z } else if k = 3Z then { low = 1_001Z; high = 1_500Z } else if k = 4Z then { low = 1Z; high = 1_000Z }
  else if k = 5Z then { low = -999Z; high = 0Z } else if k = 6Z then { low = -1_499Z; high = -1_000Z } else if k = 7Z then { low = -1_999Z; high = -1_500Z } else { low = -100_000Z; high = -2_000Z }
let[@def] rec values_within (l : t list) (i : t) (stop : t) (r : range) : t = if stop <= i then 0Z else values_within l (i + 1Z) stop r + (if within r.low (number_at l i) r.high then 1Z else 0Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] votes (l : t list) (k : t) : t = values_within l 5Z (amount l) (range_of (number_at l 1Z) (number_at l 2Z) k)
(* Every class from 1 to [k] has fewer than [n] values, or as many and stands before [c]; or it is [c]. *)
let[@def] rec none_better (l : t list) (c : t) (n : t) (k : t) : bool =
  k < 1Z || ((k = c || votes l k < n || (votes l k = n && k < c)) && none_better l c n (k - 1Z))
[@@decreases if 1Z <= k then k else 0Z]
let[@def] rec no_votes (l : t list) (k : t) : bool = k < 1Z || (votes l k = 0Z && no_votes l (k - 1Z))
[@@decreases if 1Z <= k then k else 0Z]
let[@def] index_answer (l : t list) (a : t list) : bool =
  let last = if number_at l 1Z = 3Z then 8Z else 3Z in
  let c = number_at a 1Z in let n = number_at a 2Z in
  amount a = 3Z
  && (if no_votes l last then n = 0Z && c = (if number_at l 3Z = 0Z then 0Z else last)
      else within 1Z c last && 1Z <= n && n = votes l c && none_better l c n last)

(* {1 Windows with a mark, and the class of the area sown}  [3 n marks] and [4 0] or [4 1 p q]. *)

(* The marks are 0 or 1, so their sum is how many are 1. *)
let[@def] rec added_up (l : t list) (i : t) (stop : t) : t = if stop <= i then 0Z else number_at l i + added_up l (i + 1Z) stop
[@@decreases if i < stop then stop - i else 0Z]
let[@def] marks_answer (l : t list) (a : t list) : bool = amount a = 2Z && number_at a 1Z = added_up l 2Z (amount l)
(* In tenths of a percent of the usual area, times q. *)
let[@def] area_answer (l : t list) (a : t list) : bool =
  let c = number_at a 1Z in let tenths = 10Z * number_at l 2Z in let q = number_at l 3Z in
  amount a = 2Z && within 1Z c 3Z
  && (if number_at l 1Z = 0Z then c = 1Z else agree (c <= 2Z) (333Z * q < tenths) && agree (c <= 1Z) (500Z * q < tenths))

(* {1 What explains the drought windows}  [5 onset crop sown usual least top 22 windows], five numbers for each window. *)

(* {2 A window that starts in week [s]} *)

let[@def] rain_is_low (l : t list) (s : t) : t = if within (-100_000Z) (of_window l s 2Z) (-1_501Z) then 1Z else 0Z
let[@def] green (l : t list) (s : t) : t = let v = of_window l s 3Z in if within 0Z v 3_999Z then 2Z else if within 4_000Z v 5_999Z then 1Z else 0Z
let[@def] moist (l : t list) (s : t) : t = let v = of_window l s 4Z in if within 0Z v 5_000Z then 2Z else if within 5_001Z v 7_500Z then 1Z else 0Z
(* At most 75 hundredths of the usual area, or fewer than 85. *)
let[@def] sowing (l : t list) : t =
  let sown = number_at l 3Z in let usual = number_at l 4Z in
  if sown < 0Z || usual < 1Z then 0Z else if 75Z * usual < 100Z * sown then (if 85Z * usual <= 100Z * sown then 0Z else 1Z) else 2Z
let[@def] is_counted (l : t list) (s : t) : bool =
  within 19Z s 40Z && not (s < number_at l 1Z) && 1Z <= of_window l s 0Z + of_window l s 1Z + rain_is_low l s
(* Three levels of which none is 0 and at most one is 1 add up to 5 or 6. *)
let[@def] grade (l : t list) (s : t) : t =
  let v = green l s in let m = moist l s in let a = sowing l in
  if 1Z <= v && 1Z <= m && 1Z <= a && 5Z <= v + m + a then 3Z else if (1Z <= v && 1Z <= m) || (1Z <= v && 1Z <= a) || (1Z <= m && 1Z <= a) then 2Z else 1Z

(* {2 Weeks} *)

(* The window counts and has at least class [g]. *)
let[@def] hits (l : t list) (g : t) (s : t) : bool = is_counted l s && g <= grade l s
(* One of the four windows with week [w] in them does. *)
let[@def] is_hit (l : t list) (g : t) (w : t) : bool = hits l g w || hits l g (w - 1Z) || hits l g (w - 2Z) || hits l g (w - 3Z)
let[@def] label_says (l : t list) (w : t) (v : t) : bool = within 0Z v 3Z && agree (1Z <= v) (is_hit l 1Z w) && agree (2Z <= v) (is_hit l 2Z w) && agree (3Z <= v) (is_hit l 3Z w)
let[@def] rec labels_say (l : t list) (a : t list) (w : t) : bool = 43Z < w || (label_says l w (number_at a (w - 16Z)) && labels_say l a (w + 1Z))
[@@decreases if w <= 43Z then 44Z - w else 0Z]
let[@def] rec weeks_hit (l : t list) (w : t) : t = if 43Z < w then 0Z else weeks_hit l (w + 1Z) + (if is_hit l 2Z w then 1Z else 0Z)
[@@decreases if w <= 43Z then 44Z - w else 0Z]

(* {2 Causes}  Class, dry, scanty, SPI, VCI, MAI, area sown. *)

type traits = { t_class : t; t_dry : t; t_scanty : t; t_low : t; t_vci : t; t_mai : t; t_sown : t }
let[@def] alike (x : traits) (y : traits) : bool =
  not (x.t_class <> y.t_class || x.t_dry <> y.t_dry || x.t_scanty <> y.t_scanty || x.t_low <> y.t_low || x.t_vci <> y.t_vci || x.t_mai <> y.t_mai || x.t_sown <> y.t_sown)
let[@def] traits_of_window (l : t list) (s : t) : traits =
  { t_class = grade l s; t_dry = of_window l s 0Z; t_scanty = of_window l s 1Z; t_low = rain_is_low l s; t_vci = green l s; t_mai = moist l s; t_sown = sowing l }
(* Seven numbers of the answer from place [p] on. *)
let[@def] traits_at (a : t list) (p : t) : traits =
  let v (j : t) = number_at a (p + j) in { t_class = v 0Z; t_dry = v 1Z; t_scanty = v 2Z; t_low = v 3Z; t_vci = v 4Z; t_mai = v 5Z; t_sown = v 6Z }

(* The window belongs to the list: the first is of the windows of class 2 and 3, the second of those of class 1. *)
let[@def] belongs (l : t list) (is_second : bool) (s : t) : bool = is_counted l s && (if is_second then grade l s <= 1Z else not (grade l s <= 1Z))
(* From week [s] on: how many windows are in the list, and how many of them have the traits. *)
let[@def] rec windows_listed (l : t list) (is_second : bool) (s : t) : t = if 40Z < s then 0Z else windows_listed l is_second (s + 1Z) + (if belongs l is_second s then 1Z else 0Z)
[@@decreases if s <= 40Z then 41Z - s else 0Z]
let[@def] rec windows_with (l : t list) (is_second : bool) (x : traits) (s : t) : t =
  if 40Z < s then 0Z else windows_with l is_second x (s + 1Z) + (if belongs l is_second s && alike x (traits_of_window l s) then 1Z else 0Z)
[@@decreases if s <= 40Z then 41Z - s else 0Z]
(* How many windows of the list are the last with their traits: one for each different cause. *)
let[@def] rec last_ones (l : t list) (is_second : bool) (s : t) : t =
  if 40Z < s then 0Z else last_ones l is_second (s + 1Z) + (if belongs l is_second s && windows_with l is_second (traits_of_window l s) (s + 1Z) = 0Z then 1Z else 0Z)
[@@decreases if s <= 40Z then 41Z - s else 0Z]

(* The place of the triggers in the order of the rule, from the three as digits: dry, scanty, SPI. *)
let[@def] trigger_turn (x : traits) : t =
  let digits = 100Z * x.t_dry + 10Z * x.t_scanty + x.t_low in
  if digits = 1Z then 1Z else if digits = 101Z then 2Z else if digits = 111Z then 3Z else if digits = 110Z then 4Z else if digits = 100Z then 5Z else if digits = 11Z then 6Z else 7Z
(* 1, 0 and 2 have their turn in this order. *)
let[@def] level_turn (v : t) : t = if v = 2Z then 2Z else 1Z - v
(* [x] with [m] windows is given before [y] with [n]. *)
let[@def] goes_first (x : traits) (m : t) (y : traits) (n : t) : bool =
  let u = trigger_turn x in let v = trigger_turn y in
  let green (z : traits) = level_turn z.t_vci in let moist (z : traits) = level_turn z.t_mai in
  m > n
  || (m = n && (x.t_class > y.t_class
    || (x.t_class = y.t_class && (u < v
      || (u = v && (green x < green y
        || (green x = green y && (moist x < moist y || (moist x = moist y && level_turn x.t_sown < level_turn y.t_sown)))))))))

(* {2 A list of the answer}  It begins at place [p] with three numbers, and has eight for each cause. *)

let[@def] entry (p : t) (j : t) : t = p + 3Z + 8Z * j
(* From cause [j] on to [given]: its last number says how many windows of the list have it, at least one, and it is before the next. *)
let[@def] rec causes_say (l : t list) (a : t list) (is_second : bool) (p : t) (given : t) (j : t) : bool =
  given <= j
  || (let x = traits_at a (entry p j) in let m = number_at a (entry p j + 7Z) in
      1Z <= m && m = windows_with l is_second x 19Z
      && (given <= j + 1Z || goes_first x m (traits_at a (entry p (j + 1Z))) (number_at a (entry p (j + 1Z) + 7Z)))
      && causes_say l a is_second p given (j + 1Z))
[@@decreases if j < given then given - j else 0Z]
let[@def] rec is_given (a : t list) (p : t) (given : t) (x : traits) (j : t) : bool = j < given && (alike x (traits_at a (entry p j)) || is_given a p given x (j + 1Z))
[@@decreases if j < given then given - j else 0Z]
(* Every window of the list from week [s] on has a cause that is given, or [top] causes are given and the last of them is before its own. *)
let[@def] rec none_left_out (l : t list) (a : t list) (is_second : bool) (p : t) (given : t) (s : t) : bool =
  40Z < s
  || ((not (belongs l is_second s)
      || (let x = traits_of_window l s in
          is_given a p given x 0Z
          || (given = number_at l 6Z && goes_first (traits_at a (entry p (given - 1Z))) (number_at a (entry p (given - 1Z) + 7Z)) x (windows_with l is_second x 19Z))))
    && none_left_out l a is_second p given (s + 1Z))
[@@decreases if s <= 40Z then 41Z - s else 0Z]
let[@def] list_says (l : t list) (a : t list) (is_second : bool) (p : t) : bool =
  let different = number_at a (p + 1Z) in let given = number_at a (p + 2Z) in
  number_at a p = windows_listed l is_second 19Z && different = last_ones l is_second 19Z
  && 0Z <= given && (if different <= number_at l 6Z then given = different else given = number_at l 6Z)
  && causes_say l a is_second p given 0Z && none_left_out l a is_second p given 19Z

let[@def] season_answer (l : t list) (a : t list) : bool =
  let onset = number_at l 1Z in
  if onset < 0Z || number_at l 2Z = 0Z then amount a = 1Z
  else
    let n = number_at a 1Z in
    n = weeks_hit l onset
    && (if n < number_at l 5Z then number_at a 2Z = 0Z && amount a = 3Z
        else
          let second = entry 28Z (number_at a 30Z) in
          number_at a 2Z = 1Z && labels_say l a 19Z && list_says l a false 28Z && list_says l a true second && amount a = entry second (number_at a (second + 2Z)))

(* {1 The answer in numbers} *)

let[@def] answer_says (l : t list) (a : t list) : bool =
  let kind = number_at l 0Z in
  number_at a 0Z = 0Z
  && (if kind = 1Z then weeks_answer l a else if kind = 2Z then index_answer l a else if kind = 3Z then marks_answer l a else if kind = 4Z then area_answer l a else kind = 5Z && season_answer l a)

(* {1 A cause as text}  [6 class dry scanty spi vci mai sown]. Letters by their place in the alphabet, small ones and capitals. *)

let[@def transparent] small (n : int) : int = Stdlib.( + ) 96 n
let[@def transparent] capital (n : int) : int = Stdlib.( + ) 64 n
let[@def] mild (rest : int list) : int list = small 13 :: small 9 :: small 12 :: small 4 :: rest
let[@def] normal (rest : int list) : int list = small 14 :: small 15 :: small 18 :: small 13 :: small 1 :: small 12 :: rest
let[@def] moderate (rest : int list) : int list = small 13 :: small 15 :: small 4 :: small 5 :: small 18 :: small 1 :: small 20 :: small 5 :: rest
let[@def] severe (rest : int list) : int list = small 19 :: small 5 :: small 22 :: small 5 :: small 18 :: small 5 :: rest
let[@def] level_says (v : t) (rest : int list) : int list = if v = 2Z then severe rest else if v = 1Z then moderate rest else normal rest
let[@def] dry_spell (rest : int list) : int list = small 4 :: small 18 :: small 25 :: 32 :: small 19 :: small 16 :: small 5 :: small 12 :: small 12 :: rest
let[@def] scanty_rain (rest : int list) : int list = small 19 :: small 3 :: small 1 :: small 14 :: small 20 :: small 25 :: 32 :: small 18 :: small 1 :: small 9 :: small 14 :: rest
let[@def] spi (rest : int list) : int list = capital 19 :: capital 16 :: capital 9 :: rest
let[@def] and_also (rest : int list) : int list = 32 :: 43 :: 32 :: rest
let[@def] triggers_say (digits : t) (rest : int list) : int list =
  if digits = 111Z then dry_spell (and_also (scanty_rain (and_also (spi rest)))) else if digits = 110Z then dry_spell (and_also (scanty_rain rest))
  else if digits = 101Z then dry_spell (and_also (spi rest)) else if digits = 100Z then dry_spell rest
  else if digits = 11Z then scanty_rain (and_also (spi rest)) else if digits = 10Z then scanty_rain rest else spi rest
(* The text behind the 0 and the blank. A colon is 58, a semicolon 59, a comma 44. *)
let[@def] text_of (l : t list) : int list =
  let v (i : t) = number_at l i in
  let levels =
    59 :: 32 :: capital 22 :: capital 3 :: capital 9 :: 32 :: level_says (v 5Z)
      (44 :: 32 :: capital 13 :: capital 1 :: capital 9 :: 32 :: level_says (v 6Z)
        (44 :: 32 :: small 1 :: small 18 :: small 5 :: small 1 :: 32 :: small 19 :: small 15 :: small 23 :: small 14 :: 32 :: level_says (v 7Z) [])) in
  let rest = 58 :: 32 :: triggers_say (100Z * v 2Z + 10Z * v 3Z + v 4Z) levels in
  if v 1Z = 1Z then mild rest else if v 1Z = 2Z then moderate rest else severe rest
