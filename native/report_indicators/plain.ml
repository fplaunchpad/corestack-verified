(* The rule a second time, about the words of a line and the numbers of the line that is given out for it. Nothing of the definition is used here, not its
   types either: what a number means is said by its place alone. Number 0 is the first of a line. The laws join the two.

   [l] are the words of a line of the input: a whole number, or None. [a] are the numbers of its answer, with the 0 in front. *)
open Bigint

(* {1 The numbers of a line} *)

(* What stands for a missing value. *)
let[@def transparent] gone (u : unit) : t = -1_000_000_000_000Z
let[@def] rec amount (l : t option list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z
(* A word that is no whole number counts as missing, and [odd_at] tells the two apart. 0 behind the end. *)
let[@def] rec number_at (l : t option list) (i : t) : t =
  match l with [] -> 0Z | w :: rest -> if i <= 0Z then (match w with None -> gone () | Some v -> v) else number_at rest (i - 1Z)
let[@def] rec odd_at (l : t option list) (i : t) : bool = match l with [] -> false | w :: rest -> if i <= 0Z then (match w with None -> true | Some _ -> false) else odd_at rest (i - 1Z)
(* The same for an answer. *)
let[@def] rec size (a : t list) : t = match a with [] -> 0Z | _ :: rest -> size rest + 1Z
let[@def] rec out (a : t list) (i : t) : t = match a with [] -> 0Z | v :: rest -> if i <= 0Z then v else out rest (i - 1Z)
let[@def transparent] outside (low : t) (v : t) (high : t) : bool = v < low || high < v

(* {1 Where a layer and its lines stand}  [f] is how many numbers follow the key of a line, and -1 when a count follows it and then as many numbers.
   A place of -1 says that the numbers are not laid out so. *)

(* The place behind the line that begins at place [p]. *)
let[@def] behind_line (l : t option list) (p : t) (f : t) : t =
  if not (f < 0Z) then (if amount l < p + 1Z + f then -1Z else p + 1Z + f)
  else
    let count = number_at l (p + 1Z) in
    if amount l <= p + 1Z || odd_at l (p + 1Z) then -1Z
    else if count = gone () then p + 2Z
    else if count < 0Z || amount l < p + 2Z + count then -1Z
    else p + 2Z + count
(* The place behind [m] lines of which the first begins at [p]. *)
let[@def] rec behind_lines (l : t option list) (p : t) (f : t) (m : t) : t =
  if m <= 0Z then p else let next = behind_line l p f in if next < 0Z then -1Z else behind_lines l next f (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] behind_layer (l : t option list) (p : t) (f : t) : t =
  if p < 0Z || amount l <= p || odd_at l p then -1Z
  else if number_at l p = 0Z then p + 1Z
  else if number_at l p <> 1Z || amount l <= p + 1Z || odd_at l (p + 1Z) || number_at l (p + 1Z) < 0Z then -1Z
  else behind_lines l (p + 2Z) f (number_at l (p + 1Z))

(* {1 Which lines are a question} *)

(* [kind a b W q n], q watersheds, in section 11 n years, a layer, and in some sections a second one. *)
let[@def] first_shape (kind : t) (n : t) : t =
  if kind = 7Z || kind = 10Z || kind = 12Z then -1Z else if kind = 2Z || kind = 4Z then 1Z else if kind = 3Z then 2Z else if kind = 9Z then 3Z else if kind = 8Z then 11Z else 1Z + n
let[@def] second_shape (kind : t) : t = if kind = 4Z || kind = 9Z then 2Z else if kind = 3Z then 4Z else 1Z
let[@def] has_second (kind : t) : bool = not (kind = 2Z || kind = 10Z || kind = 11Z || kind = 12Z)
let[@def] first_layer (l : t option list) : t = 6Z + number_at l 4Z + (if number_at l 0Z = 11Z then number_at l 5Z else 0Z)
let[@def] second_layer (l : t option list) : t = behind_layer l (first_layer l) (first_shape (number_at l 0Z) (number_at l 5Z))
let[@def] is_watershed_line (l : t option list) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in
  6Z <= amount l && not (odd_at l 0Z || odd_at l 4Z || odd_at l 5Z)
  && (kind = 2Z || kind = 3Z || kind = 4Z || (6Z <= kind && kind <= 12Z))
  && (v 1Z = 0Z || not (kind = 2Z || kind = 10Z || kind = 12Z)) && (v 2Z = 0Z || kind = 3Z || kind = 8Z || kind = 11Z)
  && 1Z <= v 4Z && 0Z <= v 5Z && (v 5Z = 0Z || kind = 6Z || kind = 11Z)
  && (if has_second kind then behind_layer l (second_layer l) (second_shape kind) else second_layer l) = amount l

(* Each second number from place [i] on is 0 or 1. *)
let[@def] rec pairs_fine (l : t option list) (i : t) : bool = amount l <= i || ((number_at l i = 0Z || number_at l i = 1Z) && pairs_fine l (i + 2Z))
[@@decreases if i < amount l then amount l - i else 0Z]
let[@def] is_question (l : t option list) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in let n = amount l in
  if kind = 5Z then 3Z <= n && not (odd_at l 2Z) && n = 3Z + v 2Z
  else if kind = 51Z then n = 2Z
  else if kind = 21Z then
    2Z <= n && not (odd_at l 1Z) && 0Z <= v 1Z && 3Z + v 1Z <= n && not (odd_at l (2Z + v 1Z)) && n = 3Z + v 1Z + 2Z * v (2Z + v 1Z) && pairs_fine l (3Z + v 1Z)
  else if kind = 22Z then 4Z <= n && not (odd_at l 3Z) && n = 4Z + v 3Z && (v 1Z = 1Z || (v 1Z = 0Z && v 2Z = 0Z))
  else is_watershed_line l

(* {1 Why a question is refused}  Each reason alone: 11 Argument, 12 Size, 13 Range, 14 Clash. *)

(* {2 Argument} *)

let[@def] bad_first (kind : t) (a : t) : bool =
  if kind = 2Z || kind = 10Z || kind = 12Z then false else if kind = 4Z then a <= -1Z || 101Z <= a else outside 0Z a 1Z
let[@def] bad_second (kind : t) (b : t) : bool =
  (kind = 3Z && outside 0Z b 100_000_000_000_000Z) || (kind = 8Z && outside 0Z b 1_000_000_000Z) || (kind = 11Z && (b <= 1999Z || 2101Z <= b))
(* Some number from place [i] up to and without [stop] is outside. *)
let[@def] rec some_outside (l : t option list) (i : t) (stop : t) (low : t) (high : t) : bool = i < stop && (outside low (number_at l i) high || some_outside l (i + 1Z) stop low high)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_gone (l : t option list) (i : t) (stop : t) : bool = i < stop && (number_at l i = gone () || some_gone l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]

(* {2 Size} *)

(* Of [m] lines from place [p] on some has more than [most] numbers in its list. *)
let[@def] rec some_long (l : t option list) (p : t) (f : t) (m : t) (most : t) : bool = 0Z < m && (most < number_at l (p + 1Z) || some_long l (behind_line l p f) f (m - 1Z) most)
[@@decreases if m < 0Z then 0Z else m]
let[@def] too_large (l : t option list) (p : t) (f : t) (most : t) : bool =
  number_at l p <> 0Z && (10_000_001Z <= number_at l (p + 1Z) || (f < 0Z && some_long l (p + 2Z) f (number_at l (p + 1Z)) most))
(* The number at place [i] stands once more behind it, and some number does. *)
let[@def] rec stands_in (l : t option list) (y : t) (i : t) (stop : t) : bool = i < stop && ((not (odd_at l i) && number_at l i = y) || stands_in l y (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_twice (l : t option list) (i : t) (stop : t) : bool = i < stop && ((not (odd_at l i) && stands_in l (number_at l i) (i + 1Z) stop) || some_twice l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]

(* {2 Range} *)

(* The highest value of field [j] in the first or the second layer, -1 for none. *)
let[@def] highest (kind : t) (is_second : bool) (j : t) : t =
  if kind = 3Z || kind = 4Z || kind = 6Z || kind = 9Z then 100_000_000_000_000Z
  else if kind = 8Z then (if is_second then 100_000_000_000_000Z else 1_000_000_000Z)
  else if kind = 10Z then 10_000_000_000Z
  else if kind = 11Z then (if j < 1Z then 10_000_000_000Z else 100_000_000_000_000Z)
  else if kind = 7Z && is_second then 1_000_000_000Z
  else -1Z
let[@def] bad_value (l : t option list) (i : t) (high : t) : bool =
  odd_at l i || (number_at l i <> gone () && 0Z <= high && outside 0Z (number_at l i) high)
(* The numbers from [i] up to [stop] are the fields from [j] on. *)
let[@def] rec some_bad (l : t option list) (i : t) (stop : t) (kind : t) (is_second : bool) (j : t) : bool =
  i < stop && (bad_value l i (highest kind is_second j) || some_bad l (i + 1Z) stop kind is_second (j + 1Z))
[@@decreases if i < stop then stop - i else 0Z]
(* The numbers from [i] up to [stop] are the entries of a list. *)
let[@def] rec some_bad_entry (l : t option list) (i : t) (stop : t) (high : t) : bool = i < stop && (bad_value l i high || some_bad_entry l (i + 1Z) stop high)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_bad_line (l : t option list) (p : t) (f : t) (m : t) (kind : t) (is_second : bool) : bool =
  0Z < m
  && (number_at l p <= 0Z
    || (if f < 0Z then some_bad_entry l (p + 2Z) (behind_line l p f) (highest kind is_second 0Z) else some_bad l (p + 1Z) (behind_line l p f) kind is_second 0Z)
    || some_bad_line l (behind_line l p f) f (m - 1Z) kind is_second)
[@@decreases if m < 0Z then 0Z else m]
let[@def] bad_layer (l : t option list) (p : t) (f : t) (kind : t) (is_second : bool) : bool = number_at l p <> 0Z && some_bad_line l (p + 2Z) f (number_at l (p + 1Z)) kind is_second
let[@def] rec some_odd_word (l : t option list) (i : t) (stop : t) : bool = i < stop && (odd_at l i || some_odd_word l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]

(* {2 All reasons} *)

let[@def] wrong (l : t option list) (why : t) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in let n = amount l in
  if kind = 5Z then (if why = 11Z then outside 1Z (v 1Z) 4Z else why = 13Z && some_odd_word l 3Z n)
  else if kind = 51Z then why = 13Z && odd_at l 1Z
  else if kind = 21Z then (if why = 11Z then some_gone l 2Z (2Z + v 1Z) else why = 13Z && some_odd_word l (3Z + v 1Z) n)
  else if kind = 22Z then
    (if why = 11Z then v 1Z = 1Z && v 2Z = gone () else if why = 13Z then some_odd_word l 4Z n else why = 14Z && v 1Z = 1Z && not (some_odd_word l 4Z n) && stands_in l (v 2Z) 4Z n)
  else
    let one = first_layer l in let two = second_layer l in let f = first_shape kind (v 5Z) in let g = second_shape kind in
    let most = if kind = 12Z then 60Z else 1_000Z in
    if why = 11Z then bad_first kind (v 1Z) || bad_second kind (v 2Z) || some_outside l 6Z (6Z + v 4Z) 1Z (v 3Z)
    else if why = 12Z then
      100_001Z <= v 3Z || 101Z <= v 5Z || too_large l one f most || (has_second kind && too_large l two g most) || (kind = 11Z && some_twice l (6Z + v 4Z) one)
    else why = 13Z && ((kind = 11Z && some_outside l (6Z + v 4Z) one 2000Z 2100Z) || bad_layer l one f kind false || (has_second kind && bad_layer l two g kind true))

(* None of the reasons [from] to [last] holds. *)
let[@def] rec none_holds (l : t option list) (from : t) (last : t) : bool = last < from || (not (wrong l from) && none_holds l (from + 1Z) last)
[@@decreases if from <= last then last + 1Z - from else 0Z]
let[@def] is_refused (l : t option list) (why : t) : bool = 11Z <= why && why <= 14Z && wrong l why && none_holds l 11Z (why - 1Z)
let[@def] is_accepted (l : t option list) : bool = none_holds l 11Z 14Z

(* {1 Cells}  A layer that begins at place [p] of the line, seen from one watershed. *)

type view = { l : t option list; p : t; f : t; key : t }
(* The place of the last line with the key among [m] lines from place [p] on, -1 when there is none. *)
let[@def] rec last_line (l : t option list) (p : t) (f : t) (m : t) (key : t) : t =
  if m <= 0Z then -1Z else let later = last_line l (behind_line l p f) f (m - 1Z) key in if 0Z <= later then later else if number_at l p = key then p else -1Z
[@@decreases if m < 0Z then 0Z else m]
let[@def] home (v : view) : t = last_line v.l (v.p + 2Z) v.f (number_at v.l (v.p + 1Z)) v.key
(* [n] numbers from place [i] on are not all those from place [k] on. *)
let[@def] rec runs_differ (l : t option list) (i : t) (k : t) (n : t) : bool = 0Z < n && (number_at l i <> number_at l k || runs_differ l (i + 1Z) (k + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
(* Field [j] of the lines at places [q] and [h] is not the same. *)
let[@def] field_differs (l : t option list) (f : t) (j : t) (q : t) (h : t) : bool =
  number_at l (q + 1Z + j) <> number_at l (h + 1Z + j) || (f < 0Z && runs_differ l (q + 2Z) (h + 2Z) (number_at l (h + 1Z)))
(* Some of [m] lines from place [p] on has the key and another field [j] than the line at place [h]. *)
let[@def] rec some_other (l : t option list) (p : t) (f : t) (m : t) (key : t) (j : t) (h : t) : bool =
  0Z < m && ((number_at l p = key && field_differs l f j p h) || some_other l (behind_line l p f) f (m - 1Z) key j h)
[@@decreases if m < 0Z then 0Z else m]
let[@def] seen (v : view) (j : t) : t = number_at v.l (home v + 1Z + j)
(* 1 no layer, 2 no line, 3 differ, 4 blank, 0 known; then the value is [seen]. *)
let[@def] why (v : view) (j : t) : t =
  if number_at v.l v.p = 0Z then 1Z
  else if home v < 0Z then 2Z
  else if some_other v.l (v.p + 2Z) v.f (number_at v.l (v.p + 1Z)) v.key j (home v) then 3Z
  else if seen v j = gone () then 4Z
  else 0Z

(* The reason of the first missing one of the fields from [j] up to and without [stop]. *)
let[@def] rec first_why (v : view) (j : t) (stop : t) : t = if stop <= j then 0Z else if why v j <> 0Z then why v j else first_why v (j + 1Z) stop
[@@decreases if j < stop then stop - j else 0Z]
let[@def transparent] or_else (r : t) (s : t) : t = if r = 0Z then s else r
(* How many of these fields are known, and what they add up to. *)
let[@def] rec known_count (v : view) (j : t) (stop : t) : t = if stop <= j then 0Z else known_count v (j + 1Z) stop + (if why v j = 0Z then 1Z else 0Z)
[@@decreases if j < stop then stop - j else 0Z]
let[@def] rec known_total (v : view) (j : t) (stop : t) : t = if stop <= j then 0Z else known_total v (j + 1Z) stop + (if why v j = 0Z then seen v j else 0Z)
[@@decreases if j < stop then stop - j else 0Z]
(* Why a figure over the fields from [j] up to [stop] is missing. [gaps] is 1 when missing ones may be passed over. *)
let[@def] why_years (v : view) (gaps : t) (j : t) (stop : t) : t =
  if stop <= j then 5Z else if gaps = 1Z && 1Z <= known_count v j stop then 0Z else first_why v j stop

(* {1 Figures of the answer}  A value at place [o] and its reason behind it. *)

let[@def] is_figure (a : t list) (o : t) (reason : t) (v : t) : bool = out a (o + 1Z) = reason && out a o = (if reason = 0Z then v else gone ())
(* [r] is the whole number nearest to p / q, a half up: p / q - 1/2 < r <= p / q + 1/2. *)
let[@def] is_nearest (p : t) (q : t) (r : t) : bool = 2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q
let[@def] is_quotient (a : t list) (o : t) (reason : t) (p : t) (q : t) : bool = out a (o + 1Z) = reason && (if reason = 0Z then is_nearest p q (out a o) else out a o = gone ())

(* {2 Section 3}  [x]: fb fs, [y]: ds td ts all *)
let[@def] worse_says (l : t option list) (x : view) (y : view) (a : t list) (o : t) : bool =
  let lost = seen x 0Z + seen x 1Z in let fewer = seen y 0Z + seen y 1Z + seen y 2Z in let is_less = number_at l 1Z = 1Z in let limit = number_at l 2Z in
  is_figure a o (or_else (first_why x 0Z 2Z) (first_why y 0Z 3Z)) (fewer + lost)
  && is_figure a (o + 2Z) (or_else (first_why x 0Z 2Z) (if is_less then first_why y 0Z 3Z else why y 3Z))
       (if lost <= limit || (if is_less then fewer else seen y 3Z) <= limit then 0Z else 1Z)
(* {2 Section 4}  [x]: up, [y]: down farm *)
let[@def] trees_say (l : t option list) (x : view) (y : view) (a : t list) (o : t) : bool =
  is_figure a o (why x 0Z) (seen x 0Z) && is_figure a (o + 2Z) (why y 0Z) (seen y 0Z) && is_figure a (o + 4Z) (why y 1Z) (seen y 1Z)
  && is_quotient a (o + 6Z) (why y 0Z) (number_at l 1Z * seen y 0Z) 100Z
(* {2 Section 6}  [x]: A x1 ... xn, [y]: C. The answer has the mean share, k, n and the cropped share. *)
let[@def] shares_say (l : t option list) (x : view) (y : view) (a : t list) (o : t) : bool =
  let n = number_at l 5Z in let area = seen x 0Z in let k = known_count x 1Z (n + 1Z) in
  is_quotient a o (if why x 0Z <> 0Z then why x 0Z else if area = 0Z then 5Z else why_years x (number_at l 1Z) 1Z (n + 1Z)) (10_000Z * known_total x 1Z (n + 1Z)) (k * area)
  && out a (o + 2Z) = k && out a (o + 3Z) = n
  && is_quotient a (o + 4Z) (or_else (why x 0Z) (or_else (why y 0Z) (if area = 0Z then 5Z else 0Z))) (10_000Z * seen y 0Z) area
(* {2 Section 7}  [x]: a list, [y]: fires *)
let[@def] rec comes_again (l : t option list) (y : t) (i : t) (stop : t) : bool = i < stop && (number_at l i = y || comes_again l y (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* How many numbers from place [i] up to [stop] are not [w] and do not stand once more behind. *)
let[@def] rec last_ones (l : t option list) (w : t) (i : t) (stop : t) : t =
  if stop <= i then 0Z else last_ones l w (i + 1Z) stop + (if number_at l i = w || comes_again l (number_at l i) (i + 1Z) stop then 0Z else 1Z)
[@@decreases if i < stop then stop - i else 0Z]
(* The list of a known cell stands from [first_entry] up to and without [end_entry]. *)
let[@def] first_entry (x : view) : t = home x + 2Z
let[@def] end_entry (x : view) : t = home x + 2Z + seen x 0Z
let[@def] why_list (x : view) : t = or_else (why x 0Z) (if some_gone x.l (first_entry x) (end_entry x) then 4Z else 0Z)
let[@def] upstream_says (l : t option list) (x : view) (y : view) (a : t list) (o : t) : bool =
  is_figure a o (why_list x) (last_ones l x.key (first_entry x) (end_entry x))
  && (if number_at l 1Z = 1Z && why y 0Z = 4Z then is_figure a (o + 2Z) 0Z 0Z else is_figure a (o + 2Z) (why y 0Z) (seen y 0Z))
(* {2 Section 8}  [x]: v1 ... v11, [y]: C *)
(* Some value from the [i]-th on is above the next one. *)
let[@def] rec some_fall (x : view) (i : t) : bool = i <= 10Z && (seen x i < seen x (i - 1Z) || some_fall x (i + 1Z))
[@@decreases if i <= 10Z then 11Z - i else 0Z]
(* The last of the first [i] values that is low, 0 when none is. *)
let[@def] rec last_low (x : view) (edge : t) (t : t) (i : t) : t =
  if i <= 0Z then 0Z else let v = seen x (i - 1Z) in if v < t || (v = t && edge = 0Z) then i else last_low x edge t (i - 1Z)
[@@decreases if 0Z <= i then i else 0Z]
let[@def] stair (i : t) : t = if i = 0Z then 0Z else if i = 1Z then 5Z else if i = 11Z then 95Z else if i = 12Z then 100Z else 10Z * (i - 1Z)
let[@def] nutrient_says (l : t option list) (x : view) (y : view) (a : t list) (o : t) : bool =
  let t = number_at l 2Z in let i = last_low x (number_at l 1Z) t 11Z in
  let below = seen x (i - 1Z) in let above = seen x i in
  let missing = first_why x 0Z 11Z in let falls = if some_fall x 1Z then 5Z else 0Z in
  let reason = or_else missing falls in
  (* The percent is [parts] / [whole]: the two steps, each weighed with how near the limit is to the other value. *)
  let whole = if i = 0Z || i = 11Z then 1Z else above - below in
  let parts = if i = 0Z then 0Z else if i = 11Z then 100Z else stair i * (above - t) + stair (i + 1Z) * (t - below) in
  is_quotient a o reason (100Z * parts) whole && is_figure a (o + 2Z) reason (stair i) && is_figure a (o + 4Z) reason (stair (i + 1Z))
  && is_quotient a (o + 6Z) (or_else missing (or_else (why y 0Z) falls)) (parts * seen y 0Z) (100Z * whole)
(* {2 Section 9}  [x]: the areas of three years, [y]: d g. The answer has the mean, k, n, the loss and the gain. *)
let[@def] loss_says (l : t option list) (x : view) (y : view) (a : t list) (o : t) : bool =
  let k = known_count x 0Z 3Z in let all = known_total x 0Z 3Z in let reason = why_years x (number_at l 1Z) 0Z 3Z in
  let nothing = if all = 0Z then 5Z else 0Z in
  is_quotient a o reason all k && out a (o + 2Z) = k && out a (o + 3Z) = 3Z
  && is_quotient a (o + 4Z) (or_else reason (or_else (why y 0Z) nothing)) (10_000Z * (k * seen y 0Z)) all
  && is_quotient a (o + 6Z) (or_else reason (or_else (why y 1Z) nothing)) (10_000Z * (k * seen y 1Z)) all
(* {2 Section 10}  [x]: a list *)
let[@def] rec added (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else added l (i + 1Z) stop + number_at l i
[@@decreases if i < stop then stop - i else 0Z]
let[@def] streams_say (l : t option list) (x : view) (a : t list) (o : t) : bool = is_figure a o (why_list x) (added l (first_entry x) (end_entry x))
(* {2 Section 11}  [x]: s, and an area for each of the years that stand from place [6 + q] on *)
(* Which of the years from the [i]-th on is [y], -1 when none is. *)
let[@def] rec turn_of (l : t option list) (y : t) (i : t) (n : t) : t = if n <= i then -1Z else if number_at l (6Z + number_at l 4Z + i) = y then i else turn_of l y (i + 1Z) n
[@@decreases if i < n then n - i else 0Z]
let[@def] has_area (l : t option list) (x : view) (y : t) : bool = let i = turn_of l y 0Z (number_at l 5Z) in 0Z <= i && why x (i + 1Z) = 0Z
(* The first of the years [y], [y - 1] and so on down to [low] with a known area, 0 when there is none. *)
let[@def] rec year_back (l : t option list) (x : view) (y : t) (low : t) : t = if y < low then 0Z else if has_area l x y then y else year_back l x (y - 1Z) low
[@@decreases if low <= y then y - low + 1Z else 0Z]
let[@def] ever_says (l : t option list) (x : view) (a : t list) (o : t) : bool =
  let e = number_at l 2Z in let y = year_back l x e (if number_at l 1Z = 1Z then 2000Z else e) in
  if y = 0Z then is_figure a o (why x 0Z) (10_000Z * seen x 0Z) && out a (o + 2Z) = (if why x 0Z = 0Z then 0Z else gone ())
  else is_figure a o 0Z (seen x (turn_of l y 0Z (number_at l 5Z) + 1Z)) && out a (o + 2Z) = y
(* {2 Section 12}  [x]: a list *)
(* How many numbers are from [low] to [high]. *)
let[@def] rec within (l : t option list) (i : t) (stop : t) (low : t) (high : t) : t =
  if stop <= i then 0Z else within l (i + 1Z) stop low high + (if outside low (number_at l i) high then 0Z else 1Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] weeks_say (l : t option list) (x : view) (a : t list) (o : t) : bool =
  let i = first_entry x in let stop = end_entry x in let reason = or_else (why x 0Z) (if stop <= i then 5Z else 0Z) in
  is_figure a o reason (within l i stop 0Z 0Z) && is_figure a (o + 2Z) reason (within l i stop 1Z 1Z) && is_figure a (o + 4Z) reason (within l i stop 2Z 2Z)
  && is_figure a (o + 6Z) reason (within l i stop 3Z 3Z) && is_figure a (o + 8Z) reason (stop - i - within l i stop 0Z 3Z)

(* {2 One watershed, and all} *)

(* How many numbers an answer has for each watershed. *)
let[@def] block (kind : t) : t =
  if kind = 2Z || kind = 10Z then 2Z else if kind = 11Z then 3Z else if kind = 3Z || kind = 7Z then 4Z else if kind = 6Z then 6Z else if kind = 12Z then 10Z else 8Z
(* The numbers from place [o] on are the figures of watershed [w]. *)
let[@def] block_says (l : t option list) (w : t) (a : t list) (o : t) : bool =
  let kind = number_at l 0Z in
  let x = { l; p = first_layer l; f = first_shape kind (number_at l 5Z); key = w } in let y = { l; p = second_layer l; f = second_shape kind; key = w } in
  if kind = 2Z then is_figure a o (why x 0Z) (seen x 0Z)
  else if kind = 3Z then worse_says l x y a o
  else if kind = 4Z then trees_say l x y a o
  else if kind = 6Z then shares_say l x y a o
  else if kind = 7Z then upstream_says l x y a o
  else if kind = 8Z then nutrient_says l x y a o
  else if kind = 9Z then loss_says l x y a o
  else if kind = 10Z then streams_say l x a o
  else if kind = 11Z then ever_says l x a o
  else weeks_say l x a o
(* The watersheds from the [i]-th on have their figures from place [o] on, and behind the last the answer ends. *)
let[@def] rec blocks_say (l : t option list) (i : t) (a : t list) (o : t) : bool =
  if number_at l 4Z <= i then size a = o else block_says l (number_at l (6Z + i)) a o && blocks_say l (i + 1Z) a (o + block (number_at l 0Z))
[@@decreases if i < number_at l 4Z then number_at l 4Z - i else 0Z]

(* {1 Columns}  [21 k marks n pairs] and [22 marked mark n values]. *)

(* The answer has a number for each pair: M for a blank and for a mark, else the value. *)
let[@def] rec reads_say (l : t option list) (i : t) (a : t list) (o : t) : bool =
  if amount l <= i then size a = o
  else
    let x = number_at l (i + 1Z) in
    out a o = (if number_at l i = 0Z || stands_in l x 2Z (2Z + number_at l 1Z) then gone () else x) && reads_say l (i + 2Z) a (o + 1Z)
[@@decreases if i < amount l then amount l - i else 0Z]
let[@def] rec writes_say (l : t option list) (i : t) (a : t list) (o : t) : bool =
  if amount l <= i then size a = o
  else
    let x = number_at l i in
    (if x <> gone () then out a o = 1Z && out a (o + 1Z) = x else out a o = number_at l 1Z && out a (o + 1Z) = number_at l 2Z) && writes_say l (i + 1Z) a (o + 2Z)
[@@decreases if i < amount l then amount l - i else 0Z]
