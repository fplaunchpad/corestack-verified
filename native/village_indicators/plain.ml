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

(* The layers of section 3 begin at these places: the lists of villages, the distances, the animals and the people. *)
let[@def] lists_from (l : t option list) : t = 6Z + number_at l 5Z
let[@def] distances_from (l : t option list) : t = behind_layer l (lists_from l) (-1Z)
let[@def] animals_from (l : t option list) : t = behind_layer l (distances_from l) 4Z
let[@def] people_from (l : t option list) : t = behind_layer l (animals_from l) 2Z
(* The heights of section 5 begin at place 4, and the areas here. *)
let[@def] areas_from (l : t option list) : t = behind_layer l 4Z 3Z
(* The lines of the source in section 6. *)
let[@def] source_from (l : t option list) : t = 3Z + number_at l 1Z

let[@def] is_question (l : t option list) : bool =
  let kind = number_at l 0Z in let n = amount l in
  if kind = 3Z then not (odd_at l 5Z) && 1Z <= number_at l 5Z && behind_layer l (people_from l) 1Z = n
  else if kind = 4Z then behind_layer l 3Z 2Z = n
  else if kind = 5Z then behind_layer l (areas_from l) 1Z = n
  else
    kind = 6Z && not (odd_at l 1Z) && 0Z <= number_at l 1Z && source_from l <= n && not (odd_at l (source_from l - 1Z)) && 0Z <= number_at l (source_from l - 1Z)
    && behind_lines l (source_from l) 1Z (number_at l (source_from l - 1Z)) = n

(* {1 Why a question is refused}  Each reason alone: 11 Argument, 12 Size, 13 Range. *)

(* Some number from place [i] up to and without [stop] is outside. *)
let[@def] rec some_outside (l : t option list) (i : t) (stop : t) (low : t) (high : t) : bool = i < stop && (outside low (number_at l i) high || some_outside l (i + 1Z) stop low high)
[@@decreases if i < stop then stop - i else 0Z]

(* {2 Size} *)

(* Of [m] lines from place [p] on some has more than 1,000 numbers in its list. *)
let[@def] rec some_long (l : t option list) (p : t) (m : t) : bool = 0Z < m && (1_000Z < number_at l (p + 1Z) || some_long l (behind_line l p (-1Z)) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] too_many (l : t option list) (p : t) : bool = number_at l p <> 0Z && 10_000_001Z <= number_at l (p + 1Z)

(* {2 Range}  [which] is what a layer is about: 1 lists, 2 distances, 3 animals, 4 people, 5 features, 6 heights, 7 areas. *)

let[@def] lowest (which : t) (j : t) : t = if which = 6Z then -1_000_000Z else if which = 5Z && 1Z <= j then 1Z else 0Z
let[@def] highest (which : t) (j : t) (sectors : t) : t =
  if which = 2Z then 100_000_000Z else if which = 3Z || which = 6Z then 10_000_000Z else if which = 4Z then 10_000Z
  else if which = 7Z then 10_000_000_000_000Z else if j <= 0Z then 1Z else sectors
(* Number [i] is field [j]. The first field of a feature has to be there. *)
let[@def] bad_value (l : t option list) (i : t) (which : t) (j : t) (sectors : t) : bool =
  if number_at l i = gone () then which = 5Z && j = 0Z else outside (lowest which j) (number_at l i) (highest which j sectors)
(* The numbers from [i] up to [stop] are the fields from [j] on. *)
let[@def] rec some_bad (l : t option list) (i : t) (stop : t) (which : t) (j : t) (sectors : t) : bool = i < stop && (bad_value l i which j sectors || some_bad l (i + 1Z) stop which (j + 1Z) sectors)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_odd_word (l : t option list) (i : t) (stop : t) : bool = i < stop && (odd_at l i || some_odd_word l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]

let[@def] rec some_bad_line (l : t option list) (p : t) (f : t) (m : t) (which : t) (sectors : t) : bool =
  0Z < m
  && (number_at l p <= 0Z || some_odd_word l p (behind_line l p f) || (which <> 1Z && some_bad l (p + 1Z) (behind_line l p f) which 0Z sectors) || some_bad_line l (behind_line l p f) f (m - 1Z) which sectors)
[@@decreases if m < 0Z then 0Z else m]
let[@def] bad_layer (l : t option list) (p : t) (f : t) (which : t) (sectors : t) : bool = number_at l p <> 0Z && some_bad_line l (p + 2Z) f (number_at l (p + 1Z)) which sectors

(* {2 All reasons} *)

let[@def] wrong (l : t option list) (why : t) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in
  if kind = 3Z then
    (if why = 11Z then outside 0Z (v 1Z) 1Z || outside 0Z (v 2Z) 1Z || outside 0Z (v 3Z) 1Z || some_outside l 6Z (lists_from l) 1Z (v 4Z)
     else if why = 12Z then
       100_001Z <= v 4Z || too_many l (lists_from l) || (v (lists_from l) <> 0Z && some_long l (lists_from l + 2Z) (v (lists_from l + 1Z)))
       || too_many l (distances_from l) || too_many l (animals_from l) || too_many l (people_from l)
     else
       why = 13Z && (bad_layer l (lists_from l) (-1Z) 1Z 0Z || bad_layer l (distances_from l) 4Z 2Z 0Z || bad_layer l (animals_from l) 2Z 3Z 0Z || bad_layer l (people_from l) 1Z 4Z 0Z))
  else if kind = 4Z then
    (if why = 11Z then outside 0Z (v 1Z) 1_000Z || odd_at l 2Z
     else if why = 12Z then outside 1Z (v 2Z) 100_000Z || too_many l 3Z
     else why = 13Z && bad_layer l 3Z 2Z 5Z (v 1Z))
  else if kind = 5Z then
    (if why = 11Z then outside 0Z (v 1Z) 1Z || outside 0Z (v 2Z) 1Z || odd_at l 3Z
     else if why = 12Z then outside 1Z (v 3Z) 100_000Z || too_many l 4Z || (v 2Z = 1Z && too_many l (areas_from l))
     else why = 13Z && (bad_layer l 4Z 3Z 6Z 0Z || (v 2Z = 1Z && bad_layer l (areas_from l) 1Z 7Z 0Z)))
  else
    (if why = 11Z then false
     else if why = 12Z then 10_000_001Z <= v 1Z || 10_000_001Z <= v (source_from l - 1Z)
     else why = 13Z && (some_odd_word l 2Z (source_from l - 1Z) || some_odd_word l (source_from l) (amount l)))

(* None of the reasons [from] to [last] holds. *)
let[@def] rec none_holds (l : t option list) (from : t) (last : t) : bool = last < from || (not (wrong l from) && none_holds l (from + 1Z) last)
[@@decreases if from <= last then last + 1Z - from else 0Z]
let[@def] is_refused (l : t option list) (why : t) : bool = 11Z <= why && why <= 13Z && wrong l why && none_holds l 11Z (why - 1Z)
let[@def] is_accepted (l : t option list) : bool = none_holds l 11Z 13Z

(* {1 Cells}  A layer that begins at place [p] of the line, seen from one watershed or village. *)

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

let[@def transparent] or_else (r : t) (s : t) : t = if r = 0Z then s else r

(* {1 Figures of the answer}  A value at place [o] and its reason behind it. *)

let[@def] is_figure (a : t list) (o : t) (reason : t) (v : t) : bool = out a (o + 1Z) = reason && out a o = (if reason = 0Z then v else gone ())
(* [r] is the whole number nearest to p / q, a half up: p / q - 1/2 < r <= p / q + 1/2. *)
let[@def] is_nearest (p : t) (q : t) (r : t) : bool = 2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q
let[@def] is_quotient (a : t list) (o : t) (reason : t) (p : t) (q : t) : bool = out a (o + 1Z) = reason && (if reason = 0Z then is_nearest p q (out a o) else out a o = gone ())

(* {2 Section 3}  A village stands at place [i] of the line when the number there is 1 or more. [y] is a layer, seen from no village yet. *)

let[@def] village_at (y : view) (i : t) : view = { l = y.l; p = y.p; f = y.f; key = number_at y.l i }
(* [what]: 1 bank, 2 cooperative, 3 animals, 4 groups. *)
let[@def] village_why (what : t) (y : view) : t =
  if what = 1Z then or_else (why y 0Z) (or_else (why y 1Z) (why y 2Z)) else if what = 2Z then why y 3Z else if what = 3Z then or_else (why y 0Z) (why y 1Z) else why y 0Z
let[@def] village_value (what : t) (is_any : bool) (y : view) : t =
  let a = seen y 0Z in let b = seen y 1Z in let c = seen y 2Z in
  if what = 1Z then
    (if is_any then (if a <= b && a <= c then a else if b <= c then b else c) else if b <= a && c <= a then a else if c <= b then b else c)
  else if what = 2Z then seen y 3Z
  else if what = 3Z then b + a * 3Z
  else a
(* [v] stands from place [i] on. *)
let[@def] rec comes_again (l : t option list) (v : t) (i : t) (stop : t) : bool = i < stop && (number_at l i = v || comes_again l v (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* How many different villages there are, and how many of them have the figure. Each is counted where it stands last. *)
let[@def] rec count_all (l : t option list) (i : t) (stop : t) : t =
  if stop <= i then 0Z else count_all l (i + 1Z) stop + (if number_at l i < 1Z || comes_again l (number_at l i) (i + 1Z) stop then 0Z else 1Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec count_known (what : t) (y : view) (i : t) (stop : t) : t =
  if stop <= i then 0Z
  else count_known what y (i + 1Z) stop + (if number_at y.l i < 1Z || comes_again y.l (number_at y.l i) (i + 1Z) stop || village_why what (village_at y i) <> 0Z then 0Z else 1Z)
[@@decreases if i < stop then stop - i else 0Z]
(* The place of the first village, -1 without one. *)
let[@def] rec first_village (l : t option list) (i : t) (stop : t) : t = if stop <= i then -1Z else if 1Z <= number_at l i then i else first_village l (i + 1Z) stop
[@@decreases if i < stop then stop - i else 0Z]
(* The reason of the first village without the figure. *)
let[@def] rec first_lost (what : t) (y : view) (i : t) (stop : t) : t =
  if stop <= i then 0Z else if 1Z <= number_at y.l i && village_why what (village_at y i) <> 0Z then village_why what (village_at y i) else first_lost what y (i + 1Z) stop
[@@decreases if i < stop then stop - i else 0Z]
(* Some village has the figure [v], and none has a larger one. *)
let[@def] rec some_has (what : t) (is_any : bool) (y : view) (v : t) (i : t) (stop : t) : bool =
  i < stop && ((1Z <= number_at y.l i && village_why what (village_at y i) = 0Z && village_value what is_any (village_at y i) = v) || some_has what is_any y v (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_above (what : t) (is_any : bool) (y : view) (v : t) (i : t) (stop : t) : bool =
  i < stop && ((1Z <= number_at y.l i && village_why what (village_at y i) = 0Z && v < village_value what is_any (village_at y i)) || some_above what is_any y v (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* One of the four figures, with k and n behind it. [x] is the layer of the lists, seen from the watershed. The villages stand from the second number behind
   its key on. *)
let[@def] figure_says (what : t) (x : view) (y : view) (a : t list) (o : t) : bool =
  let i = home x + 2Z in let stop = home x + 2Z + seen x 0Z in
  let is_any = number_at x.l 1Z = 1Z in let n = count_all x.l i stop in let k = count_known what y i stop in
  if why x 0Z <> 0Z then out a o = gone () && out a (o + 1Z) = why x 0Z && out a (o + 2Z) = 0Z && out a (o + 3Z) = 0Z
  else if n = 0Z then out a o = gone () && out a (o + 1Z) = 5Z && out a (o + 2Z) = 0Z && out a (o + 3Z) = 0Z
  else if number_at x.l 2Z = 0Z then
    (let z = village_at y (first_village x.l i stop) in
     is_figure a o (village_why what z) (village_value what is_any z) && out a (o + 2Z) = (if village_why what z = 0Z then 1Z else 0Z) && out a (o + 3Z) = n)
  else
    (let reason = if number_at x.l 3Z = 1Z && 1Z <= k then 0Z else first_lost what y i stop in
     out a (o + 1Z) = reason && (if reason = 0Z then some_has what is_any y (out a o) i stop && not (some_above what is_any y (out a o) i stop) else out a o = gone ())
     && out a (o + 2Z) = k && out a (o + 3Z) = n)
let[@def] watershed_says (l : t option list) (w : t) (a : t list) (o : t) : bool =
  let x = { l; p = lists_from l; f = -1Z; key = w } in
  let d = { l; p = distances_from l; f = 4Z; key = 0Z } in let b = { l; p = animals_from l; f = 2Z; key = 0Z } in let g = { l; p = people_from l; f = 1Z; key = 0Z } in
  figure_says 1Z x d a o && figure_says 2Z x d a (o + 4Z) && figure_says 3Z x b a (o + 8Z) && figure_says 4Z x g a (o + 12Z)
(* The watersheds that stand from place [i] on have their figures from place [o] on, and behind the last the answer ends. *)
let[@def] rec watersheds_say (l : t option list) (i : t) (a : t list) (o : t) : bool =
  if lists_from l <= i then size a = o else watershed_says l (number_at l i) a o && watersheds_say l (i + 1Z) a (o + 16Z)
[@@decreases if i < lists_from l then lists_from l - i else 0Z]

(* {2 Section 4}  A line at place [p] has the key there, then full, then the sector. The first is at place 5, and there are number 4 of them. *)

let[@def] rec some_is_full (l : t option list) (p : t) (m : t) : bool = 0Z < m && (number_at l (p + 1Z) = 1Z || some_is_full l (p + 3Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec lines_of_key (l : t option list) (p : t) (m : t) (v : t) : t =
  if m <= 0Z then 0Z else lines_of_key l (p + 3Z) (m - 1Z) v + (if number_at l p = v && number_at l (p + 1Z) = 1Z then 1Z else 0Z)
[@@decreases if m < 0Z then 0Z else m]
(* Those with a key from 1 to [w] and this sector, which can be missing. *)
let[@def] rec lines_of_sector (l : t option list) (p : t) (m : t) (w : t) (s : t) : t =
  if m <= 0Z then 0Z
  else lines_of_sector l (p + 3Z) (m - 1Z) w s + (if number_at l (p + 1Z) <> 1Z || outside 1Z (number_at l p) w || number_at l (p + 2Z) <> s then 0Z else 1Z)
[@@decreases if m < 0Z then 0Z else m]
(* 1 when the layer is absent, or has lines and none is full. *)
let[@def] why_features (l : t option list) : t = if number_at l 3Z = 0Z then 1Z else if 1Z <= number_at l 4Z && not (some_is_full l 5Z (number_at l 4Z)) then 1Z else 0Z
let[@def] rec sectors_say (l : t option list) (s : t) (a : t list) (o : t) : bool =
  let n (sector : t) = lines_of_sector l 5Z (number_at l 4Z) (number_at l 2Z) sector in
  if number_at l 1Z < s then is_figure a o (why_features l) (n (gone ())) && size a = o + 2Z else is_figure a o (why_features l) (n s) && sectors_say l (s + 1Z) a (o + 2Z)
[@@decreases if number_at l 1Z < s then 0Z else number_at l 1Z - s + 1Z]
(* The watersheds from [v] on, each with its flag and its number, and then the sectors. *)
let[@def] rec flags_say (l : t option list) (v : t) (a : t list) (o : t) : bool =
  if number_at l 2Z < v then sectors_say l 1Z a o
  else
    let n = lines_of_key l 5Z (number_at l 4Z) v in
    is_figure a o (why_features l) (if n = 0Z then 0Z else 1Z) && is_figure a (o + 2Z) (why_features l) n && flags_say l (v + 1Z) a (o + 4Z)
[@@decreases if number_at l 2Z < v then 0Z else number_at l 2Z - v + 1Z]

(* {2 Section 5}  The heights lo hi m, and the area. *)

let[@def] heights_at (l : t option list) (v : t) : view = { l; p = 4Z; f = 3Z; key = v }
let[@def] area_at (l : t option list) (v : t) : view = { l; p = areas_from l; f = 1Z; key = v }
let[@def] by_area (l : t option list) : bool = number_at l 2Z = 1Z
let[@def] place_why (l : t option list) (v : t) : t = or_else (why (heights_at l v) 2Z) (if by_area l then why (area_at l v) 0Z else 0Z)
let[@def] weighs (l : t option list) (v : t) : t = if by_area l then seen (area_at l v) 0Z else 1Z
(* Over the watersheds from [v] on: how many places count, the sum of the heights by their weights, the sum of the weights, and the first reason. *)
let[@def] rec places_known (l : t option list) (v : t) (w : t) : t = if w < v then 0Z else places_known l (v + 1Z) w + (if place_why l v = 0Z then 1Z else 0Z)
[@@decreases if w < v then 0Z else w - v + 1Z]
let[@def] rec sum_heights (l : t option list) (v : t) (w : t) : t = if w < v then 0Z else sum_heights l (v + 1Z) w + (if place_why l v = 0Z then weighs l v * seen (heights_at l v) 2Z else 0Z)
[@@decreases if w < v then 0Z else w - v + 1Z]
let[@def] rec sum_weights (l : t option list) (v : t) (w : t) : t = if w < v then 0Z else sum_weights l (v + 1Z) w + (if place_why l v = 0Z then weighs l v else 0Z)
[@@decreases if w < v then 0Z else w - v + 1Z]
let[@def] rec place_lost (l : t option list) (v : t) (w : t) : t = if w < v then 0Z else if place_why l v <> 0Z then place_why l v else place_lost l (v + 1Z) w
[@@decreases if w < v then 0Z else w - v + 1Z]
let[@def] mean_why (l : t option list) : t =
  let w = number_at l 3Z in
  or_else (if number_at l 1Z = 1Z && 1Z <= places_known l 1Z w then 0Z else place_lost l 1Z w) (if sum_weights l 1Z w = 0Z then 5Z else 0Z)
let[@def] rec heights_say (l : t option list) (v : t) (a : t list) (o : t) : bool =
  let w = number_at l 3Z in
  if w < v then size a = o
  else
    let x = heights_at l v in let lo = seen x 0Z in let hi = seen x 1Z in let d = sum_weights l 1Z w in
    is_figure a o (or_else (why x 1Z) (or_else (why x 0Z) (if hi < lo then 5Z else 0Z))) (hi - lo)
    && is_quotient a (o + 2Z) (or_else (why x 2Z) (mean_why l)) (d * seen x 2Z - sum_heights l 1Z w) d && heights_say l (v + 1Z) a (o + 4Z)
[@@decreases if number_at l 3Z < v then 0Z else number_at l 3Z - v + 1Z]
let[@def] tehsil_says (l : t option list) (a : t list) : bool =
  let w = number_at l 3Z in
  is_quotient a 1Z (mean_why l) (sum_heights l 1Z w) (sum_weights l 1Z w) && out a 3Z = places_known l 1Z w && out a 4Z = w && heights_say l 1Z a 5Z

(* {2 Section 6}  Our villages stand from place 2 up to the number of lines, and each line of the source is a village and, behind it, its gram panchayat. *)

let[@def] ours_end (l : t option list) : t = 2Z + number_at l 1Z
let[@def] is_ours (l : t option list) (v : t) : bool = 1Z <= v && comes_again l v 2Z (ours_end l)
(* From the line at place [i] on: some has this village and this gram panchayat, some has the village and any known one, some has the gram panchayat and one
   of our villages. *)
let[@def] rec has_line (l : t option list) (i : t) (v : t) (g : t) : bool = i + 1Z < amount l && ((number_at l i = v && number_at l (i + 1Z) = g) || has_line l (i + 2Z) v g)
[@@decreases if i < amount l then amount l - i else 0Z]
let[@def] rec has_gp (l : t option list) (i : t) (v : t) : bool = i + 1Z < amount l && ((number_at l i = v && 1Z <= number_at l (i + 1Z)) || has_gp l (i + 2Z) v)
[@@decreases if i < amount l then amount l - i else 0Z]
let[@def] rec is_our_gp (l : t option list) (i : t) (g : t) : bool = i + 1Z < amount l && ((number_at l (i + 1Z) = g && is_ours l (number_at l i)) || is_our_gp l (i + 2Z) g)
[@@decreases if i < amount l then amount l - i else 0Z]

(* A row of the answer: its kind, a village and a gram panchayat. *)
type triple = { k : t; v : t; g : t }
let[@def] rec triples (a : t list) : triple list = match a with k :: v :: g :: rest -> { k; v; g } :: triples rest | _ -> []
let[@def] rec in_threes (a : t list) : bool = match a with [] -> true | _ :: _ :: _ :: rest -> in_threes rest | _ -> false
let[@def] row_right (l : t option list) (r : triple) : bool =
  let s = source_from l in
  if r.k = 1Z then is_ours l r.v && 1Z <= r.g && has_line l s r.v r.g
  else if r.k = 2Z then 1Z <= r.v && not (is_ours l r.v) && 1Z <= r.g && has_line l s r.v r.g && is_our_gp l s r.g
  else r.k = 3Z && is_ours l r.v && r.g = gone () && not (has_gp l s r.v)
let[@def] rec rows_right (l : t option list) (rows : triple list) : bool = match rows with [] -> true | r :: rest -> row_right l r && rows_right l rest
(* By the gram panchayat, those without one last, and by the village. No row stands twice. *)
let[@def] comes_before (r : triple) (s : triple) : bool =
  if r.g = s.g then r.v < s.v || (r.v = s.v && r.k < s.k) else r.g <> gone () && (s.g = gone () || r.g < s.g)
let[@def] rec in_order (rows : triple list) : bool = match rows with r :: rest -> (match rest with s :: _ -> comes_before r s | [] -> true) && in_order rest | [] -> true
let[@def] rec has_row (rows : triple list) (k : t) (v : t) (g : t) : bool = match rows with [] -> false | r :: rest -> (r.k = k && r.v = v && r.g = g) || has_row rest k v g
(* Each line of the source from place [i] on that asks for a row has it, and each of our villages that has no gram panchayat too. *)
let[@def] rec source_is_in (l : t option list) (i : t) (rows : triple list) : bool =
  amount l <= i + 1Z
  || (let v = number_at l i in let g = number_at l (i + 1Z) in
      (v < 1Z || g < 1Z || (if is_ours l v then has_row rows 1Z v g else not (is_our_gp l (source_from l) g) || has_row rows 2Z v g)) && source_is_in l (i + 2Z) rows)
[@@decreases if i < amount l then amount l - i else 0Z]
let[@def] rec ours_are_in (l : t option list) (i : t) (rows : triple list) : bool =
  ours_end l <= i || (let v = number_at l i in (v < 1Z || has_gp l (source_from l) v || has_row rows 3Z v (gone ())) && ours_are_in l (i + 1Z) rows)
[@@decreases if i < ours_end l then ours_end l - i else 0Z]
(* How many numbers from place [i] on are below 1. *)
let[@def] rec no_numbers (l : t option list) (i : t) : t = if ours_end l <= i then 0Z else no_numbers l (i + 1Z) + (if number_at l i < 1Z then 1Z else 0Z)
[@@decreases if i < ours_end l then ours_end l - i else 0Z]
(* Two lines from place [i] on have the village and different known gram panchayats. *)
let[@def] rec has_other (l : t option list) (i : t) (v : t) (g : t) : bool =
  i + 1Z < amount l && ((number_at l i = v && 1Z <= number_at l (i + 1Z) && number_at l (i + 1Z) <> g) || has_other l (i + 2Z) v g)
[@@decreases if i < amount l then amount l - i else 0Z]
let[@def] rec has_two_gps (l : t option list) (i : t) (v : t) : bool =
  i + 1Z < amount l && ((number_at l i = v && 1Z <= number_at l (i + 1Z) && has_other l (i + 2Z) v (number_at l (i + 1Z))) || has_two_gps l (i + 2Z) v)
[@@decreases if i < amount l then amount l - i else 0Z]
let[@def] rec in_two (l : t option list) (i : t) : t =
  if ours_end l <= i then 0Z
  else let v = number_at l i in in_two l (i + 1Z) + (if 1Z <= v && not (comes_again l v (i + 1Z) (ours_end l)) && has_two_gps l (source_from l) v then 1Z else 0Z)
[@@decreases if i < ours_end l then ours_end l - i else 0Z]
let[@def] panchayats_say (l : t option list) (a : t list) : bool =
  match a with
  | _ :: missing :: two :: more ->
    let rows = triples more in
    missing = no_numbers l 2Z && two = in_two l 2Z && in_threes more && rows_right l rows && in_order rows && source_is_in l (source_from l) rows && ours_are_in l 2Z rows
  | _ -> false

(* {1 All sections} *)

let[@def] answer_says (l : t option list) (a : t list) : bool =
  let kind = number_at l 0Z in
  out a 0Z = 0Z
  && (if kind = 3Z then watersheds_say l 6Z a 1Z else if kind = 4Z then flags_say l 1Z a 1Z else if kind = 5Z then tehsil_says l a else panchayats_say l a)
