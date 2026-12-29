(* The rule a second time, about the words of a line and the numbers of the line that is given out for it: places, refusals and cells. Nothing of the
   definition is used here, not its types either: what a number means is said by its place alone. Number 0 is the first of a line. The laws join the two.
   plain_texts.ml has the texts, and plain_answers.ml the answers.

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

(* {1 Where a table and its lines stand}  A line of the input is [kind a b c d e] at places 0 to 5, and then three tables, the first from place 6 on. A table
   is a 0, or a 1, how many lines, and the lines. A line is [g] numbers and then [h] bags, 0, 1 or 2. A bag is M, or how many numbers and as many numbers.
   A place of -1 says that the numbers are not laid out so. *)

let[@def] behind_bag (l : t option list) (p : t) : t =
  if amount l <= p || odd_at l p then -1Z
  else if number_at l p = gone () then p + 1Z
  else if number_at l p < 0Z || amount l < p + 1Z + number_at l p then -1Z
  else p + 1Z + number_at l p
let[@def] behind_line (l : t option list) (p : t) (g : t) (h : t) : t =
  if amount l < p + g then -1Z
  else if h = 0Z then p + g
  else if h = 1Z || behind_bag l (p + g) < 0Z then behind_bag l (p + g)
  else behind_bag l (behind_bag l (p + g))
(* The place behind [m] lines of which the first begins at [p]. *)
let[@def] rec behind_lines (l : t option list) (p : t) (g : t) (h : t) (m : t) : t =
  if m <= 0Z then p else let next = behind_line l p g h in if next < 0Z then -1Z else behind_lines l next g h (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] behind_table (l : t option list) (p : t) (g : t) (h : t) : t =
  if p < 0Z || amount l <= p || odd_at l p then -1Z
  else if number_at l p = 0Z then p + 1Z
  else if number_at l p <> 1Z || amount l <= p + 1Z || odd_at l (p + 1Z) || number_at l (p + 1Z) < 0Z then -1Z
  else behind_lines l (p + 2Z) g h (number_at l (p + 1Z))

(* How many numbers and bags the lines of table 1, 2 and 3 have in each section. *)
let[@def] numbers_in (kind : t) (table : t) : t =
  if table = 3Z then (if kind = 6Z then 2Z else 1Z)
  else if table = 2Z then (if kind = 5Z then 4Z else 1Z)
  else if kind = 3Z || kind = 10Z then 0Z
  else if kind = 5Z || kind = 6Z || kind = 8Z || kind = 11Z || kind = 14Z then 1Z
  else if kind = 9Z || kind = 12Z then 2Z
  else if kind = 7Z || kind = 15Z then 3Z
  else if kind = 13Z then 4Z
  else 5Z
let[@def] bags_in (kind : t) (table : t) : t =
  if table = 3Z then 0Z else if table = 2Z then (if kind = 6Z then 1Z else 0Z) else if kind = 3Z || kind = 10Z then 2Z else if kind = 8Z || kind = 12Z then 1Z else 0Z
let[@def] second (l : t option list) : t = let kind = number_at l 0Z in behind_table l 6Z (numbers_in kind 1Z) (bags_in kind 1Z)
let[@def] third (l : t option list) : t = let kind = number_at l 0Z in behind_table l (second l) (numbers_in kind 2Z) (bags_in kind 2Z)
(* How many lines a table at place [p] has. *)
let[@def] line_count (l : t option list) (p : t) : t = if number_at l p = 0Z then 0Z else number_at l (p + 1Z)

(* {1 Which lines are a question} *)

(* Some number from place [i] up to and without [stop] is that of no character of Unicode. *)
let[@def] rec some_no_character (l : t option list) (i : t) (stop : t) : bool =
  i < stop && (outside 0Z (number_at l i) 1_114_111Z || (55_295Z < number_at l i && number_at l i < 57_344Z) || some_no_character l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* The same for the texts of [m] lines from place [p] on. The numbers of a bag stand from the place behind its first number up to the end of the bag. *)
let[@def] rec some_no_text (l : t option list) (p : t) (g : t) (h : t) (m : t) : bool =
  0Z < m
  && (let q = behind_bag l (p + g) in
      some_no_character l (p + g + 1Z) q || (h = 2Z && some_no_character l (q + 1Z) (behind_bag l q)) || some_no_text l (behind_line l p g h) g h (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] is_question (l : t option list) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in let z = third l in
  not (odd_at l 0Z) && not (outside 3Z kind 15Z)
  && (v 1Z = 0Z || not (kind = 3Z || kind = 10Z || kind = 13Z || kind = 14Z))
  && (v 2Z = 0Z || kind = 4Z || kind = 5Z || kind = 6Z || kind = 8Z || kind = 9Z)
  && ((v 3Z = 0Z && v 4Z = 0Z) || kind = 4Z || kind = 5Z || kind = 8Z) && (v 5Z = 0Z || kind = 4Z)
  && behind_table l z (numbers_in kind 3Z) (bags_in kind 3Z) = amount l
  && (v 6Z = 1Z || kind = 12Z) && (v (second l) = 0Z || kind = 5Z || kind = 6Z) && (v z = 0Z || kind = 6Z)
  && not ((kind = 3Z || kind = 8Z || kind = 10Z) && some_no_text l 8Z (numbers_in kind 1Z) (bags_in kind 1Z) (line_count l 6Z))

(* {1 The calendar}  A day is its year, month and day of the month. *)

type day = { year : t; month : t; date : t }
let[@def] is_long_year (y : t) : bool = if y mod 100Z = 0Z then y mod 400Z = 0Z else y mod 4Z = 0Z
let[@def] is_last (x : day) : bool =
  if x.month = 2Z then x.date = (if is_long_year x.year then 29Z else 28Z) else x.date = (if x.month = 4Z || x.month = 6Z || x.month = 9Z || x.month = 11Z then 30Z else 31Z)
let[@def] next_day (x : day) : day =
  if not (is_last x) then { year = x.year; month = x.month; date = x.date + 1Z } else if x.month = 12Z then { year = x.year + 1Z; month = 1Z; date = 1Z } else { year = x.year; month = x.month + 1Z; date = 1Z }
(* The month has this day. *)
let[@def] is_day (x : day) : bool =
  not (outside 1Z x.month 12Z) && 1Z <= x.date
  && (x.date <= 28Z || (x.date = 29Z && (x.month <> 2Z || is_long_year x.year)) || (x.date = 30Z && x.month <> 2Z)
      || (x.date = 31Z && (x.month = 1Z || x.month = 3Z || x.month = 5Z || x.month = 7Z || x.month = 8Z || x.month = 10Z || x.month = 12Z)))
let[@def] rec days_later (x : day) (n : t) : day = if n <= 0Z then x else days_later (next_day x) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] is_earlier (x : day) (y : day) : bool = x.year < y.year || (x.year = y.year && (x.month < y.month || (x.month = y.month && x.date < y.date)))
(* The day that stands from place [p] on. *)
let[@def] day_at (l : t option list) (p : t) : day = { year = number_at l p; month = number_at l (p + 1Z); date = number_at l (p + 2Z) }

(* {1 Why a question is refused}  Each reason alone: 11 Argument, 12 Size, 13 Range. *)

(* {2 Argument} *)

let[@def] bad_argument (l : t option list) : bool =
  let kind = number_at l 0Z in let v (i : t) = number_at l i in
  odd_at l 1Z || odd_at l 2Z || odd_at l 3Z || odd_at l 4Z || odd_at l 5Z
  || (if kind = 4Z then v 1Z <= 1_899Z || 2_201Z <= v 2Z || v 2Z < v 1Z || v 1Z + 100Z <= v 2Z || outside 0Z (v 3Z) 1Z || outside 0Z (v 4Z) 1Z || outside 0Z (v 5Z) 1Z
      else if kind = 5Z then outside 0Z (v 1Z) 10_000Z || outside 0Z (v 2Z) 10_000Z || outside 0Z (v 3Z) 1Z || outside 0Z (v 4Z) 1Z
      else if kind = 6Z then v 1Z <= 0Z || 100_001Z <= v 1Z || outside 0Z (v 2Z) 1Z
      else if kind = 7Z || kind = 11Z then v 1Z <= -1Z || 1_000_001Z <= v 1Z
      else if kind = 8Z then outside 0Z (v 1Z) 2Z || v 2Z <= -1Z || 1_000_000_001Z <= v 3Z || v 3Z < v 2Z || outside 0Z (v 4Z) 1Z
      else if kind = 9Z then v 1Z <= -1Z || 20_015_115Z <= v 1Z || v 2Z <= -1Z || 20_015_115Z <= v 2Z
      else if kind = 12Z then v 1Z <= 0Z || 100_001Z <= v 1Z
      else kind = 15Z && outside 0Z (v 1Z) 2Z)

(* {2 Size} *)

(* Of [m] lines from place [p] on some has a bag with more than [most] numbers. *)
let[@def] rec some_long (l : t option list) (p : t) (g : t) (h : t) (m : t) (most : t) : bool =
  0Z < m && ((1Z <= h && most < number_at l (p + g)) || (h = 2Z && most < number_at l (behind_bag l (p + g))) || some_long l (behind_line l p g h) g h (m - 1Z) most)
[@@decreases if m < 0Z then 0Z else m]
(* Some whole number at a place from [i] up to and without [stop] is [v]; and some stands there twice. *)
let[@def] rec stands_in (l : t option list) (v : t) (i : t) (stop : t) : bool = i < stop && ((not (odd_at l i) && number_at l i = v) || stands_in l v (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_twice (l : t option list) (i : t) (stop : t) : bool = i < stop && ((not (odd_at l i) && stands_in l (number_at l i) (i + 1Z) stop) || some_twice l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] bad_size (l : t option list) : bool =
  let kind = number_at l 0Z in let n = line_count l 6Z in let e = second l in let longest = if kind = 6Z || kind = 12Z then 100_000Z else 1_000Z in
  10_000_001Z <= n || (kind = 4Z && 10_001Z <= n) || (kind = 11Z && 1_001Z <= n) || 10_000_001Z <= line_count l e || 10_000_001Z <= line_count l (third l)
  || some_long l 8Z (numbers_in kind 1Z) (bags_in kind 1Z) n longest || some_long l (e + 2Z) (numbers_in kind 2Z) (bags_in kind 2Z) (line_count l e) longest
  || (kind = 6Z && some_twice l 8Z (8Z + n))

(* {2 Range} *)

(* What may stand in number [j] of a line, the first is 0. *)
let[@def] is_wrong (kind : t) (table : t) (j : t) (v : t) : bool =
  let gap = v = gone () in
  if kind = 4Z then (if j = 0Z then outside 1_900Z v 2_201Z else if j = 1Z then outside 1Z v 12Z else if j <= 3Z then outside 1Z v 31Z else not gap && outside (-1_000_000_000Z) v 1_000_000_000Z)
  else if kind = 5Z then (if table = 1Z then not gap && outside (-1_000_000_000Z) v 1_000_000_000Z else if j = 0Z then outside 1Z v 1_000_000_000Z else not gap && outside 0Z v 100_000_000Z)
  else if kind = 6Z then (if table = 1Z then outside 1Z v 1_000_000_000Z else if j = 0Z then v <= 0Z else not (gap || v = 0Z || v = 1Z))
  else if kind = 7Z then (if j = 2Z then not (gap || v = -1Z || v = 0Z || v = 1Z) else not gap && outside 0Z v 1_000_000Z)
  else if kind = 8Z then not gap && outside 0Z v 1_000_000_000Z
  else if kind = 9Z then not gap && outside 0Z v 20_015_114Z
  else if kind = 11Z then not gap && outside 0Z v 1_000_000Z
  else if kind = 12Z then (if j = 0Z then outside 1Z v 1_000_000_000Z else not (v = 0Z || v = 1Z))
  else if kind = 13Z then not gap && outside 0Z v 10_000_000Z
  else if kind = 14Z then not gap && outside 0Z v 100_000_000_000Z
  else if j = 0Z then not (v = 1Z || v = 2Z)
  else if j = 1Z then not (gap || v = 1Z || v = 2Z || v = 3Z || v = 4Z || v = 5Z)
  else not (v = 0Z || v = 1Z)
(* Some number at a place from [i] up to and without [stop] is wrong as number [j] and on; is no whole number; is outside. *)
let[@def] rec some_wrong (l : t option list) (i : t) (stop : t) (kind : t) (table : t) (j : t) : bool = i < stop && (is_wrong kind table j (number_at l i) || some_wrong l (i + 1Z) stop kind table (j + 1Z))
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_odd (l : t option list) (i : t) (stop : t) : bool = i < stop && (odd_at l i || some_odd l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_outside (l : t option list) (i : t) (stop : t) (low : t) (high : t) : bool = i < stop && (outside low (number_at l i) high || some_outside l (i + 1Z) stop low high)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec bad_lines (l : t option list) (p : t) (g : t) (h : t) (m : t) (kind : t) (table : t) : bool =
  0Z < m
  && (let next = behind_line l p g h in
      some_odd l p next || some_wrong l p (p + g) kind table 0Z
      || (kind = 12Z && (number_at l (p + g) = gone () || some_outside l (p + g + 1Z) next 1Z (number_at l 1Z)))
      || bad_lines l next g h (m - 1Z) kind table)
[@@decreases if m < 0Z then 0Z else m]
(* Of [m] periods from place [p] on, five numbers each, some has a first day that is none; and some begins before the one in front of it has ended. *)
let[@def] rec some_no_day (l : t option list) (p : t) (m : t) : bool = 0Z < m && (not (is_day (day_at l p)) || some_no_day l (p + 5Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec some_too_early (l : t option list) (p : t) (m : t) : bool =
  1Z < m && (is_earlier (day_at l (p + 5Z)) (days_later (day_at l p) (number_at l (p + 3Z))) || some_too_early l (p + 5Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] bad_range (l : t option list) : bool =
  let kind = number_at l 0Z in let n = line_count l 6Z in let e = second l in let z = third l in
  bad_lines l 8Z (numbers_in kind 1Z) (bags_in kind 1Z) n kind 1Z || bad_lines l (e + 2Z) (numbers_in kind 2Z) (bags_in kind 2Z) (line_count l e) kind 2Z
  || bad_lines l (z + 2Z) (numbers_in kind 3Z) (bags_in kind 3Z) (line_count l z) kind 3Z || (kind = 4Z && (some_no_day l 8Z n || some_too_early l 8Z n))

(* {2 The first reason} *)

let[@def] is_refused (l : t option list) (why : t) : bool =
  (why = 11Z && bad_argument l) || (why = 12Z && bad_size l && not (bad_argument l)) || (why = 13Z && bad_range l && not (bad_size l) && not (bad_argument l))
let[@def] is_accepted (l : t option list) : bool = not (bad_argument l || bad_size l || bad_range l)

(* {1 Cells}  A table that begins at place [p] of the line, seen from one number. *)

type view = { l : t option list; p : t; g : t; h : t; key : t }
(* The place of the last line with the key among [m] lines from place [p] on, -1 when there is none. *)
let[@def] rec last_line (l : t option list) (p : t) (g : t) (h : t) (m : t) (key : t) : t =
  if m <= 0Z then -1Z else let later = last_line l (behind_line l p g h) g h (m - 1Z) key in if 0Z <= later then later else if number_at l p = key then p else -1Z
[@@decreases if m < 0Z then 0Z else m]
let[@def] home (v : view) : t = if number_at v.l v.p = 0Z then -1Z else last_line v.l (v.p + 2Z) v.g v.h (number_at v.l (v.p + 1Z)) v.key
(* Some of [m] lines from place [p] on has the key and as number [j] another one than [x]. *)
let[@def] rec some_other (l : t option list) (p : t) (g : t) (h : t) (m : t) (key : t) (j : t) (x : t) : bool =
  0Z < m && ((number_at l p = key && number_at l (p + j) <> x) || some_other l (behind_line l p g h) g h (m - 1Z) key j x)
[@@decreases if m < 0Z then 0Z else m]
let[@def] seen (v : view) (j : t) : t = number_at v.l (home v + j)
(* The reason of a cell: 1 no layer, 2 no line, 3 differ, 4 blank, and 0 known; then the value is [seen]. *)
let[@def] why (v : view) (j : t) : t =
  if number_at v.l v.p = 0Z then 1Z
  else if home v < 0Z then 2Z
  else if some_other v.l (v.p + 2Z) v.g v.h (number_at v.l (v.p + 1Z)) v.key j (seen v j) then 3Z
  else if seen v j = gone () then 4Z
  else 0Z
(* The bags at the places [p] and [q] are the same: the same first number, and as many numbers behind it, the same in the same order. *)
let[@def] rec same_run (l : t option list) (p : t) (q : t) (n : t) : bool = n <= 0Z || (number_at l p = number_at l q && same_run l (p + 1Z) (q + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec some_other_bag (l : t option list) (p : t) (g : t) (h : t) (m : t) (key : t) (q : t) : bool =
  0Z < m && ((number_at l p = key && not (same_run l (p + g) q (behind_bag l q - q))) || some_other_bag l (behind_line l p g h) g h (m - 1Z) key q)
[@@decreases if m < 0Z then 0Z else m]
(* The bag of the key is known: its lines have the same one, and not M. *)
let[@def] is_listed (v : view) : bool =
  0Z <= home v && number_at v.l (home v + v.g) <> gone () && not (some_other_bag v.l (v.p + 2Z) v.g v.h (number_at v.l (v.p + 1Z)) v.key (home v + v.g))
let[@def] rec is_among (l : t option list) (x : t) (i : t) (stop : t) : bool = i < stop && (number_at l i = x || is_among l x (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
(* The known bag has the number [x]. *)
let[@def] lists (v : view) (x : t) : bool = is_listed v && (let q = home v + v.g in is_among v.l x (q + 1Z) (behind_bag v.l q))

(* {1 Figures of the answer}  A value at place [o] and its reason behind it. *)

let[@def] is_figure (a : t list) (o : t) (reason : t) (v : t) : bool = out a (o + 1Z) = reason && out a o = (if reason = 0Z then v else gone ())
(* [r] is the whole number nearest to p / q, a half up: p / q - 1/2 < r <= p / q + 1/2. *)
let[@def] is_nearest (p : t) (q : t) (r : t) : bool = 2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q
let[@def] is_quotient (a : t list) (o : t) (reason : t) (p : t) (q : t) : bool = out a (o + 1Z) = reason && (if reason = 0Z then is_nearest p q (out a o) else out a o = gone ())
let[@def transparent] or_else (r : t) (s : t) : t = if r = 0Z then s else r
(* Why a figure over [n] places is missing of which [k] are known, when [first] is the reason of the first missing one. [gaps] is 1 for skip. *)
let[@def transparent] why_gaps (gaps : t) (n : t) (k : t) (first : t) : t = if n = 0Z then 5Z else if k = n || (gaps = 1Z && 1Z <= k) then 0Z else first
