(* The answers a second time: which number stands at which place of the answer to an accepted line. Nothing of the definition is used here. [i] and [p] are places
   of the line and [o] is one of the answer. Table 1 has its lines from place 8 on. *)
open Bigint
open Plain
open Plain_texts

let[@def transparent] yes (b : bool) : t = if b then 1Z else 0Z

(* {1 Sections 3, 7, 8, 9, 13 and 14}  Each line of table 1 has its own numbers. *)

let[@def] blank_at (l : t option list) (i : t) : t = if number_at l i = gone () then 4Z else 0Z

(* [7 l]: r, z and t of each watershed. The score and the flag. *)
let[@def] fish_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  let limit = number_at l 1Z in let reason = or_else (blank_at l p) (or_else (blank_at l (p + 1Z)) (blank_at l (p + 2Z))) in
  let rabi = limit < number_at l p in let zaid = limit < number_at l (p + 1Z) in let falls = number_at l (p + 2Z) = -1Z in
  is_figure a o reason (if falls then (if rabi && zaid then 67Z else if rabi then 34Z else if zaid then 33Z else 0Z) else if rabi && zaid then 100Z else if rabi then 67Z else if zaid then 66Z else 33Z)
  && is_figure a (o + 2Z) reason (yes (rabi && zaid && not falls))

(* One of the classes, its reason and its score. *)
let[@def] class_says (reason : t) (class_ : t) (a : t list) (o : t) : bool = is_figure a o reason class_ && out a (o + 2Z) = (if reason <> 0Z then gone () else if class_ = 1Z then 100Z else if class_ = 2Z then 66Z else 33Z)
(* [8 use low high top]: a number and a name. *)
let[@def] number_class (l : t option list) (v : t) : t =
  let low = number_at l 2Z in let high = number_at l 3Z in if low <= v && (v < high || (v = high && number_at l 4Z = 1Z)) then 2Z else if v < low then 3Z else 1Z
let[@def] topic_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  let use = number_at l 1Z in let v = number_at l p in let name = named_class l (p + 1Z) in
  if use = 1Z || (use = 2Z && name = 0Z) then class_says (blank_at l p) (number_class l v) a o else class_says (if name = 0Z then 4Z else if name = -1Z then 6Z else 0Z) name a o
(* [9 le lh]: e and h. *)
let[@def] school_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  let e = number_at l p - number_at l 1Z in let h = number_at l (p + 1Z) - number_at l 2Z in
  class_says (or_else (blank_at l p) (blank_at l (p + 1Z))) (if e < 0Z && h < 0Z then 1Z else if 0Z < e && 0Z < h then 3Z else 2Z) a o

(* [13]: four groups. Which of the classes, its reason, and each group. *)
let[@def] is_group (l : t option list) (i : t) : bool = 1Z <= number_at l i
let[@def] group_flag (l : t option list) (i : t) : t = if number_at l i = gone () then gone () else yes (is_group l i)
let[@def] mixed_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  let one = is_group l p in let two = is_group l (p + 1Z) in let three = is_group l (p + 2Z) in let four = is_group l (p + 3Z) in
  let several = (one && (two || three || four)) || (two && (three || four)) || (three && four) in
  let blank = number_at l p = gone () || number_at l (p + 1Z) = gone () || number_at l (p + 2Z) = gone () || number_at l (p + 3Z) = gone () in
  is_figure a o (if several then 0Z else if blank then 4Z else if one || two || three || four then 0Z else 5Z) (if several then 2Z else 1Z)
  && out a (o + 2Z) = group_flag l p && out a (o + 3Z) = group_flag l (p + 1Z) && out a (o + 4Z) = group_flag l (p + 2Z) && out a (o + 5Z) = group_flag l (p + 3Z)

(* [14]: an area. An acre is 4,840 square yards of 0.9144 m: the area is out * 4,840 * 9,144 * 9,144 / 10,000 / 100,000,000 m2, and also out * 10,000 m2. *)
let[@def] area_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  is_quotient a o (blank_at l p) (number_at l p * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z) && is_quotient a (o + 2Z) (blank_at l p) (number_at l p) 10_000Z

(* [3]: a stamp and a kind. The year, its reason and the kind. *)
let[@def] work_says (l : t option list) (p : t) (a : t list) (o : t) : bool = is_figure a o (why_year l p) (stamp_day l p).year && out a (o + 2Z) = work_kind l (behind_bag l p) 1Z

(* How many numbers each line gets, and what they are. *)
let[@def] wide (kind : t) : t = if kind = 13Z then 6Z else if kind = 7Z || kind = 14Z then 4Z else 3Z
let[@def] line_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  let kind = number_at l 0Z in
  if kind = 3Z then work_says l p a o else if kind = 7Z then fish_says l p a o else if kind = 8Z then topic_says l p a o else if kind = 9Z then school_says l p a o else if kind = 13Z then mixed_says l p a o else area_says l p a o
let[@def] rec lines_say (l : t option list) (p : t) (m : t) (a : t list) (o : t) : bool =
  let kind = number_at l 0Z in if m <= 0Z then size a = o else line_says l p a o && lines_say l (behind_line l p (numbers_in kind 1Z) (bags_in kind 1Z)) (m - 1Z) a (o + wide kind)
[@@decreases if m < 0Z then 0Z else m]

(* {1 Section 4}  [4 from to put take gaps] and the periods, five numbers each. Six numbers for each season. *)

(* The day is in the season of year [y]: 0 kharif, 1 rabi, 2 zaid. *)
let[@def] in_season (y : t) (s : t) (x : day) : bool =
  if s = 0Z then x.year = y && 7Z <= x.month && x.month <= 10Z
  else if s = 1Z then (x.year = y && 11Z <= x.month) || (x.year = y + 1Z && x.month <= 2Z)
  else x.year = y + 1Z && 3Z <= x.month && x.month <= 6Z
let[@def] season_days (y : t) (s : t) : t = if s = 0Z then 31Z + 31Z + 30Z + 31Z else if s = 1Z then 30Z + 31Z + 31Z + (if is_long_year (y + 1Z) then 29Z else 28Z) else 31Z + 30Z + 31Z + 30Z
(* Of [n] days in a row from [x] on, how many are in the season. *)
let[@def] rec days_in (y : t) (s : t) (x : day) (n : t) : t = if n <= 0Z then 0Z else yes (in_season y s x) + days_in y s (next_day x) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] days_of (l : t option list) (y : t) (s : t) (p : t) : t = days_in y s (day_at l p) (number_at l (p + 3Z))
(* Whole days are shared out when put is days and take is sum. *)
let[@def] shares_out (l : t option list) : bool = number_at l 3Z = 1Z && number_at l 4Z = 0Z
let[@def] is_place (l : t option list) (y : t) (s : t) (p : t) : bool = if shares_out l then 1Z <= days_of l y s p else in_season y s (day_at l p)
(* A number that each length from 1 to 31 divides. *)
let[@def] common_length (u : unit) : t = 72_201_776_446_800Z
(* What the period at place [p] adds: [what] is 1 for the places, 2 the known ones, 3 the sum, which is in parts of [common_length] when days are shared out, and 4
   the days of the season with a known value. *)
let[@def] adds (l : t option list) (y : t) (s : t) (what : t) (p : t) : t =
  let v = number_at l (p + 4Z) in let there = v <> gone () in
  if what = 4Z then (if there then days_of l y s p else 0Z)
  else if not (is_place l y s p) then 0Z
  else if what = 1Z then 1Z
  else if what = 2Z then yes there
  else if not there then 0Z
  else if shares_out l then v * (days_of l y s p * (common_length () / number_at l (p + 3Z)))
  else v
let[@def] rec added (l : t option list) (y : t) (s : t) (what : t) (p : t) (m : t) : t = if m <= 0Z then 0Z else added l y s what (p + 5Z) (m - 1Z) + adds l y s what p
[@@decreases if m < 0Z then 0Z else m]
(* The known value of the last place that has one, [v] when none of the [m] periods from place [p] on has. *)
let[@def] rec last_value (l : t option list) (y : t) (s : t) (p : t) (m : t) (v : t) : t =
  if m <= 0Z then v else last_value l y s (p + 5Z) (m - 1Z) (if is_place l y s p && number_at l (p + 4Z) <> gone () then number_at l (p + 4Z) else v)
[@@decreases if m < 0Z then 0Z else m]
let[@def] season_says (l : t option list) (y : t) (s : t) (a : t list) (o : t) : bool =
  let m = number_at l 7Z in let sum (what : t) = added l y s what 8Z m in let reason = why_gaps (number_at l 5Z) (sum 1Z) (sum 2Z) 4Z in
  (if number_at l 4Z = 1Z then is_figure a o reason (last_value l y s 8Z m 0Z) else is_quotient a o reason (sum 3Z) (if shares_out l then common_length () else 1Z))
  && out a (o + 2Z) = sum 2Z && out a (o + 3Z) = sum 1Z && out a (o + 4Z) = sum 4Z && out a (o + 5Z) = season_days y s
let[@def] rec seasons_say (l : t option list) (y : t) (s : t) (a : t list) (o : t) : bool =
  if number_at l 2Z < y then size a = o else season_says l y s a o && (if s = 2Z then seasons_say l (y + 1Z) 0Z a (o + 6Z) else 0Z <= s && s < 2Z && seasons_say l y (s + 1Z) a (o + 6Z))
[@@decreases if number_at l 2Z < y then 0Z else 3Z * (number_at l 2Z - y) + (if s < 0Z || 2Z < s then 3Z else 3Z - s)]

(* {1 Section 5}  [5 la lb need gaps], the rows, a number each, and the census: a village, p, a and b. The answer has: 1 rows without a number; from 2 on a figure
   each for the marked villages, their people, the first group, the second and the others; 12 and 13 how many levels are known, and of how many; and from 14 on for each
   village its number and its level. *)

let[@def] rec none_before (l : t option list) (v : t) (i : t) : bool = i <= 8Z || (number_at l (i - 1Z) <> v && none_before l v (i - 1Z))
[@@decreases if i <= 8Z then 0Z else i]
(* The row at place [i] is that of a village that comes for the first time. *)
let[@def] is_new (l : t option list) (i : t) : bool = 1Z <= number_at l i && none_before l (number_at l i) i
let[@def] census (l : t option list) (i : t) : view = { l; p = second l; g = 4Z; h = 0Z; key = number_at l i }
let[@def] why_level (l : t option list) (i : t) : t =
  let v = census l i in or_else (why v 1Z) (or_else (why v 2Z) (or_else (why v 3Z) (if seen v 1Z = 0Z || seen v 1Z < seen v 2Z + seen v 3Z then 5Z else 0Z)))
(* The share of [part] in [whole] is above the limit, which is in hundredths of a percent. *)
let[@def] is_above (limit : t) (part : t) (whole : t) : bool = limit * whole < part * 10_000Z
let[@def] level_at (l : t option list) (i : t) : t = let v = census l i in yes (is_above (number_at l 1Z) (seen v 2Z) (seen v 1Z)) + yes (is_above (number_at l 2Z) (seen v 3Z) (seen v 1Z))
(* What the row at place [i] adds: [what] is 0 to 4 for the figures of the marked villages, 5 for the known levels and 6 for the villages. *)
let[@def] brings (l : t option list) (what : t) (i : t) : t =
  let v = census l i in let known = why_level l i = 0Z in
  if not (is_new l i) then 0Z
  else if what = 6Z then 1Z
  else if what = 5Z then yes known
  else if not known || level_at l i + number_at l 3Z < 2Z then 0Z
  else if what = 0Z then 1Z
  else if what = 4Z then seen v 1Z - (seen v 2Z + seen v 3Z)
  else seen v what
let[@def] rec brought (l : t option list) (what : t) (i : t) (stop : t) : t = if stop <= i then 0Z else brought l what (i + 1Z) stop + brings l what i
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec first_gap (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else if is_new l i && why_level l i <> 0Z then why_level l i else first_gap l (i + 1Z) stop
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec no_number (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else no_number l (i + 1Z) stop + yes (number_at l i <= 0Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec levels_say (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : bool =
  if stop <= i then size a = o
  else if is_new l i then out a o = number_at l i && is_figure a (o + 1Z) (why_level l i) (level_at l i) && levels_say l (i + 1Z) stop a (o + 3Z)
  else levels_say l (i + 1Z) stop a o
[@@decreases if i < stop then stop - i else 0Z]
let[@def] villages_say (l : t option list) (a : t list) : bool =
  let stop = 8Z + number_at l 7Z in let sum (what : t) = brought l what 8Z stop in let reason = why_gaps (number_at l 4Z) (sum 6Z) (sum 5Z) (first_gap l 8Z stop) in
  out a 1Z = no_number l 8Z stop && is_figure a 2Z reason (sum 0Z) && is_figure a 4Z reason (sum 1Z) && is_figure a 6Z reason (sum 2Z) && is_figure a 8Z reason (sum 3Z) && is_figure a 10Z reason (sum 4Z)
  && out a 12Z = sum 5Z && out a 13Z = sum 6Z && levels_say l 8Z stop a 14Z

(* {1 Section 6}  [6 W gaps], the villages that are asked for, the lists of the watersheds and their marks. The answer has: 1, 2 and 3 how many villages have 1, 0
   and M; 4 how many watersheds have no known list; and from 5 on for each village its figure, k and n. *)

let[@def] list_of (l : t option list) (w : t) : view = { l; p = second l; g = 1Z; h = 1Z; key = w }
let[@def] mark_of (l : t option list) (w : t) : view = { l; p = third l; g = 2Z; h = 0Z; key = w }
(* Of the watersheds from [w] to [last] that list the village [x]: how many there are, how many have a known mark, and how many the mark 1. *)
let[@def] tells (l : t option list) (x : t) (what : t) (w : t) : t =
  let known = why (mark_of l w) 1Z = 0Z in yes (lists (list_of l w) x && (what = 1Z || (known && (what = 2Z || seen (mark_of l w) 1Z = 1Z))))
let[@def] rec told (l : t option list) (x : t) (what : t) (w : t) (last : t) : t = if last < w then 0Z else told l x what (w + 1Z) last + tells l x what w
[@@decreases if w <= last then last - w + 1Z else 0Z]
let[@def] rec first_unmarked (l : t option list) (x : t) (w : t) (last : t) : t =
  if last < w then 0Z else if lists (list_of l w) x && why (mark_of l w) 1Z <> 0Z then why (mark_of l w) 1Z else first_unmarked l x (w + 1Z) last
[@@decreases if w <= last then last - w + 1Z else 0Z]
let[@def] why_mark (l : t option list) (x : t) : t = let last = number_at l 1Z in why_gaps (number_at l 2Z) (told l x 1Z 1Z last) (told l x 2Z 1Z last) (first_unmarked l x 1Z last)
let[@def] mark_said (l : t option list) (x : t) : t = if why_mark l x <> 0Z then gone () else yes (1Z <= told l x 3Z 1Z (number_at l 1Z))
let[@def] rec how_many_say (l : t option list) (v : t) (i : t) (stop : t) : t = if stop <= i then 0Z else how_many_say l v (i + 1Z) stop + yes (mark_said l (number_at l i) = v)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec not_listed (l : t option list) (w : t) (last : t) : t = if last < w then 0Z else not_listed l (w + 1Z) last + yes (not (is_listed (list_of l w)))
[@@decreases if w <= last then last - w + 1Z else 0Z]
let[@def] rec each_says (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : bool =
  if stop <= i then size a = o
  else
    let x = number_at l i in let last = number_at l 1Z in
    out a o = mark_said l x && out a (o + 1Z) = why_mark l x && out a (o + 2Z) = told l x 2Z 1Z last && out a (o + 3Z) = told l x 1Z 1Z last && each_says l (i + 1Z) stop a (o + 4Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] marks_say (l : t option list) (a : t list) : bool =
  let stop = 8Z + number_at l 7Z in
  out a 1Z = how_many_say l 1Z 8Z stop && out a 2Z = how_many_say l 0Z 8Z stop && out a 3Z = how_many_say l (gone ()) 8Z stop && out a 4Z = not_listed l 1Z (number_at l 1Z) && each_says l 8Z stop a 5Z

(* {1 Section 10}  [10] and the records. The answer has: 1 how many groups there are; for each record the number of its group; and for each group its first record. *)

(* Of [m] records from place [q] on some is in the group of the record at place [p]. *)
let[@def] rec comes_later (l : t option list) (p : t) (q : t) (m : t) : bool = 0Z < m && (records_compared l p q = 0Z || comes_later l p (behind_line l q 0Z 2Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
(* How many groups the [m] records from place [q] on have; and how many of these are before the record at place [p]. A group counts where its last record stands. *)
let[@def] rec all_groups (l : t option list) (q : t) (m : t) : t = if m <= 0Z then 0Z else let next = behind_line l q 0Z 2Z in all_groups l next (m - 1Z) + yes (not (comes_later l q next (m - 1Z)))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec groups_before (l : t option list) (p : t) (q : t) (m : t) : t =
  if m <= 0Z then 0Z else let next = behind_line l q 0Z 2Z in groups_before l p next (m - 1Z) + yes (records_compared l q p = -1Z && not (comes_later l q next (m - 1Z)))
[@@decreases if m < 0Z then 0Z else m]
let[@def] group_of (l : t option list) (p : t) : t = 1Z + groups_before l p 8Z (number_at l 7Z)
(* The first of [m] records from place [q] on that is in group [n], when that at [q] is record [k], and 0 for none. *)
let[@def] rec first_of_group (l : t option list) (n : t) (q : t) (m : t) (k : t) : t = if m <= 0Z then 0Z else if group_of l q = n then k else first_of_group l n (behind_line l q 0Z 2Z) (m - 1Z) (k + 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec numbers_say (l : t option list) (q : t) (m : t) (a : t list) (o : t) : bool = m <= 0Z || (out a o = group_of l q && numbers_say l (behind_line l q 0Z 2Z) (m - 1Z) a (o + 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec firsts_say (l : t option list) (n : t) (last : t) (a : t list) (o : t) : bool = if last < n then size a = o else out a o = first_of_group l n 8Z (number_at l 7Z) 1Z && firsts_say l (n + 1Z) last a (o + 1Z)
[@@decreases if n <= last then last - n + 1Z else 0Z]
let[@def] settlements_say (l : t option list) (a : t list) : bool = let m = number_at l 7Z in out a 1Z = all_groups l 8Z m && numbers_say l 8Z m a 2Z && firsts_say l 1Z (out a 1Z) a (2Z + m)

(* {1 Section 11}  [11 least] and the shares. The answer has three figures from 1 on, the percent of the rest, shown and over, and from 7 on for each share its place
   and its percent, the largest first. *)

(* The share at place [i] comes in front of that at [j]. M is smaller than every share. *)
let[@def] is_in_front (l : t option list) (i : t) (j : t) : bool = number_at l j < number_at l i || (number_at l i = number_at l j && i < j)
let[@def] rec in_front (l : t option list) (j : t) (i : t) (stop : t) : t = if stop <= i then 0Z else in_front l j (i + 1Z) stop + yes (is_in_front l i j)
[@@decreases if i < stop then stop - i else 0Z]
(* The first place from [i] on whose share has [r] others in front, 0 for none. *)
let[@def] rec share_behind (l : t option list) (r : t) (i : t) (stop : t) : t = if stop <= i then 0Z else if in_front l i 8Z (8Z + number_at l 7Z) = r then i else share_behind l r (i + 1Z) stop
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec shares_say (l : t option list) (r : t) (a : t list) (o : t) : bool =
  if number_at l 7Z <= r then size a = o
  else
    let i = share_behind l r 8Z (8Z + number_at l 7Z) in let v = number_at l i in
    out a o = i - 7Z && (if v = gone () then out a (o + 1Z) = gone () else is_nearest v 100Z (out a (o + 1Z))) && shares_say l (r + 1Z) a (o + 2Z)
[@@decreases if r < number_at l 7Z then number_at l 7Z - r else 0Z]
let[@def] rec all_shares (l : t option list) (i : t) (stop : t) : t = if stop <= i then 0Z else all_shares l (i + 1Z) stop + number_at l i
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rest_says (l : t option list) (a : t list) : bool =
  let n = number_at l 7Z in let least = number_at l 1Z in let sum = all_shares l 8Z (8Z + n) in let reason = if n = 0Z then 5Z else if is_among l (gone ()) 8Z (8Z + n) then 4Z else 0Z in
  is_quotient a 1Z reason (1_000_000Z - sum) 100Z && is_figure a 3Z reason (yes (sum + least < 1_000_000Z)) && is_figure a 5Z reason (yes (1_000_000Z + least < sum)) && shares_say l 0Z a 7Z

(* {1 Section 12}  [12 W] and the patterns, a number, a kind and a list. The answer has the figure for all watersheds, and from 3 on one for each. *)

(* The line at place [p] is of kind 1, and lists the watershed [w]. With [w] = 0 its list does not count. *)
let[@def] is_stress_in (l : t option list) (w : t) (p : t) : bool = number_at l (p + 1Z) = 1Z && (w = 0Z || is_among l w (p + 3Z) (behind_bag l (p + 2Z)))
let[@def] rec once_more (l : t option list) (w : t) (x : t) (p : t) (m : t) : bool = 0Z < m && ((number_at l p = x && is_stress_in l w p) || once_more l w x (behind_line l p 2Z 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
(* Of [m] lines from place [p] on, how many are such and have a number that does not come once more in such a line behind. *)
let[@def] rec stresses_at (l : t option list) (w : t) (p : t) (m : t) : t =
  if m <= 0Z then 0Z else let next = behind_line l p 2Z 1Z in stresses_at l w next (m - 1Z) + yes (is_stress_in l w p && not (once_more l w (number_at l p) next (m - 1Z)))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec patterns_say (l : t option list) (w : t) (a : t list) (o : t) : bool =
  if number_at l 1Z < w then size a = o else is_figure a o (yes (number_at l 6Z = 0Z)) (stresses_at l w 8Z (line_count l 6Z)) && patterns_say l (w + 1Z) a (o + 2Z)
[@@decreases if w <= number_at l 1Z then number_at l 1Z - w + 1Z else 0Z]

(* {1 Section 15}  [15 with] and the records: side, status and out. Six numbers for each side, and then the records that are left out. *)

(* Of [m] records from place [p] on, how many are of the side, not left out, and have a status from [low] to [high]. *)
let[@def] rec with_status (l : t option list) (side : t) (low : t) (high : t) (p : t) (m : t) : t =
  if m <= 0Z then 0Z else with_status l side low high (p + 3Z) (m - 1Z) + yes (number_at l p = side && not (outside low (number_at l (p + 1Z)) high) && number_at l (p + 2Z) <> 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec outs (l : t option list) (p : t) (m : t) : t = if m <= 0Z then 0Z else outs l (p + 3Z) (m - 1Z) + yes (number_at l (p + 2Z) = 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] side_says (l : t option list) (side : t) (a : t list) (o : t) : bool =
  let as_ = number_at l 1Z in let n (low : t) (high : t) = with_status l side low high 8Z (number_at l 7Z) in
  out a o = n 1Z 1Z && out a (o + 1Z) = n 2Z (if as_ = 0Z then 2Z else if as_ = 1Z then 3Z else 5Z) && out a (o + 2Z) = n 3Z 3Z && out a (o + 3Z) = n 4Z 4Z && out a (o + 4Z) = n 5Z 5Z && out a (o + 5Z) = n (gone ()) (gone ())
let[@def] records_say (l : t option list) (a : t list) : bool = side_says l 1Z a 1Z && side_says l 2Z a 7Z && out a 13Z = outs l 8Z (number_at l 7Z) && size a = 14Z

(* {1 The answer} *)

(* [a] are the numbers of the answer to an accepted line. *)
let[@def] answer_says (l : t option list) (a : t list) : bool =
  let kind = number_at l 0Z in
  out a 0Z = 0Z
  && (if kind = 4Z then seasons_say l (number_at l 1Z) 0Z a 1Z else if kind = 5Z then villages_say l a else if kind = 6Z then marks_say l a else if kind = 10Z then settlements_say l a
      else if kind = 11Z then rest_says l a else if kind = 12Z then patterns_say l 0Z a 1Z else if kind = 15Z then records_say l a else lines_say l 8Z (number_at l 7Z) a 1Z)
