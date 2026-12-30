(* Section 8 a second time. A line is [8 319 by op limit gaps unknown absent W F], from place 10 on 1, how many villages are asked for, and the villages, and
   behind them the table of the lists and that of the data. The answer has the marks of the watersheds from 1 on, two numbers each; then how many villages have
   1, 0 and M, and how many watersheds have no known list; and then for each village its figure, k and n. *)
open Bigint
open Plain
open Plain_answers
open Ask_plain

(* {1 The two tables, seen from a key} *)

let[@def] lists_of (l : t option list) (w : t) : view = { l; p = behind_table l 10Z 1Z 0Z; g = 1Z; h = 1Z; key = w }
let[@def] data_of (l : t option list) (k : t) : view = { l; p = behind_table l (behind_table l 10Z 1Z 0Z) 1Z 1Z; g = 1Z + 2Z * number_at l 9Z; h = 0Z; key = k }
(* Why the list is missing. *)
let[@def] why_list (v : view) : t =
  if number_at v.l v.p = 0Z then 1Z else if home v < 0Z then 2Z
  else if some_other_bag v.l (v.p + 2Z) v.g v.h (number_at v.l (v.p + 1Z)) v.key (home v + v.g) then 3Z else if number_at v.l (home v + v.g) = gone () then 4Z else 0Z
(* Number [j] of the data of a key stands at the places 2 j + 1 and 2 j + 2 of its line: the value, and 0 or 4. *)
let[@def] why_datum (v : view) (j : t) : t = or_else (why v (2Z * j + 2Z)) (if seen v (2Z * j + 2Z) <> 0Z then 4Z else if why v (2Z * j + 1Z) = 3Z then 3Z else 0Z)
let[@def] is_so (op : t) (d : t) : bool = if op = 1Z then d = 0Z else if op = 2Z then d < 0Z || 0Z < d else if op = 3Z then 0Z < d else if op = 4Z then d < 0Z else if op = 5Z then 0Z <= d else d <= 0Z
let[@def] passes (l : t option list) (v : t) : bool = is_so (number_at l 3Z) (v - number_at l 4Z)

(* {1 The mark by villages}  The list has its entries from place [i] up to and without [stop]. One below 1 is no village. *)

let[@def] rec some_passes (l : t option list) (i : t) (stop : t) : bool =
  i < stop && ((let v = data_of l (number_at l i) in 0Z < number_at l i && why_datum v 0Z = 0Z && passes l (seen v 1Z)) || some_passes l (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec first_silent (l : t option list) (i : t) (stop : t) : t =
  if stop <= i then 0Z else if 0Z < number_at l i && why_datum (data_of l (number_at l i)) 0Z <> 0Z then why_datum (data_of l (number_at l i)) 0Z else first_silent l (i + 1Z) stop
[@@decreases if i < stop then stop - i else 0Z]
let[@def] list_passes (l : t option list) (w : t) : bool = let v = lists_of l w in let q = home v + v.g in some_passes l (q + 1Z) (behind_bag l q)
let[@def] why_by_villages (l : t option list) (w : t) : t =
  let v = lists_of l w in let q = home v + v.g in or_else (why_list v) (if number_at l 6Z = 1Z || list_passes l w then 0Z else first_silent l (q + 1Z) (behind_bag l q))

(* {1 The mark by works}  Its numbers are the F of the data of the watershed. *)

let[@def] lacks (l : t option list) (w : t) (j : t) : t = let r = why_datum (data_of l w) j in if r = 2Z && number_at l 7Z = 1Z then 0Z else r
let[@def] rec works_there (l : t option list) (w : t) (j : t) (n : t) : t = if n <= j then 0Z else works_there l w (j + 1Z) n + yes (lacks l w j = 0Z)
[@@decreases if j < n then n - j else 0Z]
let[@def] rec works_of (l : t option list) (w : t) (j : t) (n : t) : t = if n <= j then 0Z else works_of l w (j + 1Z) n + (if why_datum (data_of l w) j = 0Z then seen (data_of l w) (2Z * j + 1Z) else 0Z)
[@@decreases if j < n then n - j else 0Z]
let[@def] rec first_lacking (l : t option list) (w : t) (j : t) (n : t) : t = if n <= j then 0Z else if lacks l w j <> 0Z then lacks l w j else first_lacking l w (j + 1Z) n
[@@decreases if j < n then n - j else 0Z]
let[@def] why_by_works (l : t option list) (w : t) : t = let n = number_at l 9Z in why_gaps (number_at l 5Z) n (works_there l w 0Z n) (first_lacking l w 0Z n)

(* {1 The mark} *)

let[@def] why_marked (l : t option list) (w : t) : t = if number_at l 2Z = 0Z then why_by_villages l w else why_by_works l w
let[@def] is_marked (l : t option list) (w : t) : bool = if number_at l 2Z = 0Z then list_passes l w else passes l (works_of l w 0Z (number_at l 9Z))
let[@def] rec marks_given (l : t option list) (w : t) (a : t list) (o : t) : bool = number_at l 8Z < w || (is_figure a o (why_marked l w) (yes (is_marked l w)) && marks_given l (w + 1Z) a (o + 2Z))
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]

(* {1 The villages} *)

(* Of the watersheds from [w] on that list the village [x]: how many there are, how many have a known mark, and how many the mark 1. *)
let[@def] speaks (l : t option list) (x : t) (what : t) (w : t) : t = yes (lists (lists_of l w) x && (what = 1Z || (why_marked l w = 0Z && (what = 2Z || is_marked l w))))
let[@def] rec spoken (l : t option list) (x : t) (what : t) (w : t) : t = if number_at l 8Z < w then 0Z else spoken l x what (w + 1Z) + speaks l x what w
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let[@def] rec first_open (l : t option list) (x : t) (w : t) : t = if number_at l 8Z < w then 0Z else if lists (lists_of l w) x && why_marked l w <> 0Z then why_marked l w else first_open l x (w + 1Z)
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let[@def] why_village (l : t option list) (x : t) : t = why_gaps (number_at l 5Z) (spoken l x 1Z 1Z) (spoken l x 2Z 1Z) (first_open l x 1Z)
let[@def] village_mark (l : t option list) (x : t) : t = if why_village l x <> 0Z then gone () else yes (1Z <= spoken l x 3Z 1Z)
let[@def] rec with_mark (l : t option list) (v : t) (i : t) (stop : t) : t = if stop <= i then 0Z else with_mark l v (i + 1Z) stop + yes (village_mark l (number_at l i) = v)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec unlisted (l : t option list) (w : t) : t = if number_at l 8Z < w then 0Z else unlisted l (w + 1Z) + yes (not (is_listed (lists_of l w)))
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let[@def] rec each_village (l : t option list) (i : t) (stop : t) (a : t list) (o : t) : bool =
  if stop <= i then size a = o
  else
    let x = number_at l i in
    out a o = village_mark l x && out a (o + 1Z) = why_village l x && out a (o + 2Z) = spoken l x 2Z 1Z && out a (o + 3Z) = spoken l x 1Z 1Z && each_village l (i + 1Z) stop a (o + 4Z)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] marked_says (l : t option list) (a : t list) : bool =
  let stop = 12Z + number_at l 11Z in let o = 1Z + 2Z * number_at l 8Z in
  marks_given l 1Z a 1Z && out a o = with_mark l 1Z 12Z stop && out a (o + 1Z) = with_mark l 0Z 12Z stop && out a (o + 2Z) = with_mark l (gone ()) 12Z stop && out a (o + 3Z) = unlisted l 1Z
  && each_village l 12Z stop a (o + 4Z)

(* {1 The question} *)

let[@def] marked_question (l : t option list) : bool =
  let f = number_at l 9Z in let z = behind_table l (behind_table l 10Z 1Z 0Z) 1Z 1Z in
  not (odd_at l 9Z) && 0Z <= f && (number_at l 2Z <> 0Z || f = 1Z) && number_at l 10Z = 1Z && behind_table l z (1Z + 2Z * f) 0Z = amount l
let[@def] marked_argument (l : t option list) : bool =
  some_odd l 2Z 9Z || outside 0Z (number_at l 2Z) 1Z || outside 1Z (number_at l 3Z) 6Z || outside (-100_000_000_000_000Z) (number_at l 4Z) 100_000_000_000_000Z
  || outside 0Z (number_at l 5Z) 1Z || outside 0Z (number_at l 6Z) 1Z || outside 0Z (number_at l 7Z) 1Z || outside 1Z (number_at l 8Z) 100_000Z
let[@def] marked_size (l : t option list) : bool = (number_at l 2Z <> 0Z && outside 1Z (number_at l 9Z) 1_000Z) || some_twice l 12Z (12Z + number_at l 11Z)
(* Of [m] lines from place [p] on some has a key below 1. *)
let[@def] rec some_low_key (l : t option list) (p : t) (g : t) (h : t) (m : t) : bool = 0Z < m && (number_at l p <= 0Z || some_low_key l (behind_line l p g h) g h (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec some_wrong_value (l : t option list) (i : t) (stop : t) (low : t) (high : t) : bool =
  i < stop && ((if number_at l (i + 1Z) = 0Z then outside low (number_at l i) high else number_at l (i + 1Z) <> 4Z || number_at l i <> gone ()) || some_wrong_value l (i + 2Z) stop low high)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_wrong_data (l : t option list) (p : t) (g : t) (m : t) (low : t) (high : t) : bool = 0Z < m && (some_wrong_value l (p + 1Z) (p + g) low high || some_wrong_data l (behind_line l p g 0Z) g (m - 1Z) low high)
[@@decreases if m < 0Z then 0Z else m]
let[@def] marked_range (l : t option list) : bool =
  let q = number_at l 11Z in let e = behind_table l 10Z 1Z 0Z in let z = behind_table l e 1Z 1Z in let g = 1Z + 2Z * number_at l 9Z in let n = line_count l e in let m = line_count l z in
  some_odd_line l 12Z 1Z 0Z q || some_odd_line l (e + 2Z) 1Z 1Z n || some_odd_line l (z + 2Z) g 0Z m
  || some_outside l 12Z (12Z + q) 1Z 1_000_000_000Z || some_low_key l (e + 2Z) 1Z 1Z n || some_low_key l (z + 2Z) g 0Z m
  || (if number_at l 2Z = 0Z then some_wrong_data l (z + 2Z) g m (-100_000_000_000_000Z) 100_000_000_000_000Z else some_wrong_data l (z + 2Z) g m 0Z 1_000_000Z)
