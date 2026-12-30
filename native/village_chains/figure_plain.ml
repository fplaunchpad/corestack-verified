(* The words of the laws in figure_laws.ml, which are about how the final figures lie: [a] are the numbers of an answer, and [o] is a place of it. *)
open Bigint
open Plain
open Plain_answers

(* The figure at place [o] is missing, or lies in the range; and a number that is never missing does. *)
let[@def] lies (a : t list) (o : t) (low : t) (high : t) : bool = out a o = gone () || (low <= out a o && out a o <= high)
let[@def] is_within (a : t list) (o : t) (low : t) (high : t) : bool = low <= out a o && out a o <= high
(* The figure at place [o] over [n] numbers of which [k] are known is there: with [gaps] = 1 exactly when one of them is known, and else exactly when all are. *)
let[@def] there_by (a : t list) (o : t) (gaps : t) (n : t) (k : t) : bool = if 1Z <= k && (gaps = 1Z || k = n) then out a (o + 1Z) = 0Z else out a (o + 1Z) <> 0Z
(* The place of line [i], from 0 on, of the lines that begin at [p]. *)
let[@def] rec line_at (l : t option list) (p : t) (g : t) (h : t) (i : t) : t = if i <= 0Z then p else behind_line l (line_at l p g h (i - 1Z)) g h
[@@decreases if i < 0Z then 0Z else i]
(* At place [i] stands a known value in the range, or M and one of the reasons from [least] to [most]. *)
let[@def] fits (l : t option list) (i : t) (low : t) (high : t) (least : t) (most : t) : bool =
  let r = number_at l (i + 1Z) in (r = 0Z && low <= number_at l i && number_at l i <= high) || (least <= r && r <= most && number_at l i = gone ())

(* {1 In plain comparisons and sums}  These words say once more, and apart from the second statement, what a figure is made of. Of its words they use only those on
   where a table, a line and a value stand, which group a record is in, and which list a village is in. *)

let[@def] compares (op : t) (v : t) (limit : t) : bool =
  if op = 1Z then v = limit else if op = 2Z then v <> limit else if op = 3Z then limit < v else if op = 4Z then v < limit else if op = 5Z then limit <= v else v <= limit
(* One cell at place [i], a value and its reason: whether it is missing, when with [absent] = 1 one without a line is 0. *)
let[@def] is_open (l : t option list) (i : t) (absent : t) : bool = number_at l (i + 1Z) <> 0Z && not (absent = 1Z && number_at l (i + 1Z) = 2Z)
let[@def] rec none_open (l : t option list) (i : t) (n : t) (absent : t) : bool = n <= 0Z || (not (is_open l i absent) && none_open l (i + 2Z) (n - 1Z) absent)
[@@decreases if n <= 0Z then 0Z else n]
(* The sum of the known ones of [n] cells from place [i] on. *)
let[@def] rec cells_sum (l : t option list) (i : t) (n : t) : t = if n <= 0Z then 0Z else (if number_at l (i + 1Z) = 0Z then number_at l i else 0Z) + cells_sum l (i + 2Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* The sum of the known households of group [g], over [m] records from the one at place [q] on, whose cell stands at [i]. *)
let[@def] rec group_sum (l : t option list) (g : t) (q : t) (i : t) (m : t) : t =
  if m <= 0Z then 0Z else (if group_of l q = g && number_at l (i + 1Z) = 0Z then number_at l i else 0Z) + group_sum l g (behind_line l q 0Z 2Z) (i + 2Z) (m - 1Z)
[@@decreases if m <= 0Z then 0Z else m]
(* 319. The table of the lists stands behind that of the villages asked for, and the table of the data behind it. *)
let[@def] list_at (l : t option list) (w : t) : view = { l; p = behind_table l 10Z 1Z 0Z; g = 1Z; h = 1Z; key = w }
let[@def] data_at (l : t option list) (key : t) : view = { l; p = behind_table l (behind_table l 10Z 1Z 0Z) 1Z 1Z; g = 1Z + 2Z * number_at l 9Z; h = 0Z; key }
(* Value [j], from 0 on, of a key is known: all its lines have the same reason, 0, and the same value. *)
let[@def] has_value (l : t option list) (key : t) (j : t) : bool = let d = data_at l key in why d (2Z * j + 2Z) = 0Z && seen d (2Z * j + 2Z) = 0Z && why d (2Z * j + 1Z) <> 3Z
let[@def] value_of (l : t option list) (key : t) (j : t) : t = seen (data_at l key) (2Z * j + 1Z)
(* Of the values [j] up to and without [n] of watershed [w]: how many count as known, and the sum of the known ones. *)
let[@def] rec values_there (l : t option list) (w : t) (j : t) (n : t) : t =
  if n <= j then 0Z else (if has_value l w j || (number_at l 7Z = 1Z && why (data_at l w) (2Z * j + 2Z) = 2Z) then 1Z else 0Z) + values_there l w (j + 1Z) n
[@@decreases if j < n then n - j else 0Z]
let[@def] rec values_sum (l : t option list) (w : t) (j : t) (n : t) : t = if n <= j then 0Z else (if has_value l w j then value_of l w j else 0Z) + values_sum l w (j + 1Z) n
[@@decreases if j < n then n - j else 0Z]
(* Of the watersheds from [w] on whose known list has the village [x]: how many there are, how many have a mark in the answer that is there, and how many the mark 1. *)
let[@def] rec votes (l : t option list) (a : t list) (x : t) (what : t) (w : t) : t =
  if number_at l 8Z < w then 0Z else (if lists (list_at l w) x && (what = 1Z || (out a (2Z * w) = 0Z && (what = 2Z || out a (2Z * w - 1Z) = 1Z))) then 1Z else 0Z) + votes l a x what (w + 1Z)
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
