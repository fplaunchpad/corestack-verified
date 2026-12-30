(* Section 6 a second time. A line is [6 322 far near le lh], and from place 6 on 1, how many villages, and the villages. A village is how many numbers, and the
   cells of the distances. 33 numbers of the answer are for one village: twenty of the ten groups, three of how far the schools are, and ten of the known distances. *)
open Bigint
open Plain
open Plain_answers
open Ask_plain

(* {1 The groups}  Each has the kinds of service from one to another, and is asked for its farthest kind or its nearest. *)

let[@def] first_class (n : t) : t =
  if n = 1Z then 1Z else if n = 2Z then 4Z else if n = 3Z then 7Z else if n = 4Z then 9Z else if n = 5Z then 12Z else if n = 6Z then 16Z else if n = 7Z then 20Z else if n = 8Z then 22Z else if n = 9Z then 23Z else 18Z
let[@def] classes (n : t) : t = if n = 5Z || n = 6Z then 4Z else if n = 1Z || n = 2Z || n = 4Z then 3Z else if n = 3Z || n = 7Z then 2Z else 1Z
let[@def] is_far (n : t) : bool = n = 1Z || n = 3Z || n = 5Z
(* The village stands from place [p] on, and kind [k] two places further than the one before it. *)
let[@def] from_class (p : t) (n : t) : t = p + 2Z * first_class n - 1Z
let[@def] to_class (p : t) (n : t) : t = from_class p n + 2Z * classes n
let[@def] known_of (l : t option list) (p : t) (n : t) : t = known_cells l (from_class p n) (to_class p n) 0Z
let[@def] why_group (l : t option list) (p : t) (n : t) : t = why_gaps (number_at l (if is_far n then 2Z else 3Z)) (classes n) (known_of l p n) (first_lack l (from_class p n) (to_class p n) 0Z)
(* Some kind from place [i] on has the distance [d]; and some is further away than [d], or nearer. *)
let[@def] rec some_at (l : t option list) (i : t) (stop : t) (d : t) : bool = i < stop && ((number_at l (i + 1Z) = 0Z && number_at l i = d) || some_at l (i + 2Z) stop d)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] rec some_past (far : bool) (l : t option list) (i : t) (stop : t) (d : t) : bool = i < stop && ((number_at l (i + 1Z) = 0Z && (if far then d < number_at l i else number_at l i < d)) || some_past far l (i + 2Z) stop d)
[@@decreases if i < stop then stop - i else 0Z]
let[@def] group_says (l : t option list) (p : t) (n : t) (a : t list) (o : t) : bool =
  out a (o + 1Z) = why_group l p n
  && (if out a (o + 1Z) <> 0Z then out a o = gone () else some_at l (from_class p n) (to_class p n) (out a o) && not (some_past (is_far n) l (from_class p n) (to_class p n) (out a o)))
let[@def] rec groups_say (l : t option list) (p : t) (n : t) (a : t list) (o : t) : bool = 10Z < n || (group_says l p n a o && groups_say l p (n + 1Z) a (o + 2Z))
[@@decreases if n <= 10Z then 11Z - n else 0Z]
let[@def] rec numbers_known (l : t option list) (p : t) (n : t) (a : t list) (o : t) : bool = 10Z < n || (out a o = known_of l p n && numbers_known l p (n + 1Z) a (o + 1Z))
[@@decreases if n <= 10Z then 11Z - n else 0Z]
(* One of the three classes, by the two distances that are given out in front of it. *)
let[@def] near_or_far (e : t) (h : t) : t = if e < 0Z && h < 0Z then 1Z else if 0Z < e && 0Z < h then 3Z else 2Z
let[@def] service_says (l : t option list) (p : t) (a : t list) (o : t) : bool =
  groups_say l p 1Z a o && class_says (or_else (why_group l p 1Z) (why_group l p 2Z)) (near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z)) a (o + 20Z) && numbers_known l p 1Z a (o + 23Z)
let[@def] rec services_say (l : t option list) (p : t) (m : t) (a : t list) (o : t) : bool = if m <= 0Z then size a = o else service_says l p a o && services_say l (behind_line l p 0Z 1Z) (m - 1Z) a (o + 33Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] reach_says (l : t option list) (a : t list) : bool = services_say l 8Z (number_at l 7Z) a 1Z

(* {1 The question} *)

let[@def] rec some_unpaired (l : t option list) (p : t) (m : t) : bool = 0Z < m && (number_at l p = gone () || number_at l p mod 2Z <> 0Z || some_unpaired l (behind_line l p 0Z 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] reach_question (l : t option list) : bool = number_at l 6Z = 1Z && behind_table l 6Z 0Z 1Z = amount l && not (some_unpaired l 8Z (number_at l 7Z))
let[@def] reach_argument (l : t option list) : bool =
  some_odd l 2Z 6Z || outside 0Z (number_at l 2Z) 1Z || outside 0Z (number_at l 3Z) 1Z || outside 0Z (number_at l 4Z) 20_015_114_000Z || outside 0Z (number_at l 5Z) 20_015_114_000Z
(* Some village has not 23 distances. *)
let[@def] rec some_other_length (l : t option list) (p : t) (m : t) : bool = 0Z < m && (number_at l p <> 46Z || some_other_length l (behind_line l p 0Z 1Z) (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] reach_size (l : t option list) : bool = let m = number_at l 7Z in m <= 0Z || 100_001Z <= m || some_other_length l 8Z m
let[@def] rec some_wrong_distance (l : t option list) (p : t) (m : t) : bool = 0Z < m && (let next = behind_line l p 0Z 1Z in some_wrong_cell l (p + 1Z) next 0Z 20_015_114_000Z || some_wrong_distance l next (m - 1Z))
[@@decreases if m < 0Z then 0Z else m]
let[@def] reach_range (l : t option list) : bool = some_odd_line l 8Z 0Z 1Z (number_at l 7Z) || some_wrong_distance l 8Z (number_at l 7Z)
