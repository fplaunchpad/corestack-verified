(* Section 2 of rule_1.md a second time: the windows, and the images of a window. *)
open Bigint
open Word_spec
open Plain
open Common_plain

(* {1 A list of windows}  Places: 1 way, 2 to 5 its numbers, 6 how windows end, 7 zone. *)

let[@def] windows_question (l : word list) : bool =
  let way = number_at l 1Z in let v (i : t) = number_at l i in
  amount l = 8Z && all_numbers l 1Z 7Z && not (outside 0Z way 3Z)
  && (way = 3Z || (v 5Z = 0Z && v 6Z = 0Z)) && (way = 1Z || way = 3Z || v 4Z = 0Z) && (way <> 2Z || v 3Z = 0Z) && not (outside 0Z (v 6Z) 2Z)
(* Some window that begins on [at], or a number of steps later but not after B, ends after day 84,005. *)
let[@def] rec some_late (at : t) (last : t) (step : t) (length : t) : bool = at <= last && 1Z <= step && (84_005Z < at + length || some_late (at + step) last step length)
[@@decreases if last < at then 0Z else last - at + 1Z]
let[@def] windows_window (l : word list) : bool =
  let way = number_at l 1Z in let v (i : t) = number_at l i in
  if way = 0Z then no_window (v 2Z) (v 3Z)
  else if way = 1Z then outside 1_970Z (v 2Z) 2_199Z || outside 1Z (v 3Z) 12Z || (1Z <= v 4Z && 26_399Z <= 12Z * v 2Z + v 3Z + v 4Z - 2Z)
  else if way = 2Z then outside 1_970Z (v 2Z) 2_198Z
  else no_window (v 2Z) (v 3Z) || outside 1Z (v 4Z) 366Z || outside 1Z (v 5Z) 366Z || (v 6Z = 1Z && some_late (v 2Z) (v 3Z) (v 4Z) (v 5Z))
let[@def] windows_size (l : word list) : bool =
  let way = number_at l 1Z in (way = 1Z && outside 1Z (number_at l 4Z) 1_000Z) || (way = 3Z && number_at l 2Z + 1_000Z * number_at l 4Z <= number_at l 3Z)

(* Answer: at place 1 how many windows, and then two values for each, window [i] from place 2 + 2 i on. *)

(* [n] months one after the other stand from place [o] on, the first is month [k]. *)
let[@def] rec months_say (k : t) (n : t) (a : t option list) (o : t) : bool = n <= 0Z || (gives a o (month_first k) && gives a (o + 1Z) (month_first k + month_long k) && months_say (k + 1Z) (n - 1Z) a (o + 2Z))
[@@decreases if n < 0Z then 0Z else n]
(* Window [i] and those behind it, up to number [n]: it begins [i] steps after A, and with cut it does not go on behind B. *)
let[@def] rec steps_say (l : word list) (i : t) (n : t) (a : t option list) : bool =
  let from = number_at l 2Z + i * number_at l 4Z in let stop = from + number_at l 5Z in
  n <= i || (gives a (2Z + 2Z * i) from && (gives a (3Z + 2Z * i) (if number_at l 6Z = 0Z && number_at l 3Z < stop then number_at l 3Z else stop) && steps_say l (i + 1Z) n a))
[@@decreases if n < i then 0Z else n - i]
let[@def] windows_say (l : word list) (a : t option list) : bool =
  let way = number_at l 1Z in let v (i : t) = number_at l i in let n = value a 1Z in
  gives a 1Z n && size a = 2Z + 2Z * n
  && (if way = 0Z then n = 1Z && gives a 2Z (v 2Z) && gives a 3Z (v 3Z)
      else if way = 1Z then n = v 4Z && months_say (12Z * v 2Z + v 3Z - 1Z) n a 2Z
      else if way = 2Z then n = 1Z && gives a 2Z (month_first (12Z * v 2Z + 6Z)) && gives a 3Z (month_first (12Z * v 2Z + 6Z) + (if month_long (12Z * v 2Z + 13Z) = 29Z then 366Z else 365Z))
      else
        let room = v 3Z - v 2Z - (if v 6Z = 2Z then v 5Z else 0Z) in  (* how long after A a window can begin *)
        0Z <= n && room < n * v 4Z && (n = 0Z || (n - 1Z) * v 4Z <= room) && steps_say l 0Z n a)
let[@def] windows_right (l : word list) (a : t option list) : bool =
  ends_right (windows_question l) [ { code = 11Z; holds_ = windows_window l }; { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = windows_size l } ] (windows_say l a) a

(* {1 The images of a window}  Places: 1 from, 2 to, 3 zone, 4 how many, and two words for each image from place 5 on. *)

(* The words are pairs of a number and a number or the mark. *)
let[@def] rec are_pairs (w : word list) : bool =
  match w with [] -> true | time :: rest -> (match time, rest with Word (Some _), Word _ :: more -> are_pairs more | _ -> false)
let[@def] rec odd_time (w : word list) : bool = match w with Word (Some time) :: _ :: rest -> outside 0Z time 10_000_000_000_000Z || odd_time rest | _ -> false
let[@def] rec number_in_window (from : t) (behind : t) (zone : t) (w : word list) : t =
  match w with Word (Some time) :: _ :: rest -> number_in_window from behind zone rest + flag (falls_in from behind zone time) | _ -> 0Z
let[@def] same_value (v : t option) (w : t option) : bool = match v, w with None, None -> true | Some v, Some w -> v = w | _ -> false
(* The images whose local day is in the window stand in [r] as they stand in the line, and nothing else. *)
let[@def] rec stand_in (from : t) (behind : t) (zone : t) (w : word list) (r : t option list) : bool =
  match w with
  | Word (Some time) :: Word v :: rest ->
    if falls_in from behind zone time then (match r with Some t :: x :: more -> t = time && same_value x v && stand_in from behind zone rest more | _ -> false) else stand_in from behind zone rest r
  | _ -> (match r with [] -> true | _ -> false)
let[@def] images_question (l : word list) : bool = all_numbers l 1Z 4Z && amount l = 5Z + 2Z * number_at l 4Z && are_pairs (words_from l 5Z)
let[@def] images_say (l : word list) (a : t option list) : bool =
  let from = number_at l 1Z in let behind = number_at l 2Z in let zone = number_at l 3Z in let w = words_from l 5Z in
  match a with _ :: n :: r -> same_value n (Some (number_in_window from behind zone w)) && stand_in from behind zone w r | _ -> false
let[@def] images_right (l : word list) (a : t option list) : bool =
  ends_right (images_question l)
    [ { code = 11Z; holds_ = no_window (number_at l 1Z) (number_at l 2Z) }; { code = 12Z; holds_ = no_zone (number_at l 3Z) }; { code = 13Z; holds_ = 100_001Z <= number_at l 4Z }; { code = 14Z; holds_ = odd_time (words_from l 5Z) } ]
    (images_say l a) a
