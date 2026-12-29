(* What all parts of the second statement use, besides plain.ml of native/watershed_texts: the order of the refusals, the words behind a place, and the calendar.
   Nothing of the definition is used. Number 0 is the first word of a line. [l] are the words of a line, and [a] the values that are given out for it. *)
open Bigint
open Word_spec
open Plain

(* {1 Refusals}  A reason, and whether it holds. The first that holds is given alone. *)

type check = { code : t; holds_ : bool }
let[@def] rec first_reason (l : check list) : t = match l with [] -> 0Z | c :: rest -> if c.holds_ then c.code else first_reason rest
(* 2 alone when the line is no question, a reason alone when it is refused, and else a 0 and what [says] speaks of. *)
let[@def] ends_right (question : bool) (reasons : check list) (says : bool) (a : t option list) : bool =
  if not question then alone a 2Z else if first_reason reasons <> 0Z then alone a (first_reason reasons) else gives a 0Z 0Z && says

(* {1 Words} *)

(* The words from place [i] on. *)
let[@def] rec words_from (l : word list) (i : t) : word list = if i <= 0Z then l else match l with [] -> [] | _ :: rest -> words_from rest (i - 1Z)
(* The words at the places from [i] on, [n] of them, are numbers. *)
let[@def] rec all_numbers (l : word list) (i : t) (n : t) : bool = n <= 0Z || (is_number l i && all_numbers l (i + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]

(* {1 The calendar}  Months are counted from January of the year 0 on, so 23,640 is January 1970 and 26,399 is December 2199. *)

let[@def] month_long (k : t) : t =
  let m = k mod 12Z in
  if m = 1Z then (let y = k / 12Z in if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z = 0Z then 29Z else 28Z)
  else if m = 3Z || m = 5Z || m = 8Z || m = 10Z then 30Z else 31Z
(* The first day of a month from January 1970 on, by going from month to month. *)
let[@def] rec month_first (k : t) : t = if k <= 23_640Z then 0Z else month_first (k - 1Z) + month_long (k - 1Z)
[@@decreases if k <= 23_640Z then 0Z else k - 23_640Z]

(* {1 Windows}  An image is in a window when its local day, counted by a clock that is [zone] minutes ahead, is one of the days of the window. *)

let[@def] local_day (zone : t) (time : t) : t = (time + zone * 60_000Z) / 86_400_000Z
let[@def] falls_in (from : t) (behind : t) (zone : t) (time : t) : bool = not (outside from (local_day zone time) (behind - 1Z))
let[@def] no_window (from : t) (behind : t) : bool = outside 0Z from 84_005Z || outside 0Z behind 84_005Z || behind < from
let[@def] no_zone (zone : t) : bool = zone <= -721Z || 841Z <= zone
