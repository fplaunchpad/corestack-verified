(* Sections 1 and 2 of rule_1.md: ranges, the calendar, windows, and the images of a window. Definition. Most of it is also the code. *)
open Bigint
open Word_spec
open Cell_spec

(* {1 Ranges}  A day is the days since 1 January 1970, and day 84,005 is 31 December 2199. A time is the milliseconds since the beginning of day 0. *)

let[@def] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] is_day (d : t) : bool = from_to 0Z d 84_005Z
let[@def] is_time (t : t) : bool = from_to 0Z t 10_000_000_000_000Z
let[@def] is_zone (z : t) : bool = from_to (-720Z) z 840Z
let[@def] is_factor (a : t) : bool = from_to 1Z a 100_000Z

(* {1 The calendar}  Months are counted: month [k] is month k mod 12 + 1 of year k / 12. *)

let[@def] is_leap (y : t) : bool = (y mod 4Z = 0Z && y mod 100Z <> 0Z) || y mod 400Z = 0Z
(* The days from 1 January 1970 up to 1 January of year [y]: 365 for each year, and one for each leap year between. The years up to 1969 have 492 that can be
   divided by 4, 19 by 100 and 4 by 400. *)
let[@def] year_start (y : t) : t = 365Z * (y - 1_970Z) + ((y - 1Z) / 4Z - 492Z) - ((y - 1Z) / 100Z - 19Z) + ((y - 1Z) / 400Z - 4Z)
(* The days of a year before its month [m]. *)
let[@def] days_before (y : t) (m : t) : t =
  let e = if is_leap y then 1Z else 0Z in
  if m <= 1Z then 0Z else if m = 2Z then 31Z else if m = 3Z then 59Z + e else if m = 4Z then 90Z + e else if m = 5Z then 120Z + e else if m = 6Z then 151Z + e else if m = 7Z then 181Z + e
  else if m = 8Z then 212Z + e else if m = 9Z then 243Z + e else if m = 10Z then 273Z + e else if m = 11Z then 304Z + e else 334Z + e
let[@def] count_of (y : t) (m : t) : t = 12Z * y + m - 1Z
(* The first day of month [k]. *)
let[@def] month_start (k : t) : t = year_start (k / 12Z) + days_before (k / 12Z) (k mod 12Z + 1Z)

(* {1 Windows}  The first day, and the day behind the last one. *)

type window = { from : t; behind : t }
let[@def] is_window (w : window) : bool = is_day w.from && is_day w.behind && w.from <= w.behind
let[@def] is_in (zone : t) (w : window) (t : t) : bool = w.from * 86_400_000Z - zone * 60_000Z <= t && t < w.behind * 86_400_000Z - zone * 60_000Z

(* The four ways to give windows: [One w]; [Months (y, m, n)]; [Year y]; and [Steps] with A, B, S, L and [how] they end, 0 for cut, 1 for whole and 2 for fit. *)
type steps = { first : t; last : t; step : t; length : t; how : t }
type ways = One of window | Months of t * t * t | Year of t | Steps of steps

let[@def] month_window (k : t) (l : t) : window = { from = month_start k; behind = month_start l }
let[@def] rec months_from (k : t) (n : t) : window list = if n <= 0Z then [] else month_window k (k + 1Z) :: months_from (k + 1Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] year_window (y : t) : window = month_window (count_of y 7Z) (count_of (y + 1Z) 7Z)
(* The windows of [s] that begin on day [at] or later. *)
let[@def] rec steps_from (s : steps) (at : t) : window list =
  if s.last < at || s.step <= 0Z then []
  else
    let stop = at + s.length in let later = steps_from s (at + s.step) in
    if s.how = 2Z && s.last < stop then later else { from = at; behind = (if s.how = 0Z && s.last < stop then s.last else stop) } :: later
[@@decreases if s.last < at then 0Z else s.last - at + 1Z]
let[@def] windows_of (x : ways) : window list =
  match x with One w -> [ w ] | Months (y, m, n) -> months_from (count_of y m) n | Year y -> [ year_window y ] | Steps s -> steps_from s s.first

(* {1 Refusals}  Reasons: 11 Window, 12 Zone, 13 Size, 14 Time. *)

(* How many windows begin at or before B, for B from A on. *)
let[@def] begun (s : steps) : t = (s.last - s.first) / s.step + 1Z
(* Of the windows of a list the last one ends last. *)
let[@def] bad_ways (x : ways) : bool =
  match x with
  | One w -> not (is_window w)
  | Months (y, m, n) -> not (from_to 1_970Z y 2_199Z && from_to 1Z m 12Z) || (1Z <= n && 84_005Z < month_start (count_of y m + n))
  | Year y -> not (from_to 1_970Z y 2_199Z) || 84_005Z < (year_window y).behind
  | Steps s ->
    not (is_window { from = s.first; behind = s.last } && from_to 1Z s.step 366Z && from_to 1Z s.length 366Z)
    || (s.how = 1Z && 84_005Z < s.first + (begun s - 1Z) * s.step + s.length)
let[@def] bad_number (x : ways) : bool = match x with One _ | Year _ -> false | Months (_, _, n) -> not (from_to 1Z n 1_000Z) | Steps s -> not (from_to 1Z (begun s) 1_000Z)

(* {1 A list of windows}  A question is [1 way p q r s how zone]. What a way does not use is 0. *)

let[@def] way_of (way : t) (p : t) (q : t) (r : t) (s : t) (how : t) : ways option =
  if way = 0Z && r = 0Z && s = 0Z && how = 0Z then Some (One { from = p; behind = q })
  else if way = 1Z && s = 0Z && how = 0Z then Some (Months (p, q, r))
  else if way = 2Z && q = 0Z && r = 0Z && s = 0Z && how = 0Z then Some (Year p)
  else if way = 3Z && from_to 0Z how 2Z then Some (Steps { first = p; last = q; step = r; length = s; how })
  else None
let[@def] rec amount_of (l : window list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + amount_of rest
let[@def] rec days_of (l : window list) : t option list = match l with [] -> [] | w :: rest -> Some w.from :: Some w.behind :: days_of rest
let[@def] windows_reply (l : word list) : t option list =
  match l with
  | [ _; Word (Some way); Word (Some p); Word (Some q); Word (Some r); Word (Some s); Word (Some how); Word (Some zone) ] ->
    (match way_of way p q r s how with
     | None -> refuse 2Z
     | Some x -> if bad_ways x then refuse 11Z else if not (is_zone zone) then refuse 12Z else if bad_number x then refuse 13Z else let w = windows_of x in Some 0Z :: Some (amount_of w) :: days_of w)
  | _ -> refuse 2Z

(* {1 The images of a window}  A question is [2 from to zone n] and [n] images, each its time and its value. *)

type image = { time : t; value : t option }
(* The words are images: a number and then a number or the mark. *)
let[@def] rec are_images (l : word list) : bool = match l with [] -> true | Word (Some _) :: Word _ :: rest -> are_images rest | _ -> false
let[@def] rec images_of (l : word list) : image list = match l with Word (Some time) :: Word value :: rest -> { time; value } :: images_of rest | _ -> []
let[@def] rec are_times (l : image list) : bool = match l with [] -> true | x :: rest -> is_time x.time && are_times rest
let[@def] rec inside (zone : t) (w : window) (l : image list) : image list = match l with [] -> [] | x :: rest -> if is_in zone w x.time then x :: inside zone w rest else inside zone w rest
let[@def] rec many (l : image list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many rest
let[@def] rec images_put (l : image list) : t option list = match l with [] -> [] | x :: rest -> Some x.time :: x.value :: images_put rest
let[@def] images_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some from) :: Word (Some behind) :: Word (Some zone) :: Word (Some n) :: rest ->
    let w = { from; behind } in let images = images_of rest in
    if not (are_images rest && many images = n) then refuse 2Z
    else if not (is_window w) then refuse 11Z
    else if not (is_zone zone) then refuse 12Z
    else if not (n <= 100_000Z) then refuse 13Z
    else if not (are_times images) then refuse 14Z
    else let found = inside zone w images in Some 0Z :: Some (many found) :: images_put found
  | _ -> refuse 2Z
