(* A tool: the rain of days from hourly rates.

   Each image has an hour and a rate for each cell. The hours are counted from 00:00 of day 0 and stand
   in any order. An image belongs to the day in which its hour lies, whatever its place in the list is. *)
open Values
open Exact
open Borrow_iarray

type column = int iarray
type rows = int iarray iarray

(* [need] is the least number of present hours, and [start] the hour at which a day begins. *)
type hourly = { hours : column; rates : rows; need : int; start : int }

(* {1 Definition} *)

let[@def] rate (h : hourly) (i : int) (c : int) = match Vox_iarray.at h.rates i with Some r -> item r c | None -> -1_000_000_000_000

let[@def] in_day (start : int) (d : int) (hour : int) = 24 * d + start <= hour && hour <= 24 * d + start + 23

(* Image [i] has a rate of cell [c] for day [d]. *)
let[@def] counts (h : hourly) (c : int) (d : int) (i : int) = in_day h.start d (item h.hours i) && present (rate h i c)

let[@def] rec number (h : hourly) (c : int) (d : int) (n : int) = if 0 < n then number h c d (n - 1) + (if counts h c d (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec total (h : hourly) (c : int) (d : int) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (total h c d (n - 1)) (if counts h c d (n - 1) then Bigint.of_int (rate h (n - 1) c) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rain (h : hourly) (c : int) (d : int) =
  let n = Iarray.length h.hours in
  if number h c d n < h.need then -1_000_000_000_000 else whole (R.r (Bigint.mul 24Z (total h c d n)) (Bigint.of_int (number h c d n)))

(* {1 What is asked of the input} *)

let[@def transparent] settings (h : hourly) = 1 <= h.need && h.need <= 24 && -23 <= h.start && h.start <= 23 && Iarray.length h.hours <= 100_000_000_000

let[@def transparent] rate_fits (v : int) = not (present v) || (0 <= v && v <= 400_000)

(* {1 Size}  The sum over present rates is from 0 to 400,000 for each. So the rain of a day is from 0 to
   9,600,000, however many images there are, and is missing exactly when hours are. *)

let rec (total_within @ total) (h : hourly) (c : int) (fits : ((i : int) -> {u : unit | rate_fits (rate h i c)}) @ total) (d : int) (n : {n : int | 0 <= n && n <= 100_000_000_000}) :
    {u : unit | 0 <= number h c d n && number h c d n <= n && Bigint.( <= ) 0Z (total h c d n) && Bigint.( <= ) (total h c d n) (Bigint.of_int (400_000 * number h c d n))} =
  number_def h c d n; total_def h c d n;
  if n = 0 then () else begin counts_def h c d (n - 1); fits (n - 1); total_within h c fits d (n - 1) end
[@@decreases let n : int = n in n]

let (rain_says @ total) (h : {h : hourly | settings h}) (c : int) (fits : ((i : int) -> {u : unit | rate_fits (rate h i c)}) @ total) (d : int) :
    {u : unit | let n = number h c d (Iarray.length h.hours) in
      if n < h.need then rain h c d = -1_000_000_000_000
      else 0 <= rain h c d && rain h c d <= 9_600_000 && Bigint.of_int (rain h c d) = R.r (Bigint.mul 24Z (total h c d (Iarray.length h.hours))) (Bigint.of_int n)} =
  let l = Iarray.length h.hours in
  rain_def h c d; total_within h c fits d l;
  let n = number h c d l in
  if n < h.need then () else begin
    R.within 0Z 9_600_000Z (Bigint.mul 24Z (total h c d l)) (Bigint.of_int n); whole_says (R.r (Bigint.mul 24Z (total h c d l)) (Bigint.of_int n)) end

(* With all 24 hours the rain is their sum. *)
let (full_day @ total) (h : {h : hourly | settings h}) (c : int) (fits : ((i : int) -> {u : unit | rate_fits (rate h i c)}) @ total) (d : int) :
    {u : unit | number h c d (Iarray.length h.hours) <> 24 || Bigint.of_int (rain h c d) = total h c d (Iarray.length h.hours)} =
  let s = total h c d (Iarray.length h.hours) in
  rain_says h c fits d; R.says (Bigint.mul 24Z s) 24Z

(* {1 Code} *)

(* The day in which an hour lies. An hour that is far from all days gets -1. *)
let[@def] day_of (start : int) (hour : int) =
  if hour < -1_000_000_000_000 || 1_000_000_000_000 < hour then -1
  else let a = hour - start in let q = Int.Refined.div a 24 in if Int.Refined.rem a 24 < 0 then q - 1 else q

let (day_says @ total) (start : {b : int | -23 <= b && b <= 23}) (hour : int) (d : {d : int | 0 <= d && d <= 1_000_000}) : {u : unit | in_day start d hour = (day_of start hour = d)} =
  in_day_def start d hour; day_of_def start hour

let[@def] is_key : hourly @ immutable total -> (int -> int -> bool) @ total stateless = fun h i v -> v = day_of h.start (item h.hours i)
let[@def] is_rate : hourly @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun h c i v -> v = rate h i c

(* The rain [v] of day [d] in cell [c]. *)
let[@def] is_rain : hourly @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun h c d v -> v = rain h c d

(* The rain of the first [days] days in cell [c]. *)
let[@def] is_series : hourly @ immutable total -> (int -> (int -> column -> bool) @ total stateless) @ total stateless = fun h days c r -> 
  Iarray.length r = days && Fill.every ((is_rain h) c) r 0 days

type size = {n : int | 0 <= n}

let rec (as_lines @ total) (h : {h : hourly | settings h}) (c : int) (d : {d : int | 0 <= d && d <= 1_000_000})
    (keys : {k : column | Iarray.length k = Iarray.length h.hours && Fill.every (is_key h) k 0 (Iarray.length k)})
    (values : {v : column | Iarray.length v = Iarray.length h.hours && Fill.every ((is_rate h) c) v 0 (Iarray.length v)}) (n : {n : int | 0 <= n && n <= Iarray.length h.hours}) :
    {u : unit | number h c d n = Lines.number (item keys) (item values) d n && total h c d n = Lines.total (item keys) (item values) d n} =
  number_def h c d n; total_def h c d n; Lines.number_def (item keys) (item values) d n; Lines.total_def (item keys) (item values) d n;
  if n = 0 then () else begin
    let i = n - 1 in
    as_lines h c d keys values i; Fill.every_at (is_key h) keys i 0 (Iarray.length keys); Fill.every_at ((is_rate h) c) values i 0 (Iarray.length values);
    is_key_def h i (Iarray.Refined.get keys i); is_rate_def h c i (Iarray.Refined.get values i); item_def keys i; item_def values i;
    counts_def h c d i; Lines.takes_def (item keys) (item values) d i; day_says h.start (item h.hours i) d
  end
[@@decreases let n : int = n in n]

let (rate_of @ total) (h : hourly) (i : int) (c : int) : {v : int | v = rate h i c} =
  ghost_ (rate_def h i c; Vox_iarray.at_outside h.rates i);
  if 0 <= i && i < Iarray.length h.rates then begin ghost_ (Vox_iarray.at_get h.rates i); get (Iarray.Refined.get h.rates i) c end else -1_000_000_000_000

(* The days of one cell. *)
let (series @ total) (h : {h : hourly | settings h}) (fits : ((i : int) -> (c : int) -> {u : unit | rate_fits (rate h i c)}) @ total ghost)
    (keys : {k : column | Iarray.length k = Iarray.length h.hours && Fill.every (is_key h) k 0 (Iarray.length k)})
    (days : {t : column | Iarray.length t <= 1_000_000}) (c : int) : {r : column | ((is_series h) (Iarray.length days)) c r} =
  let n = Iarray.length h.hours in
  let values = Fill.tabulate ((is_rate h) c) n (fun i -> let v = rate_of h i c in ghost_ (is_rate_def h c i v); v) h.hours in
  let numbers = Lines.numbers keys values days in
  let totals = Lines.totals keys values (ghost_ (fun i -> fits i c; Fill.every_at ((is_rate h) c) values i 0 n; is_rate_def h c i (Iarray.Refined.get values i); item_def values i)) days in
  let r = Fill.tabulate ((is_rain h) c) (Iarray.length days) (fun d ->
    let x = get numbers d in
    let s = get totals d in
    ghost_ (
      Fill.every_at (((Lines.is_number keys) values) n) numbers d 0 (Iarray.length days); Lines.is_number_def keys values n d x; item_def numbers d;
      Fill.every_at (((Lines.is_total keys) values) n) totals d 0 (Iarray.length days); Lines.is_total_def keys values n d s; item_def totals d;
      as_lines h c d keys values n; rain_def h c d; total_within h c (fun i -> fits i c) d n);
    let v = if x < h.need then -1_000_000_000_000 else divide (24 * s) x in
    ghost_ (is_rain_def h c d v);
    v) days in
  ghost_ (is_series_def h (Iarray.length days) c r);
  r

(* A row for each cell, with the rain of each day. [days] and [cells] only give arrays of the wanted lengths. *)
let (rain_of @ total) (h : {h : hourly | settings h}) (fits : ((i : int) -> (c : int) -> {u : unit | rate_fits (rate h i c)}) @ total ghost)
    (days : {t : column | Iarray.length t <= 1_000_000}) (cells : rows) :
    {r : rows | Iarray.length r = Iarray.length cells && Fill.every ((is_series h) (Iarray.length days)) r 0 (Iarray.length cells)} =
  let keys = Fill.tabulate (is_key h) (Iarray.length h.hours) (fun i -> let v = day_of h.start (get h.hours i) in ghost_ (is_key_def h i v); v) h.hours in
  Fill.tabulate ((is_series h) (Iarray.length days)) (Iarray.length cells) (fun c -> series h fits keys days c) cells
