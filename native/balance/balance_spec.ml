(* Water balance of a watershed. Specification.

   Rain and runoff are depths for each day, in micrometres, evapotranspiration a
   depth for each period. Day 0 is the first day of the series. -1 stands for a
   missing value. A change of storage can be negative, so it has a flag that
   says whether it is known. *)

(* The value of day [d], up to 10 m. Anything else is missing, and so is a day
   that is not in the series. *)
let[@def] at (s : int iarray) (d : int) =
  if 0 <= d && d < Iarray.length s then
    let j : {i : int | 0 <= i && i < Iarray.length s} = d in
    let v : int = Iarray.Refined.get s j in
    if 0 <= v && v <= 10_000_000 then v else -1
  else -1

(* Evapotranspiration of a period, up to 1 km for the longest. *)
let[@def] at_period (s : int iarray) (p : int) =
  if 0 <= p && p < Iarray.length s then
    let j : {i : int | 0 <= i && i < Iarray.length s} = p in
    let v : int = Iarray.Refined.get s j in
    if 0 <= v && v <= 1_000_000_000 then v else -1
  else -1

(* A sum is missing when one of its parts is. *)
let[@def] plus (a : int) (b : int) = if a < 0 || b < 0 then -1 else a + b

(* The [k] days from day [a] on. *)
let[@def] rec total (s : int iarray) (a : int) (k : int) =
  if 0 < k then plus (total s a (k - 1)) (at s (a + (k - 1))) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]

(* A period has the [days] days from day [first] on. *)
type period = {
  first : int;
  days : int;
  rain : int;
  runoff : int;
  et : int;
  known : bool;
  change : int;            (* 0 when not known *)
  storage_known : bool;
  storage : int;           (* 0 when not known *)
}

(* A period lasts [len] days, and the last one ends with the series. So 365 days
   make 26 fortnights and one period of a day. *)
let[@def] length_from (n : int) (len : int) (a : int) = if a + len < n then len else n - a

let[@def] no_gap (r : int) (q : int) (e : int) = 0 <= r && 0 <= q && 0 <= e

(* The period that starts on day [a], number [p], after a storage of [w]. *)
let[@def] period (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : int)
    (len : int) (a : int) (p : int) (ok : bool) (w : int) =
  let k : int = length_from n len a in
  let r : int = total rain a k in
  let q : int = total runoff a k in
  let e : int = at_period et p in
  let g : bool = no_gap r q e in
  let c : int = if g then r - q - e else 0 in
  { first = a; days = k; rain = r; runoff = q; et = e; known = g; change = c;
    storage_known = ok && g; storage = if ok && g then w + c else 0 }

type days = {n : int | 0 <= n && n <= 40_000}

(* The periods from day [a] to the end of a series of [n] days. [ok] says whether
   the storage before day [a] is known, and [w] is that storage. *)
let[@def] rec periods (rain : int iarray) (runoff : int iarray) (et : int iarray) (n : days)
    (len : {l : int | 1 <= l && l <= 40_000}) (a : days) (p : int) (ok : bool) (w : int) :
    period list =
  if a < n then
    let x : period = period rain runoff et n len a p ok w in
    let b : days = if a + len < n then a + len else n in
    x :: periods rain runoff et n len b (p + 1) x.storage_known x.storage
  else []
[@@decreases let a : int = a in let n : int = n in if a < n then n - a else 0]
