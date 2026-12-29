(* Section 3 of rule_6.md a second time: what is right for a series that is filled from another one. Of the definition only the types of asked_spec.ml, frac_spec.ml and
   line_spec.ml are used. [a] are the values of an answer. *)
open Bigint
open Frac_spec
open Line_spec
open Asked_spec
open Plain
open Common_plain
open Plain_middle
open Plain_line

(* {1 The values of a date}  An image counts when the day on which it was taken is one of the days from [from] up to and without [stop]. *)

(* The two bands of an image without a value: one is missing, one is below 0, or both are 0 and this counts as none. *)
let[@def] no_index (zeroed : bool) (s : shot) : bool =
  match s.near with None -> true | Some p -> (match s.red with None -> true | Some q -> p <= -1Z || q <= -1Z || (p = 0Z && q = 0Z && not zeroed))
let[@def] index_of (s : shot) : frac =
  match s.near, s.red with Some p, Some q -> if p = 0Z && q = 0Z then { top = 0Z; low = 1Z } else { top = p - q; low = q + p } | _ -> { top = 0Z; low = 1Z }
let[@def] rec indices (from : t) (stop : t) (zeroed : bool) (l : shot list) : frac list =
  match l with [] -> [] | s :: r -> if not (falls_in from stop 0Z s.time) || no_index zeroed s then indices from stop zeroed r else index_of s :: indices from stop zeroed r
let[@def] rec greens (from : t) (stop : t) (l : seen list) : frac list =
  match l with [] -> [] | s :: r -> (match s.green with Some v -> if falls_in from stop 0Z s.taken then { top = v; low = 1Z } :: greens from stop r else greens from stop r | None -> greens from stop r)
let[@def] rec grades (from : t) (stop : t) (l : seen list) : frac list =
  match l with [] -> [] | s :: r -> (match s.quality with Some v -> if falls_in from stop 0Z s.taken then { top = v; low = 1Z } :: grades from stop r else grades from stop r | None -> grades from stop r)
let[@def] none_in (l : frac list) : bool = match l with [] -> true | _ :: _ -> false
let[@def] own_values (q : series) (d : t) : frac list = indices d (if q.cut && q.last <= d + q.length then q.last else d + q.length) q.zeroed q.shots
let[@def] seen_values (q : series) (d : t) : frac list = greens (d - q.ahead) (d + q.behind) q.seens
(* The quality of a date: 3 without any, else the one with none behind it, or the median. *)
let[@def] grade_at (q : series) (d : t) : frac =
  let l = grades (d - q.ahead) (d + q.behind) q.seens in if none_in l then { top = 3Z; low = 1Z } else if q.worst then at_place l (size_of l) l else centre l

(* {1 The line}  The pairs of the dates from [d] on: both values are there, and the quality is no worse than [fit to]. *)

let[@def] is_pair (q : series) (d : t) : bool = not (none_in (own_values q d)) && not (none_in (seen_values q d)) && not (q.fit_to * (grade_at q d).low < (grade_at q d).top)
let[@def] rec used (q : series) (d : t) : pair list =
  if q.step <= 0Z || q.last < d then []
  else if is_pair q d then { x = centre (seen_values q d); y = centre (own_values q d) } :: used q (d + q.step) else used q (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

(* {1 The answer} *)

let[@def] is_ (v : t option) (w : t) : bool = match v with Some v -> v = w | None -> false
let[@def] is_gone (v : t option) : bool = match v with Some _ -> false | None -> true
(* [v] is the whole number nearest to x a / b. *)
let[@def] is_near (v : t option) (x : frac) (s : scale) : bool = match v with Some v -> is_nearest (x.top * s.a) (x.low * s.b) v | None -> false
let[@def] mark_for (g : frac) : t = if g.top = 0Z then 8Z else if g.top < g.low then 10Z else if g.top = g.low then 5Z else if g.top < 2Z * g.low then 10Z else 2Z
let[@def] says_date (q : series) (f : fit) (d : t) (v : t option) (way : t option) (mark : t option) (count : t option) : bool =
  if not (none_in (own_values q d)) then is_near v (centre (own_values q d)) q.series_scale && is_ way 0Z && is_ mark 10Z && is_ count (size_of (own_values q d))
  else is_ count 0Z
    && (if none_in (seen_values q d) then is_gone v && is_ way 2Z && is_gone mark
        else if no_line f q.least <> 0Z then is_gone v && is_ way 3Z && is_gone mark
        else is_near v (height f (centre (seen_values q d))) q.series_scale && is_ way 1Z && is_ mark (mark_for (grade_at q d)))
(* Four values for each date from [d] on, and nothing behind them. *)
let[@def] rec says_dates (q : series) (f : fit) (d : t) (a : t option list) : bool =
  if q.step <= 0Z || q.last < d then (match a with [] -> true | _ :: _ -> false)
  else match a with v :: way :: mark :: count :: r -> says_date q f d v way mark count && says_dates q f (d + q.step) r | _ -> false
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] says_series (q : series) (a : t option list) : bool =
  let f = fit_of (used q q.first) in let why = no_line f q.least in
  match a with
  | _ :: pairs :: because :: sign :: square :: r ->
    is_ pairs f.k && is_ because why
    && (if why <> 0Z then is_gone sign && is_gone square
        else is_ sign (if 0Z < f.joint then 1Z else if f.joint < 0Z then -1Z else 0Z) && (if f.high = 0Z then is_gone square else is_near square (closeness f) { a = 1_000_000Z; b = 1Z }))
    && says_dates q f q.first r
  | _ -> false

(* {1 Refusals}  Whether some part is outside its range. *)

let[@def] off_or_none (low : t) (v : t option) (high : t) : bool = match v with None -> false | Some v -> outside low v high
let[@def] bad_time (v : t) : bool = v <= -1Z || 10_000_000_000_001Z <= v
let[@def] bad_scale (s : scale) : bool = s.a <= 0Z || 1_000_000_001Z <= s.a || s.b <= 0Z || 1_000_000_001Z <= s.b
let[@def] too_large (v : t option) : bool = off_or_none (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let[@def] band_too_large (v : t option) : bool = off_or_none (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) v 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let[@def] rec shot_too_late (l : shot list) : bool = match l with [] -> false | s :: r -> shot_too_late r || bad_time s.time
let[@def] rec seen_too_late (l : seen list) : bool = match l with [] -> false | s :: r -> seen_too_late r || bad_time s.taken
let[@def] rec bad_band (l : shot list) : bool = match l with [] -> false | s :: r -> bad_band r || band_too_large s.near || band_too_large s.red
let[@def] rec bad_green (l : seen list) : bool = match l with [] -> false | s :: r -> bad_green r || off_or_none (-1_000_000_000Z) s.green 1_000_000_000Z
let[@def] rec bad_quality (l : seen list) : bool = match l with [] -> false | s :: r -> bad_quality r || off_or_none 0Z s.quality 3Z
let[@def] rec shot_count (l : shot list) : t = match l with [] -> 0Z | _ :: r -> shot_count r + 1Z
let[@def] rec seen_count (l : seen list) : t = match l with [] -> 0Z | _ :: r -> seen_count r + 1Z
let[@def] series_checks (q : series) : check list =
  [ { code = 11Z; holds_ = outside 0Z q.first 84_005Z || outside 0Z q.last 84_005Z || q.last < q.first || outside 1Z q.step 366Z || outside 1Z q.length 366Z || outside 0Z q.ahead 366Z || outside 0Z q.behind 366Z };
    { code = 12Z; holds_ = q.first + 400Z * q.step <= q.last || 10_001Z <= shot_count q.shots || 10_001Z <= seen_count q.seens };
    { code = 13Z; holds_ = shot_too_late q.shots || seen_too_late q.seens }; { code = 14Z; holds_ = bad_band q.shots || bad_green q.seens };
    { code = 15Z; holds_ = bad_quality q.seens || outside 0Z q.fit_to 3Z }; { code = 16Z; holds_ = outside 2Z q.least 400Z }; { code = 17Z; holds_ = bad_scale q.series_scale } ]
