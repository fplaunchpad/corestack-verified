(* The refusals of the three questions, and their answers. Definition. *)
open Bigint
open Word_spec
open Frac_spec
open Asked_spec

(* {1 Ranges} *)

let[@def] in_ (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] in_or_missing (low : t) (v : t option) (high : t) : bool = match v with None -> true | Some v -> in_ low v high
let[@def] is_band (v : t option) : bool = in_or_missing (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) v 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let[@def] is_ring (v : t option) : bool = in_or_missing (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let[@def] scale_in (s : scale) : bool = in_ 1Z s.a 1_000_000_000Z && in_ 1Z s.b 1_000_000_000Z
let[@def] rec shot_times_in (l : shot list) : bool = match l with [] -> true | s :: r -> in_ 0Z s.time 10_000_000_000_000Z && shot_times_in r
let[@def] rec seen_times_in (l : seen list) : bool = match l with [] -> true | s :: r -> in_ 0Z s.taken 10_000_000_000_000Z && seen_times_in r
let[@def] rec bands_in (l : shot list) : bool = match l with [] -> true | s :: r -> is_band s.near && is_band s.red && bands_in r
let[@def] rec greens_in_range (l : seen list) : bool = match l with [] -> true | s :: r -> in_or_missing (-1_000_000_000Z) s.green 1_000_000_000Z && greens_in_range r
let[@def] rec qualities_in_range (l : seen list) : bool = match l with [] -> true | s :: r -> in_or_missing 0Z s.quality 3Z && qualities_in_range r
let[@def] rec rings_in (l : t option list) : bool = match l with [] -> true | v :: r -> is_ring v && rings_in r
let[@def] rec cells_in (l : cell list) : bool =
  match l with [] -> true | c :: r -> in_ (-1_000_000_000_000_000Z) c.actual 1_000_000_000_000_000Z && in_ (-1_000_000_000_000_000Z) c.predicted 1_000_000_000_000_000Z && cells_in r

(* {1 Refusals}  11 Dates, 12 Size, 13 Time, 14 Value, 15 Quality, 16 Least, 17 Scale, 18 Threshold, 19 Degree, 20 Rings and 21 Area: the first that holds, and 0 for none.
   [n] and [m] are the lengths of the lists. *)

let[@def] series_refusal (q : series) (n : t) (m : t) : t =
  if not (in_ 0Z q.first 84_005Z && in_ 0Z q.last 84_005Z && q.first <= q.last && in_ 1Z q.step 366Z && in_ 1Z q.length 366Z && in_ 0Z q.ahead 366Z && in_ 0Z q.behind 366Z) then 11Z
  else if not ((q.last - q.first) / q.step + 1Z <= 400Z && n <= 10_000Z && m <= 10_000Z) then 12Z
  else if not (shot_times_in q.shots && seen_times_in q.seens) then 13Z
  else if not (bands_in q.shots && greens_in_range q.seens) then 14Z
  else if not (qualities_in_range q.seens && in_ 0Z q.fit_to 3Z) then 15Z
  else if not (in_ 2Z q.least 400Z) then 16Z else if not (scale_in q.series_scale) then 17Z else 0Z
let[@def] rings_refusal (q : rings) (n : t) : t =
  if not (in_ 4Z n 64Z) then 12Z else if not (rings_in q.profile) then 14Z else if not (in_ 1Z q.threshold 1_000_000_000_000_000Z) then 18Z
  else if not (in_ 0Z q.degree 12Z) then 19Z else if not (in_ 0Z q.inner 1_000_000Z && in_ 1Z q.width 1_000_000Z) then 20Z else if not (scale_in q.rings_scale) then 17Z else 0Z
let[@def] cells_refusal (q : cells) (n : t) : t =
  if not (in_ 1Z n 1_000Z) then 12Z else if not (cells_in q.pairs) then 14Z else if not (in_ 1Z q.whole_cell 1_000_000_000_000_000_000Z) then 21Z
  else if not (in_ 2Z q.at_least 1_000Z) then 16Z else if not (scale_in q.ratio && scale_in q.area) then 17Z else 0Z
let[@def] refusal_of (n : question) : t = match n with Series q -> series_refusal q (many_shots q.shots) (many_seens q.seens) | Rings q -> rings_refusal q (many_rings q.profile) | Cells q -> cells_refusal q (many_cells q.pairs)

(* {1 The answer to a question} *)

let[@def] figures (n : question) : t option list = match n with Series q -> Series_spec.series_figures q (Series_spec.dates_from q q.first) | Rings q -> Rings_spec.rings_figures q | Cells q -> Cells_spec.cells_figures q
let[@def] answer (n : question) : t option list = let why = refusal_of n in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: figures n
