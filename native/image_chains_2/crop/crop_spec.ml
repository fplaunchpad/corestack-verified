(* Section 3 of rule_10.md: the kind of crop from the images. Definition. Each step is a finished one: the value of an image is that of native/image_chains, the medians and
   the line those of native/image_fits, the gaps are filled by native/images, and the nearest centre is found by native/image_labels. The last two take whole numbers. So
   they are asked with numbers in a unit in which all are whole, and nothing is rounded between the images and the figures. *)
open Bigint
open Word_spec
open Frac_spec
open Crop_form

(* {1 The dates}  What is known of each: its own value, the value of MODIS and its quality. *)

let[@def] date_at (q : crop) (l : Image_spec.seen list) (d : t) : In_fits.Series_spec.date =
  let s = series_of q in let v = Means_spec.all_index (Means_spec.within 0Z (In_fits.Series_spec.own_window s d) l) in
  { (In_fits.Series_spec.date_of s d) with In_fits.Series_spec.own = In_fits.Series_spec.middle_or_none v; count = many v }
let[@def] rec dates_from (q : crop) (l : Image_spec.seen list) (d : t) : In_fits.Series_spec.date list = if q.last < d || q.step <= 0Z then [] else date_at q l d :: dates_from q l (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

(* {1 The first value of a date}  With its way and mark. *)

type told = { value : frac option; way : t; mark_is : t option }
let[@def] told_of (q : crop) (s : Line_spec.sums) (e : In_fits.Series_spec.date) : told =
  match e.In_fits.Series_spec.own with
  | Some v -> { value = Some v; way = 0Z; mark_is = Some 10Z }
  | None ->
    (match e.In_fits.Series_spec.seen with
      | None -> { value = None; way = 2Z; mark_is = None }
      | Some x -> if In_fits.Series_spec.because q.pairs s <> 0Z then { value = None; way = 3Z; mark_is = None } else { value = Some (Line_spec.on_line s x); way = 1Z; mark_is = Some (In_fits.Series_spec.mark e.In_fits.Series_spec.grade) })
let[@def] rec all_told (q : crop) (s : Line_spec.sums) (l : In_fits.Series_spec.date list) : told list = match l with [] -> [] | e :: r -> told_of q s e :: all_told q s r

(* {1 A unit}  1 / [unit_of l] is a unit in which each fraction of [l] is a whole number. *)

(* The largest number that divides both, by the steps of Euclid. *)
let[@def] rec shared_part (a : t) (b : t) : t = if b <= 0Z then a else shared_part b (a mod b)
[@@decreases if b <= 0Z then 0Z else b]
let[@def] unit_with (u : t) (low : t) : t = if low <= 0Z || u mod low = 0Z then u else let g = shared_part u low in if g <= 0Z then u * low else u / g * low
let[@def] rec unit_of (l : frac option list) : t = match l with [] -> 1Z | None :: r -> unit_of r | Some v :: r -> unit_with (unit_of r) v.low
let[@def] in_unit (u : t) (v : frac) : t = if v.low <= 0Z then 0Z else v.top * (u / v.low)
let[@def] maybe_in_unit (u : t) (v : frac option) : t option = match v with None -> None | Some v -> Some (in_unit u v)

(* {1 The gaps}  A value whose mark is too low is dropped by native/images, which wants a mark for a missing value too: there it has no effect. *)

let[@def] rec values_told (l : told list) : frac option list = match l with [] -> [] | v :: r -> v.value :: values_told r
let[@def] rec dated_from (q : crop) (u : t) (d : t) (l : told list) : Gap_spec.dated list =
  match l with [] -> [] | v :: r -> { Gap_spec.day = d; worth = maybe_in_unit u v.value; mark = (match v.mark_is with Some m -> m | None -> 0Z) } :: dated_from q u (d + q.step) r
let[@def] gaps_of (q : crop) : Gap_spec.series = { Gap_spec.method_ = 1Z; x = q.reach; y = (if q.both_sides then 1Z else 0Z); marked = 1Z; least_ = q.mark; by_ = 1Z; over_by = 1Z }
type full = { worth_is : frac option; how : t }
let[@def] full_of (u : t) (f : Gap_spec.filled) : full =
  { worth_is = (match f.Gap_spec.result with None -> None | Some e -> Some { top = e.Figure_spec.over_; low = e.Figure_spec.under * u }); how = f.Gap_spec.way }
let[@def] rec all_full (g : Gap_spec.series) (u : t) (all : Gap_spec.point list) (l : Gap_spec.dated list) : full list = match l with [] -> [] | d :: r -> full_of u (Gap_spec.fill g all d) :: all_full g u all r
let[@def] fill_series (q : crop) (l : told list) : full list =
  let g = gaps_of q in let u = unit_of (values_told l) in let d = dated_from q u q.first l in all_full g u (Gap_spec.points_of g d) d

(* {1 The nearest centre}  The series and the centres in one unit. *)

let[@def] rec values_full (l : full list) : frac option list = match l with [] -> [] | v :: r -> v.worth_is :: values_full r
let[@def] rec wholes (w : t) (l : frac option list) : t option list = match l with [] -> [] | v :: r -> maybe_in_unit w v :: wholes w r
let[@def] number_of (s : Chain_spec.stored) : frac option = match s.Chain_spec.n with None -> None | Some n -> Some { top = n; low = Image_spec.two_to s.Chain_spec.e }
let[@def] rec numbers_of (l : Chain_spec.stored list) : frac option list = match l with [] -> [] | s :: r -> number_of s :: numbers_of r
let[@def] rec whole_centres (w : t) (l : one_centre list) : Centre_spec.centre list =
  match l with [] -> [] | c :: r -> { Centre_spec.kind = c.kind; at_dates = wholes w (numbers_of c.numbers) } :: whole_centres w r
(* 2^149 is the largest lower number of a centre. *)
let[@def] one_unit (l : frac option list) : t = unit_of l * Image_spec.two_to 149Z
(* A distance is a sum of squares, so its unit is 1 / w^2. *)
let[@def] far_given (q : crop) (w : t) (d : t option) : t option = match d with None -> None | Some d -> Some (Dividing.rounded { top = d; low = w * w } q.far_by)
let[@def] kind_given (q : crop) (w : t) (a : t option list) (rest : t option list) : t option list =
  match a with [ kind; why; place; far; next; next_far; dates ] -> kind :: why :: place :: far_given q w far :: next :: far_given q w next_far :: dates :: rest | _ -> rest
let[@def] nearest_of (q : crop) (w : t) (l : frac option list) : t option list = Centre_spec.nearest_answer (wholes w l) q.leave q.least (whole_centres w q.centres)

(* {1 The figures}  Of the kind, and four for each date. *)

let[@def] value_given (q : crop) (v : frac option) : t option = match v with None -> None | Some v -> Some (Dividing.rounded v q.by)
let[@def] rec dates_given (q : crop) (l : told list) (m : full list) : t option list =
  match l, m with v :: r, f :: s -> value_given q f.worth_is :: Some v.way :: v.mark_is :: Some f.how :: dates_given q r s | _ -> []
let[@def] told_series (q : crop) : told list =
  let c = chain_of q in let l = dates_from q (Image_spec.all_seen c q.shots) q.first in all_told q (Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to l)) l
let[@def] figures (q : crop) : t option list =
  let l = told_series q in let m = fill_series q l in let v = values_full m in let w = one_unit v in kind_given q w (nearest_of q w v) (dates_given q l m)

(* {1 Which questions are refused} *)

let[@def] in_ (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] dates_in (q : crop) : bool =
  in_ 0Z q.first 84_005Z && in_ 0Z q.last 84_005Z && q.first <= q.last && in_ 1Z q.step 366Z && in_ 1Z q.length 366Z && in_ 0Z q.ahead 366Z && in_ 0Z q.behind 366Z
let[@def] many_dates (q : crop) : t = if q.step <= 0Z then 0Z else (q.last - q.first) / q.step + 1Z
let[@def] rec all_long (n : t) (l : one_centre list) : bool = match l with [] -> true | c :: r -> many_stored c.numbers = n && all_long n r
(* A centre has a number for each date, or it is no question. When the dates are refused nobody can say how many there are. *)
let[@def] is_even (q : crop) : bool = Image_spec.is_even (chain_of q) q.shots && (not (dates_in q) || all_long (many_dates q) q.centres)
let[@def] is_sized (q : crop) : bool = many_dates q <= 400Z && In_fits.Asked_spec.many_seens q.seens <= 10_000Z && many_centres q.centres <= 1_000Z && Asked_spec.many_numbers q.leave <= 256Z
let[@def] rec stored_there (l : Chain_spec.stored list) : bool = match l with [] -> true | s :: r -> Image_spec.stored_in s && stored_there r
let[@def] rec centres_there (l : one_centre list) : bool = match l with [] -> true | c :: r -> stored_there c.numbers && centres_there r
let[@def] rec all_kinds (l : t list) : bool = match l with [] -> true | v :: r -> in_ 0Z v 255Z && all_kinds r
let[@def] rec kinds_there (l : one_centre list) : bool = match l with [] -> true | c :: r -> in_ 0Z c.kind 255Z && kinds_there r
(* 11 Dates, 13 Size, 14 Sensor, 15 Time, 16 Quality, 17 Value, 19 Class, 20 Mark, 21 Reach, 22 Least and 18 Scale: the first that holds, and 0 for none. Those of the
   images stand together, in front of those of MODIS. *)
let[@def] refusal (q : crop) : t =
  if not (dates_in q) then 11Z else if not (is_sized q) then 13Z
  else let why = Image_spec.refusal (chain_of q) in
    if why <> 0Z then why else if not (In_fits.Fits_spec.seen_times_in q.seens) then 15Z else if not (In_fits.Fits_spec.greens_in_range q.seens && centres_there q.centres) then 17Z
    else if not (In_fits.Fits_spec.qualities_in_range q.seens && in_ 0Z q.fit_to 3Z) then 16Z else if not (kinds_there q.centres && all_kinds q.leave) then 19Z
    else if not (in_ 0Z q.mark 10Z) then 20Z else if not (in_ 0Z q.reach 400Z) then 21Z else if not (in_ 2Z q.pairs 400Z && in_ 1Z q.least (many_dates q)) then 22Z
    else if not (In_fits.Fits_spec.scale_in q.by && In_fits.Fits_spec.scale_in q.far_by) then 18Z else 0Z
