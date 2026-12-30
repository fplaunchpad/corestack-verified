(* What a reader expects of a whole answer, the third part: when a question is refused and with which number, what stands for each date, and what the distance is. Each law begins at
   the numbers of the question and ends at the answer. The words name the parts of the question one by one, so none of them stands on [series_of] or [chain_of] of crop_form.ml. *)
open Bigint
open Frac_spec
open Crop_form
open Reader

(* {1 When a question is refused}  In comparisons. *)

let[@def] among (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] maybe_among (low : t) (v : t option) (high : t) : bool = match v with None -> true | Some v -> among low v high
let[@def] rec all_among (low : t) (l : t list) (high : t) : bool = match l with [] -> true | v :: r -> among low v high && all_among low r high
let[@def] rec all_maybe (low : t) (l : t option list) (high : t) : bool = match l with [] -> true | v :: r -> maybe_among low v high && all_maybe low r high
let[@def] rec lines_fine (l : Asked_spec.line list) : bool =
  match l with [] -> true | k :: r -> among 1Z k.Asked_spec.m 1_000_000_000Z && among (-1_000_000_000_000Z) k.Asked_spec.c 1_000_000_000_000Z && among 1Z k.Asked_spec.d 1_000_000_000Z && lines_fine r
let[@def] range_fine (n : Asked_spec.limits option) : bool =
  match n with None -> true | Some n -> among (-1_000_000_000_000Z) n.Asked_spec.lo 1_000_000_000_000Z && among (-1_000_000_000_000Z) n.Asked_spec.hi 1_000_000_000_000Z && n.Asked_spec.lo <= n.Asked_spec.hi && among 1Z n.Asked_spec.below_by 1_000_000_000Z
let[@def] rec sensors_short (l : Chain_spec.sensor list) : bool =
  match l with [] -> true | s :: r -> Asked_spec.many_numbers s.Chain_spec.masks <= 4Z && Asked_spec.many_lines s.Chain_spec.for_p <= 3Z && Asked_spec.many_lines s.Chain_spec.for_q <= 3Z && sensors_short r
let[@def] rec sensors_fine (l : Chain_spec.sensor list) : bool =
  match l with [] -> true | s :: r -> all_among 0Z s.Chain_spec.masks 65_535Z && lines_fine s.Chain_spec.for_p && lines_fine s.Chain_spec.for_q && range_fine s.Chain_spec.range && sensors_fine r
let[@def] number_fine (s : Chain_spec.stored) : bool = maybe_among (-10_000_000_000_000_000Z) s.Chain_spec.n 10_000_000_000_000_000Z && among 0Z s.Chain_spec.e 149Z
let[@def] rec numbers_fine (l : Chain_spec.stored list) : bool = match l with [] -> true | s :: r -> number_fine s && numbers_fine r
(* The images: each names one of the [n] sensors, and its time, its quality numbers and its two stored numbers are in their ranges. *)
let[@def] rec named (n : t) (l : Chain_spec.shot list) : bool = match l with [] -> true | s :: r -> among 1Z s.Chain_spec.made_by n && named n r
let[@def] rec times_fine (l : Chain_spec.shot list) : bool = match l with [] -> true | s :: r -> among 0Z s.Chain_spec.time 10_000_000_000_000Z && times_fine r
let[@def] rec qualities_fine (l : Chain_spec.shot list) : bool = match l with [] -> true | s :: r -> all_maybe 0Z s.Chain_spec.qualities 65_535Z && qualities_fine r
let[@def] rec bands_fine (l : Chain_spec.shot list) : bool = match l with [] -> true | s :: r -> number_fine s.Chain_spec.stored_p && number_fine s.Chain_spec.stored_q && bands_fine r
let[@def] rec modis_times (l : In_fits.Asked_spec.seen list) : bool = match l with [] -> true | s :: r -> among 0Z s.In_fits.Asked_spec.taken 10_000_000_000_000Z && modis_times r
let[@def] rec modis_values (l : In_fits.Asked_spec.seen list) : bool = match l with [] -> true | s :: r -> maybe_among (-1_000_000_000Z) s.In_fits.Asked_spec.green 1_000_000_000Z && modis_values r
let[@def] rec modis_qualities (l : In_fits.Asked_spec.seen list) : bool = match l with [] -> true | s :: r -> maybe_among 0Z s.In_fits.Asked_spec.quality 3Z && modis_qualities r
let[@def] rec centres_fine (l : one_centre list) : bool = match l with [] -> true | c :: r -> numbers_fine c.numbers && centres_fine r
let[@def] rec classes_fine (l : one_centre list) : bool = match l with [] -> true | c :: r -> among 0Z c.kind 255Z && classes_fine r
let[@def] scale_fine (s : scale) : bool = among 1Z s.a 1_000_000_000Z && among 1Z s.b 1_000_000_000Z
(* Each image that names a sensor has one quality number for each of its masks. *)
let[@def] rec as_many (l : t option list) (m : t list) : bool = match l, m with [], [] -> true | _ :: l, _ :: m -> as_many l m | _ -> false
let[@def] rec sensor_named (k : t) (l : Chain_spec.sensor list) : Chain_spec.sensor option = match l with [] -> None | s :: r -> if k = 1Z then Some s else if k < 1Z then None else sensor_named (k - 1Z) r
let[@def] rec masks_met (n : Chain_spec.sensor list) (l : Chain_spec.shot list) : bool =
  match l with [] -> true | s :: r -> (match sensor_named s.Chain_spec.made_by n with Some k -> as_many s.Chain_spec.qualities k.Chain_spec.masks | None -> true) && masks_met n r
let[@def] rec centres_long (n : t) (l : one_centre list) : bool = match l with [] -> true | c :: r -> many_stored c.numbers = n && centres_long n r
let[@def] dates_fine (q : crop) : bool =
  among 0Z q.first 84_005Z && among 0Z q.last 84_005Z && q.first <= q.last && among 1Z q.step 366Z && among 1Z q.length 366Z && among 0Z q.ahead 366Z && among 0Z q.behind 366Z
(* The dates are A, A + S, ... up to B. *)
let[@def] how_many_dates (q : crop) : t = if q.step <= 0Z then 0Z else (q.last - q.first) / q.step + 1Z
(* The number of a refusal, the first that holds: 2 for no question, and 0 for one that is answered. *)
let[@def] why_not (q : crop) : t =
  let days = how_many_dates q in let n = Chain_spec.many_sensors q.sensors in
  if not (masks_met q.sensors q.shots && (not (dates_fine q) || centres_long days q.centres)) then 2Z
  else if not (dates_fine q) then 11Z
  else if not (days <= 400Z && In_fits.Asked_spec.many_seens q.seens <= 10_000Z && many_centres q.centres <= 1_000Z && Asked_spec.many_numbers q.leave <= 256Z
      && among 1Z n 8Z && Chain_spec.many_shots q.shots <= 10_000Z && sensors_short q.sensors) then 13Z
  else if not (sensors_fine q.sensors && named n q.shots) then 14Z
  else if not (times_fine q.shots) then 15Z else if not (qualities_fine q.shots) then 16Z else if not (bands_fine q.shots) then 17Z
  else if not (modis_times q.seens) then 15Z else if not (modis_values q.seens && centres_fine q.centres) then 17Z else if not (modis_qualities q.seens && among 0Z q.fit_to 3Z) then 16Z
  else if not (classes_fine q.centres && all_among 0Z q.leave 255Z) then 19Z else if not (among 0Z q.mark 10Z) then 20Z else if not (among 0Z q.reach 400Z) then 21Z
  else if not (among 2Z q.pairs 400Z && among 1Z q.least days) then 22Z else if not (scale_fine q.by && scale_fine q.far_by) then 18Z else 0Z

let (one_among @ total) (low : t) (v : t) (high : t) : {u : unit | among low v high === not (Plain.outside low v high) && among low v high === not (Plain_values.off low v high)} = among_def low v high; Plain.outside_def low v high; Plain_values.off_def low v high
let (one_maybe @ total) (low : t) (v : t option) (high : t) : {u : unit | maybe_among low v high === not (Plain_image.known_outside low v high) && maybe_among low v high === not (In_fits.Plain_series.off_or_none low v high)} =
  maybe_among_def low v high; Plain_image.known_outside_def low v high; In_fits.Plain_series.off_or_none_def low v high; match v with Some v -> one_among low v high | None -> ()
let rec (masks_are @ total) (l : t list) : {u : unit | all_among 0Z l 65_535Z === not (Plain_values.some_off l)} = all_among_def 0Z l 65_535Z; Plain_values.some_off_def l; match l with [] -> () | v :: r -> one_among 0Z v 65_535Z; masks_are r
let rec (left_are @ total) (l : t list) : {u : unit | all_among 0Z l 255Z === not (Plain_crop.odd_class l)} = all_among_def 0Z l 255Z; Plain_crop.odd_class_def l; match l with [] -> () | v :: r -> one_among 0Z v 255Z; left_are r
let rec (marks_are @ total) (l : t option list) : {u : unit | all_maybe 0Z l 65_535Z === not (Plain_image.odd_number l)} = all_maybe_def 0Z l 65_535Z; Plain_image.odd_number_def l; match l with [] -> () | v :: r -> one_maybe 0Z v 65_535Z; marks_are r
let rec (lines_are @ total) (l : Asked_spec.line list) : {u : unit | lines_fine l === not (Plain_values.bad_line l)} =
  lines_fine_def l; Plain_values.bad_line_def l; match l with [] -> () | k :: r -> one_among 1Z k.Asked_spec.m 1_000_000_000Z; one_among 1Z k.Asked_spec.d 1_000_000_000Z; one_among (-1_000_000_000_000Z) k.Asked_spec.c 1_000_000_000_000Z; lines_are r
let (range_is @ total) (n : Asked_spec.limits option) : {u : unit | range_fine n === not (Plain_values.bad_limits n)} =
  range_fine_def n; Plain_values.bad_limits_def n; match n with None -> () | Some n -> one_among (-1_000_000_000_000Z) n.Asked_spec.lo 1_000_000_000_000Z; one_among (-1_000_000_000_000Z) n.Asked_spec.hi 1_000_000_000_000Z; one_among 1Z n.Asked_spec.below_by 1_000_000_000Z
let rec (sensors_are @ total) (l : Chain_spec.sensor list) : {u : unit | sensors_fine l === not (Plain_image.odd_sensor l) && sensors_short l === not (Plain_image.long_sensor l)} =
  sensors_fine_def l; sensors_short_def l; Plain_image.odd_sensor_def l; Plain_image.long_sensor_def l;
  match l with [] -> () | s :: r -> masks_are s.Chain_spec.masks; lines_are s.Chain_spec.for_p; lines_are s.Chain_spec.for_q; range_is s.Chain_spec.range; sensors_are r
let (number_is @ total) (s : Chain_spec.stored) : {u : unit | number_fine s === not (Plain_image.odd_stored s)} = number_fine_def s; Plain_image.odd_stored_def s; one_maybe (-10_000_000_000_000_000Z) s.Chain_spec.n 10_000_000_000_000_000Z; one_among 0Z s.Chain_spec.e 149Z
let rec (numbers_are @ total) (l : Chain_spec.stored list) : {u : unit | numbers_fine l === not (Plain_crop.odd_numbers l)} = numbers_fine_def l; Plain_crop.odd_numbers_def l; match l with [] -> () | s :: r -> number_is s; numbers_are r
let rec (shots_are @ total) (n : t) (l : Chain_spec.shot list) :
    {u : unit | named n l === not (Plain_image.nameless n l) && times_fine l === not (Plain_image.odd_time l) && qualities_fine l === not (Plain_image.odd_quality l) && bands_fine l === not (Plain_image.odd_value l)} =
  named_def n l; times_fine_def l; qualities_fine_def l; bands_fine_def l; Plain_image.nameless_def n l; Plain_image.odd_time_def l; Plain_image.odd_quality_def l; Plain_image.odd_value_def l;
  match l with [] -> () | s :: r -> one_among 1Z s.Chain_spec.made_by n; one_among 0Z s.Chain_spec.time 10_000_000_000_000Z; marks_are s.Chain_spec.qualities; number_is s.Chain_spec.stored_p; number_is s.Chain_spec.stored_q; shots_are n r
let rec (modis_are @ total) (l : In_fits.Asked_spec.seen list) :
    {u : unit | modis_times l === not (In_fits.Plain_series.seen_too_late l) && modis_values l === not (In_fits.Plain_series.bad_green l) && modis_qualities l === not (In_fits.Plain_series.bad_quality l) && In_fits.Asked_spec.many_seens l = In_fits.Plain_series.seen_count l} =
  modis_times_def l; modis_values_def l; modis_qualities_def l; In_fits.Plain_series.seen_too_late_def l; In_fits.Plain_series.bad_green_def l; In_fits.Plain_series.bad_quality_def l; In_fits.Asked_spec.many_seens_def l; In_fits.Plain_series.seen_count_def l;
  match l with [] -> () | s :: r -> among_def 0Z s.In_fits.Asked_spec.taken 10_000_000_000_000Z; In_fits.Plain_series.bad_time_def s.In_fits.Asked_spec.taken; one_maybe (-1_000_000_000Z) s.In_fits.Asked_spec.green 1_000_000_000Z; one_maybe 0Z s.In_fits.Asked_spec.quality 3Z; modis_are r
let rec (centres_are @ total) (n : t) (l : one_centre list) : {u : unit | centres_fine l === not (Plain_crop.odd_centre l) && classes_fine l === not (Plain_crop.odd_kind l) && centres_long n l === not (Plain_crop.uneven_centre n l)} =
  centres_fine_def l; classes_fine_def l; centres_long_def n l; Plain_crop.odd_centre_def l; Plain_crop.odd_kind_def l; Plain_crop.uneven_centre_def n l; match l with [] -> () | c :: r -> numbers_are c.numbers; one_among 0Z c.kind 255Z; centres_are n r
let rec (many_are @ total) (l : t option list) (m : t list) : {u : unit | as_many l m === Plain_image.same_number l m} = as_many_def l m; Plain_image.same_number_def l m; match l, m with _ :: l, _ :: m -> many_are l m | _ -> ()
let rec (named_is @ total) (k : t) (l : Chain_spec.sensor list) : {u : unit | sensor_named k l === Plain_image.sensor_of l k} = sensor_named_def k l; Plain_image.sensor_of_def l k; match l with [] -> () | _ :: r -> named_is (k - 1Z) r
let rec (met_are @ total) (c : Chain_spec.chain) (l : Chain_spec.shot list) : {u : unit | masks_met c.Chain_spec.sensors l === not (Plain_image.uneven c l)} =
  masks_met_def c.Chain_spec.sensors l; Plain_image.uneven_def c l; match l with [] -> () | s :: r -> named_is s.Chain_spec.made_by c.Chain_spec.sensors; (match Plain_image.sensor_of c.Chain_spec.sensors s.Chain_spec.made_by with Some k -> many_are s.Chain_spec.qualities k.Chain_spec.masks | None -> ()); met_are c r
let (scale_is @ total) (s : scale) : {u : unit | scale_fine s === not (In_fits.Plain_series.bad_scale s)} = scale_fine_def s; In_fits.Plain_series.bad_scale_def s; among_def 1Z s.a 1_000_000_000Z; among_def 1Z s.b 1_000_000_000Z
let (days_are @ total) (q : crop) : {u : unit | dates_fine q === not (Plain_crop.wrong_dates q) && how_many_dates q = Crop_spec.many_dates q} =
  dates_fine_def q; Plain_crop.wrong_dates_def q; how_many_dates_def q; Crop_spec.many_dates_def q; one_among 0Z q.first 84_005Z; one_among 0Z q.last 84_005Z; one_among 1Z q.step 366Z; one_among 1Z q.length 366Z; one_among 0Z q.ahead 366Z; one_among 0Z q.behind 366Z

(* The answer is the number of the refusal alone, or 0 and the figures. *)
let (refused_when @ total) (q : crop) : {u : unit | Question_spec.answer q === (let why = why_not q in if why <> 0Z then [ Some why ] else Some 0Z :: Crop_spec.figures q)} =
  Question_spec.answer_def q; why_not_def q; let days = how_many_dates q in let n = Chain_spec.many_sensors q.sensors in days_are q; chain_of_def q; met_are (chain_of q) q.shots; Refusal_laws.even_is q; Refusal_laws.refusal_is q; Plain_crop.no_question_def q; Plain_crop.checks_def q; Refusal_laws.dates_are q;
  (if dates_fine q then Refusal_laws.dates_counted q else ()); centres_are days q.centres; sensors_are q.sensors; shots_are n q.shots; modis_are q.seens; left_are q.leave; one_among 1Z n 8Z; one_among 0Z q.fit_to 3Z; one_among 0Z q.mark 10Z; one_among 0Z q.reach 400Z; one_among 2Z q.pairs 400Z; one_among 1Z q.least days;
  scale_is q.by; scale_is q.far_by; Cell_spec.refuse_def 2Z; Cell_spec.refuse_def (Crop_spec.refusal q);
  match Plain_crop.checks q with
  | c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: c13 :: c14 :: _ ->
    let open_ (c : Common_plain.check) (l : Common_plain.check list) : {u : unit | Common_plain.first_reason (c :: l) = (if c.Common_plain.holds_ then c.Common_plain.code else Common_plain.first_reason l)} = Refusal_laws.first_of c l in
    Common_plain.first_reason_def []; open_ c14 []; open_ c13 [ c14 ]; open_ c12 [ c13; c14 ]; open_ c11 [ c12; c13; c14 ]; open_ c10 [ c11; c12; c13; c14 ]; open_ c9 [ c10; c11; c12; c13; c14 ]; open_ c8 [ c9; c10; c11; c12; c13; c14 ]; open_ c7 [ c8; c9; c10; c11; c12; c13; c14 ];
    open_ c6 [ c7; c8; c9; c10; c11; c12; c13; c14 ]; open_ c5 [ c6; c7; c8; c9; c10; c11; c12; c13; c14 ]; open_ c4 [ c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ]; open_ c3 [ c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ];
    open_ c2 [ c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ]; open_ c1 [ c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ]
  | _ -> ()

(* {1 What stands for each date}  From the images to the figures of a date: whether it has a value of its own, one of MODIS, and the line, and what the value is. *)

(* The value of a band of an image that names sensor [k]: none when a quality number is missing or shares a bit with its mask, and else what [known] makes of the stored number. *)
let[@def] value_by (k : Chain_spec.sensor) (s : Chain_spec.shot) (second : bool) : Frac_spec.frac option =
  if Plain_image.is_dim s.Chain_spec.qualities k.Chain_spec.masks then None
  else if second then Plain_image.known s.Chain_spec.stored_q k.Chain_spec.for_q k.Chain_spec.range else Plain_image.known s.Chain_spec.stored_p k.Chain_spec.for_p k.Chain_spec.range
(* The question of native/image_chains whose sensors, `below` and `zero` are those of [q]: it says what the index of an image is. *)
let[@def] asked_index (q : crop) : Chain_spec.chain =
  { Chain_spec.what = Chain_spec.Middle; way = 0Z; w2 = 0Z; w3 = 0Z; w4 = 0Z; w5 = 0Z; how = 0Z; zone = 0Z; strict = q.strict; zeroed = q.zeroed; scale = { Asked_spec.a = 1Z; b = 1Z }; sensors = q.sensors; shots = q.shots }
(* A time from the first moment of day [from] on, and in front of that of day [stop]. *)
let[@def] in_days (from : t) (stop : t) (time : t) : bool = 86_400_000Z * from <= time && time < 86_400_000Z * stop
let[@def] rec some_image (q : crop) (d : t) (l : Chain_spec.shot list) : bool =
  match l with [] -> false | s :: r -> (in_days d (stop_of q d) s.Chain_spec.time && is_there (Plain_image.own_index (asked_index q) s)) || some_image q d r
let[@def] rec some_modis (q : crop) (d : t) (l : In_fits.Asked_spec.seen list) : bool =
  match l with [] -> false | s :: r -> (in_days (d - q.ahead) (d + q.behind) s.In_fits.Asked_spec.taken && is_some s.In_fits.Asked_spec.green) || some_modis q d r
(* The indices of the images in the window of date [d], and the values and qualities of MODIS beside it. *)
let[@def] its_indices (q : crop) (d : t) : frac list = Plain_means.values_of (asked_index q) Plain_means.Of_index d (stop_of q d) q.shots
let[@def] its_modis (q : crop) (d : t) : frac list = In_fits.Plain_series.greens (d - q.ahead) (d + q.behind) q.seens
let[@def] its_quality (q : crop) (d : t) : frac =
  let l = In_fits.Plain_series.grades (d - q.ahead) (d + q.behind) q.seens in
  match l with [] -> { top = 3Z; low = 1Z } | _ :: _ -> if q.worst then Plain_middle.at_place l (Plain_middle.size_of l) l else Plain_middle.centre l
(* The pairs of all dates from [d] on: a value of each kind, and a quality that is no worse than `fit to`. *)
let[@def] rec its_pairs (q : crop) (d : t) : Line_spec.pair list =
  if q.step <= 0Z || q.last < d then []
  else if some_image q d q.shots && some_modis q d q.seens && (its_quality q d).top <= q.fit_to * (its_quality q d).low then { Line_spec.x = Plain_middle.centre (its_modis q d); y = Plain_middle.centre (its_indices q d) } :: its_pairs q (d + q.step)
  else its_pairs q (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] rec how_many_pairs (l : Line_spec.pair list) : t = match l with [] -> 0Z | _ :: r -> 1Z + how_many_pairs r
(* There are `pairs` of them or more, and not all have the same value of MODIS. *)
let[@def] is_line (q : crop) (l : Line_spec.pair list) : bool = q.pairs <= how_many_pairs l && (Plain_line.fit_of l).Plain_line.wide <> 0Z
(* The mark of a value from the line, by its quality. *)
let[@def] mark_by (g : frac) : t = if g.top = 0Z then 8Z else if g.top = g.low then 5Z else if g.top < g.low || g.top < 2Z * g.low then 10Z else 2Z
(* The value of a date before a gap is filled, when its mark is `mark` or more. *)
let[@def] its_kept (q : crop) (l : Line_spec.pair list) (d : t) : frac option =
  if some_image q d q.shots then (if q.mark <= 10Z then Some (Plain_middle.centre (its_indices q d)) else None)
  else if some_modis q d q.seens && is_line q l && q.mark <= mark_by (its_quality q d) then Some (Plain_line.height (Plain_line.fit_of l) (Plain_middle.centre (its_modis q d))) else None
(* The first date with such a value from day [u] on back or forth, no more than `reach` days from [d], as its day and its value. *)
let[@def] rec one_before (q : crop) (l : Line_spec.pair list) (d : t) (u : t) : (t * frac) option =
  if q.step <= 0Z || u < q.first || q.reach < d - u then None else match its_kept q l u with Some v -> Some (u, v) | None -> one_before q l d (u - q.step)
[@@decreases if u < q.first then 0Z else u - q.first + 1Z]
let[@def] rec one_behind (q : crop) (l : Line_spec.pair list) (d : t) (u : t) : (t * frac) option =
  if q.step <= 0Z || q.last < u || q.reach < u - d then None else match its_kept q l u with Some v -> Some (u, v) | None -> one_behind q l d (u + q.step)
[@@decreases if q.last < u then 0Z else q.last - u + 1Z]
(* On the straight line through (u, v) and (w, x) at [d]: (v (w - d) + x (d - u)) / (w - u). *)
let[@def] on_way (u : t) (v : frac) (w : t) (x : frac) (d : t) : frac = { top = v.top * x.low * (w - d) + x.top * v.low * (d - u); low = v.low * x.low * (w - u) }
(* The value of a date in the full series. *)
let[@def] its_value (q : crop) (l : Line_spec.pair list) (d : t) : frac option =
  match its_kept q l d with
  | Some v -> Some v
  | None ->
    (match one_before q l d (d - q.step), one_behind q l d (d + q.step) with
      | Some (u, v), Some (w, x) -> Some (on_way u v w x d) | Some (_, v), None -> if q.both_sides then None else Some v | None, Some (_, x) -> if q.both_sides then None else Some x | None, None -> None)
let[@def] is_shown (v : t option) (x : frac option) (s : scale) : bool = match x with None -> is_none v | Some x -> In_fits.Plain_series.is_near v x s
(* The figures of the dates from [d] on: four for each, and nothing behind the last. The value shown is the nearest whole number to a / b times that of the full series. The way of a gap
   is told by [gaps_told] of reader.ml. *)
let[@def] rec dates_told (q : crop) (l : Line_spec.pair list) (d : t) (r : t option list) : bool @ ghost = ghost_ (
  if q.step <= 0Z || q.last < d then r === []
  else match r with
    | v :: way :: mark :: _ :: s ->
      let own = some_image q d q.shots in let modis = some_modis q d q.seens in
      way === Some (if own then 0Z else if not modis then 2Z else if is_line q l then 1Z else 3Z)
      && mark === (if own then Some 10Z else if modis && is_line q l then Some (mark_by (its_quality q d)) else None)
      && is_shown v (its_value q l d) q.by
      && dates_told q l (d + q.step) s
    | _ -> false)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

let (days_told @ total) (from : t) (stop : t) (time : t) : {u : unit | in_days from stop time === Common_plain.falls_in from stop 0Z time} =
  let w = { Window_spec.from; behind = stop } in in_days_def from stop time; Common_laws.in_is 0Z w time; Window_spec.is_in_def 0Z w time
let rec (image_told @ total) (q : crop) (d : t) (l : Chain_spec.shot list) : {u : unit | some_image q d l === not (In_fits.Plain_series.none_in (Plain_means.values_of (asked_index q) Plain_means.Of_index d (stop_of q d) l))} =
  let c = asked_index q in some_image_def q d l; asked_index_def q; Plain_means.values_of_def c Plain_means.Of_index d (stop_of q d) l; In_fits.Plain_series.none_in_def (Plain_means.values_of c Plain_means.Of_index d (stop_of q d) l);
  match l with [] -> () | s :: r -> image_told q d r; days_told d (stop_of q d) s.Chain_spec.time; Plain_means.value_of_def c Plain_means.Of_index s; is_there_def (Plain_image.own_index c s); In_fits.Plain_series.none_in_def (Plain_means.values_of c Plain_means.Of_index d (stop_of q d) r)
let rec (modis_told @ total) (q : crop) (d : t) (l : In_fits.Asked_spec.seen list) : {u : unit | some_modis q d l === not (In_fits.Plain_series.none_in (In_fits.Plain_series.greens (d - q.ahead) (d + q.behind) l))} =
  let from = d - q.ahead in let stop = d + q.behind in some_modis_def q d l; In_fits.Plain_series.greens_def from stop l; In_fits.Plain_series.none_in_def (In_fits.Plain_series.greens from stop l);
  match l with [] -> () | s :: r -> modis_told q d r; days_told from stop s.In_fits.Asked_spec.taken; is_some_def s.In_fits.Asked_spec.green; In_fits.Plain_series.none_in_def (In_fits.Plain_series.greens from stop r)
(* The lists of the second statement are these. *)
let (lists_told @ total) (q : crop) (d : t) :
    {u : unit | Plain_crop.own_list q d === its_indices q d && Plain_crop.far_list q d === its_modis q d && Plain_crop.grade_of q d === its_quality q d && In_fits.Plain_series.none_in (its_indices q d) === not (some_image q d q.shots) && In_fits.Plain_series.none_in (its_modis q d) === not (some_modis q d q.seens)} =
  let s = series_of q in Plain_crop.own_list_def q d; Plain_crop.own_stop_def q d; stop_of_def q d; chain_of_def q; asked_index_def q; its_indices_def q d; series_of_def q; Plain_crop.far_list_def q d; In_fits.Plain_series.seen_values_def s d; its_modis_def q d; Plain_crop.grade_of_def q d; In_fits.Plain_series.grade_at_def s d; its_quality_def q d;
  In_fits.Plain_series.none_in_def (In_fits.Plain_series.grades (d - q.ahead) (d + q.behind) q.seens); image_told q d q.shots; modis_told q d q.seens
let rec (pairs_told @ total) (q : crop) (d : t) : {u : unit | Plain_crop.used q d === its_pairs q d} =
  Plain_crop.used_def q d; its_pairs_def q d; if q.step <= 0Z || q.last < d then () else begin lists_told q d; Plain_crop.is_pair_def q d; pairs_told q (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (wide_same @ total) (c : t) (d : t) (l : Plain_line.point list) : {u : unit | Plain_line.how_many (Plain_line.widened c d l) = Plain_line.how_many l} =
  Plain_line.widened_def c d l; Plain_line.how_many_def l; Plain_line.how_many_def (Plain_line.widened c d l); match l with [] -> () | _ :: r -> wide_same c d r
let rec (pairs_counted @ total) (l : Line_spec.pair list) : {u : unit | Plain_line.how_many (Plain_line.points l) = how_many_pairs l} =
  Plain_line.points_def l; how_many_pairs_def l; Plain_line.how_many_def (Plain_line.points l); match l with [] -> () | p :: r -> pairs_counted r; wide_same p.Line_spec.x.low p.Line_spec.y.low (Plain_line.points r)
let (line_is @ total) (q : crop) : {u : unit | let l = its_pairs q q.first in Plain_crop.fit_for q === Plain_line.fit_of l && (Plain_line.no_line (Plain_line.fit_of l) q.pairs = 0Z) === is_line q l} =
  let l = its_pairs q q.first in pairs_told q q.first; Plain_crop.fit_for_def q; is_line_def q l; Plain_line.no_line_def (Plain_line.fit_of l) q.pairs; Plain_line.fit_of_def l; pairs_counted l
let (kept_told @ total) (q : crop) (d : t) : {u : unit | Plain_crop.kept_at q (Plain_crop.fit_for q) d === its_kept q (its_pairs q q.first) d} =
  let f = Plain_crop.fit_for q in line_is q; lists_told q d; Plain_crop.kept_at_def q f d; Plain_crop.mark_at_def q f d; Plain_crop.value_at_def q f d; Plain_crop.way_at_def q f d; its_kept_def q (its_pairs q q.first) d;
  mark_by_def (its_quality q d); In_fits.Plain_series.mark_for_def (Plain_crop.grade_of q d)
let[@def] same_side (k : Plain_crop.kept option) (u : (t * frac) option) : bool @ ghost = ghost_ (match k, u with None, None -> true | Some k, Some (u, v) -> k.Plain_crop.on_day = u && k.Plain_crop.is_worth === v | _ -> false)
let rec (before_told @ total) (q : crop) (d : t) (u : t) : {w : unit | same_side (Plain_crop.back_from q (Plain_crop.fit_for q) d u) (one_before q (its_pairs q q.first) d u)} =
  let f = Plain_crop.fit_for q in let l = its_pairs q q.first in Plain_crop.back_from_def q f d u; one_before_def q l d u; same_side_def (Plain_crop.back_from q f d u) (one_before q l d u);
  if q.step <= 0Z || u < q.first || q.reach < d - u then () else begin kept_told q u; before_told q d (u - q.step) end
[@@decreases if u < q.first then 0Z else u - q.first + 1Z]
let rec (behind_told @ total) (q : crop) (d : t) (u : t) : {w : unit | same_side (Plain_crop.on_from q (Plain_crop.fit_for q) d u) (one_behind q (its_pairs q q.first) d u)} =
  let f = Plain_crop.fit_for q in let l = its_pairs q q.first in Plain_crop.on_from_def q f d u; one_behind_def q l d u; same_side_def (Plain_crop.on_from q f d u) (one_behind q l d u);
  if q.step <= 0Z || q.last < u || q.reach < u - d then () else begin kept_told q u; behind_told q d (u + q.step) end
[@@decreases if q.last < u then 0Z else q.last - u + 1Z]
let (value_told @ total) (q : crop) (d : t) : {u : unit | Plain_crop.full_at q (Plain_crop.fit_for q) d === its_value q (its_pairs q q.first) d} =
  let f = Plain_crop.fit_for q in let l = its_pairs q q.first in Plain_crop.full_at_def q f d; its_value_def q l d; kept_told q d; let s = Plain_crop.back_from q f d (d - q.step) in let e = Plain_crop.on_from q f d (d + q.step) in
  let u = one_before q l d (d - q.step) in let w = one_behind q l d (d + q.step) in before_told q d (d - q.step); behind_told q d (d + q.step); same_side_def s u; same_side_def e w;
  match s, e, u, w with Some s, Some e, Some (u, v), Some (w, x) -> Plain_crop.between_def s e d; on_way_def u v w x d | _ -> ()
let rec (dates_are @ total) (q : crop) (d : t) (r : {r : t option list | Plain_crop.dates_right q (Plain_crop.fit_for q) d r}) : {u : unit | dates_told q (its_pairs q q.first) d r} =
  let f = Plain_crop.fit_for q in let l = its_pairs q q.first in Plain_crop.dates_right_def q f d r; dates_told_def q l d r;
  if q.step <= 0Z || q.last < d then ()
  else match r with
    | v :: way :: mark :: how :: s ->
      dates_are q (d + q.step) s; line_is q; lists_told q d; value_told q d; Plain_crop.date_right_def q f d v way mark how; Plain_crop.way_at_def q f d; Plain_crop.mark_at_def q f d;
      is_shown_def v (its_value q l d) q.by; is_none_def v; In_fits.Plain_series.is_gone_def v; In_fits.Plain_series.is__def way (Plain_crop.way_at q f d); In_fits.Plain_series.is_gone_def mark;
      (match Plain_crop.mark_at q f d with Some m -> In_fits.Plain_series.is__def mark m | None -> ()); mark_by_def (its_quality q d); In_fits.Plain_series.mark_for_def (Plain_crop.grade_of q d)
    | _ -> ()
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

(* {1 The distance}  D of the answer is the nearest whole number to c / d times the sum over all dates with a value of the square of what lies between the series and the centre in the place
   that is given. The next class is that of the first centre of another class than which no such centre is nearer, and it has the distance of this one. *)

let[@def] square_of (v : frac) (c : Chain_spec.stored) : frac option =
  match c.Chain_spec.n with None -> None | Some n -> let b = Plain_image.power_of_2 c.Chain_spec.e in let x = n * v.low - v.top * b in Some { top = x * x; low = v.low * b * (v.low * b) }
let[@def] rec its_squares (q : crop) (l : Line_spec.pair list) (d : t) (c : Chain_spec.stored list) : frac list =
  match c with
  | [] -> []
  | n :: r -> (match its_value q l d with None -> its_squares q l (d + q.step) r | Some v -> (match square_of v n with None -> its_squares q l (d + q.step) r | Some x -> x :: its_squares q l (d + q.step) r))
let[@def] its_far (q : crop) (c : one_centre) : frac = let s = its_squares q (its_pairs q q.first) q.first c.numbers in { top = Plain_means.all_top s; low = Plain_means.all_low s }
let rec (squares_told @ total) (q : crop) (d : t) (c : Chain_spec.stored list) : {u : unit | Plain_crop.squares_from q (Plain_crop.fit_for q) d c === its_squares q (its_pairs q q.first) d c} =
  let l = its_pairs q q.first in Plain_crop.squares_from_def q (Plain_crop.fit_for q) d c; its_squares_def q l d c;
  match c with [] -> () | n :: r -> squares_told q (d + q.step) r; value_told q d; (match its_value q l d with Some v -> square_of_def v n; (match n.Chain_spec.n with Some k -> Plain_crop.apart_squared_def v k (Plain_image.power_of_2 n.Chain_spec.e) | None -> ()) | None -> ())
let (far_is @ total) (q : crop) (c : one_centre) : {u : unit | Plain_crop.far_of q (Plain_crop.fit_for q) c === its_far q c} = Plain_crop.far_of_def q (Plain_crop.fit_for q) c; its_far_def q c; squares_told q q.first c.numbers

let[@def] far_told (q : crop) (a : t option list) : bool @ ghost = ghost_ (
  match a with
  | kind :: why :: place :: far :: next :: next_far :: _ ->
    let f = Plain_crop.fit_for q in
    (match place with
      | Some p ->
        (match centre_at (p - 1Z) q.centres with Some c -> In_fits.Plain_series.is_near far (its_far q c) q.far_by | None -> false)
        && (match Plain_crop.chosen_in q f kind q.centres q.centres 1Z with
            | Some n -> next === Some n.Plain_crop.centre_.kind && not (next === kind) && In_fits.Plain_series.is_near next_far (its_far q n.Plain_crop.centre_) q.far_by | None -> is_none next && is_none next_far)
      | None -> is_none far && is_none kind && not (why === Some 0Z))
  | _ -> false)
let rec (chosen_at @ total) (q : crop) (but : t option) (l : one_centre list) (i : t) :
    {u : unit | match Plain_crop.chosen_in q (Plain_crop.fit_for q) but q.centres l i with Some c -> i <= c.Plain_crop.at_number && centre_at (c.Plain_crop.at_number - i) l === Some c.Plain_crop.centre_ | None -> true} =
  Plain_crop.chosen_in_def q (Plain_crop.fit_for q) but q.centres l i; centre_at_def 0Z l;
  match l with [] -> () | _ :: r -> chosen_at q but r (i + 1Z); (match Plain_crop.chosen_in q (Plain_crop.fit_for q) but q.centres r (i + 1Z) with Some c -> centre_at_def (c.Plain_crop.at_number - i) l | None -> ())

let rec (other_kind @ total) (q : crop) (k : t) (l : one_centre list) (i : t) : {u : unit | match Plain_crop.chosen_in q (Plain_crop.fit_for q) (Some k) q.centres l i with Some c -> c.Plain_crop.centre_.kind <> k | None -> true} =
  Plain_crop.chosen_in_def q (Plain_crop.fit_for q) (Some k) q.centres l i; match l with [] -> () | c :: r -> Plain_crop.usable_def q (Plain_crop.fit_for q) (Some k) c; other_kind q k r (i + 1Z)

(* The figures of a question that is not refused say all this. *)
let (figures_told @ total) (q : {q : crop | why_not q = 0Z}) :
    {u : unit | let a = Crop_spec.figures q in dates_told q (its_pairs q q.first) q.first (of_dates a) && far_told q a} =
  let a = Crop_spec.figures q in let f = Plain_crop.fit_for q in refused_when q; Question_spec.answer_def q; Cell_spec.refuse_def 2Z; Cell_spec.refuse_def (Crop_spec.refusal q); Rule_laws.good_is q; Kind_laws.figures_told q; Plain_crop.says_def q (Some 0Z :: a); of_dates_def a; far_told_def q a;
  match a with
  | kind :: why :: place :: far :: next :: next_far :: dates :: r ->
    dates_are q q.first r; Plain_crop.kind_right_def q f kind why place far next next_far dates; chosen_at q None q.centres 1Z; is_none_def next; is_none_def next_far; In_fits.Plain_series.is_gone_def next; In_fits.Plain_series.is_gone_def next_far; is_none_def far; is_none_def kind; In_fits.Plain_series.is_gone_def far; In_fits.Plain_series.is_gone_def kind; In_fits.Plain_series.is_gone_def place;
    let k = Plain_crop.known_dates q f q.first in In_fits.Plain_series.is__def why (if k < q.least then 1Z else 2Z);
    (match Plain_crop.chosen_in q f None q.centres q.centres 1Z with Some c ->
      In_fits.Plain_series.is__def place c.Plain_crop.at_number; let k = c.Plain_crop.centre_.kind in In_fits.Plain_series.is__def kind k; other_kind q k q.centres 1Z; far_is q c.Plain_crop.centre_;
      (match Plain_crop.chosen_in q f (Some k) q.centres q.centres 1Z with Some n -> far_is q n.Plain_crop.centre_; In_fits.Plain_series.is__def next n.Plain_crop.centre_.kind | None -> ()) | None -> ())
  | _ -> ()

(* {1 The nearest centre and the next class}  The place that is given and that of the next class are the first centres than which none that can be is nearer. For the next class only the centres of
   other classes than the one given can be. *)

let[@def] can_follow (q : crop) (but : t option) (r : t option list) (c : one_centre) : bool = can_be q.leave r c && (match but with None -> true | Some k -> c.kind <> k)
(* Each centre of [l] that can be is as far as [x] or farther, and in front of number [place] it is farther. The first of [l] has number [i]. *)
let[@def] rec none_before (q : crop) (but : t option) (r : t option list) (x : frac) (place : t) (l : one_centre list) (i : t) : bool =
  match l with
  | [] -> true
  | c :: s -> none_before q but r x place s (i + 1Z) && (not (can_follow q but r c) || (let y = its_far q c in if i < place then x.top * y.low < y.top * x.low else x.top * y.low <= y.top * x.low))
(* Centre number [place], counted from 1, is there, can be, and is the first of the nearest. *)
let[@def] is_first (q : crop) (but : t option) (r : t option list) (place : t) : bool =
  match centre_at (place - 1Z) q.centres with Some c -> 1Z <= place && can_follow q but r c && none_before q but r (its_far q c) place q.centres 1Z | None -> false

let rec (hole_told @ total) (q : crop) (d : t) (l : {l : Chain_spec.stored list | many_stored l = Plain_crop.dates_on q d}) (r : {r : t option list | dates_told q (its_pairs q q.first) d r}) :
    {u : unit | Plain_crop.has_hole q (Plain_crop.fit_for q) d l === not (has_all l r)} =
  let f = Plain_crop.fit_for q in many_stored_def l; Plain_crop.dates_on_def q d; dates_told_def q (its_pairs q q.first) d r; Plain_crop.has_hole_def q f d l; has_all_def l r;
  if q.step <= 0Z || q.last < d then (match l with [] -> () | _ :: k -> Form_laws.stored_up k)
  else begin
    Far_laws.dates_up q (d + q.step);
    match l, r with
    | c :: k, v :: _ :: _ :: _ :: s -> hole_told q (d + q.step) k s; value_told q d; is_some_def v; is_some_def c.Chain_spec.n; is_shown_def v (its_value q (its_pairs q q.first) d) q.by; is_none_def v; (match its_value q (its_pairs q q.first) d with Some x -> In_fits.Plain_series.is_near_def v x q.by | None -> ())
    | _ -> () end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (left_told @ total) (v : t) (l : t list) : {u : unit | Plain_crop.is_left v l === on_list v l} = Plain_crop.is_left_def v l; on_list_def v l; match l with [] -> () | _ :: r -> left_told v r
let (follows @ total) (q : crop) (but : t option) (r : {r : t option list | dates_told q (its_pairs q q.first) q.first r}) (c : {c : one_centre | many_stored c.numbers = Plain_crop.dates_on q q.first}) :
    {u : unit | Plain_crop.usable q (Plain_crop.fit_for q) but c === can_follow q but r c} =
  Plain_crop.usable_def q (Plain_crop.fit_for q) but c; can_follow_def q but r c; can_be_def q.leave r c; left_told c.kind q.leave; hole_told q q.first c.numbers r
(* No centre of [l] that can be is nearer than [x]. *)
let rec (behind_all @ total) (q : crop) (but : t option) (r : {r : t option list | dates_told q (its_pairs q q.first) q.first r}) (x : one_centre) (place : t)
    (l : {l : one_centre list | Plain_crop.none_nearer q (Plain_crop.fit_for q) but x l && Kind_laws.centres_good q l}) (i : {i : t | place <= i}) : {u : unit | none_before q but r (its_far q x) place l i} =
  let f = Plain_crop.fit_for q in Plain_crop.none_nearer_def q f but x l; Kind_laws.centres_good_def q l; none_before_def q but r (its_far q x) place l i;
  match l with [] -> () | c :: s -> behind_all q but r x place s (i + 1Z); follows q but r c; far_is q c; far_is q x; Plain_middle.smaller_value_def (its_far q c) (its_far q x)
let rec (first_told @ total) (q : crop) (but : t option) (r : {r : t option list | dates_told q (its_pairs q q.first) q.first r})
    (l : {l : one_centre list | Far_laws.all_low_far q l && Kind_laws.centres_good q l}) (i : t) :
    {u : unit | match Far_laws.near_in q but l i with None -> true | Some g -> i <= g.Plain_crop.at_number && can_follow q but r g.Plain_crop.centre_ && none_before q but r (its_far q g.Plain_crop.centre_) g.Plain_crop.at_number l i} =
  Far_laws.near_in_def q but l i; Far_laws.all_low_far_def q l; Kind_laws.centres_good_def q l;
  match l with
  | [] -> ()
  | c :: s ->
    first_told q but r s (i + 1Z); Far_laws.near_best q but l i; follows q but r c; far_is q c; Far_laws.far_centre_def q c;
    (match Far_laws.near_in q but l i with
      | None -> ()
      | Some g ->
        let x = g.Plain_crop.centre_ in far_is q x; Far_laws.far_centre_def q x; Plain_middle.smaller_value_def (its_far q x) (its_far q c); none_before_def q but r (its_far q x) g.Plain_crop.at_number l i;
        if g.Plain_crop.at_number = i then begin behind_all q but r x i l i; none_before_def q but r (its_far q x) i l i end else ())
let (nearest_first @ total) (q : {q : crop | Date_laws.is_good q && Kind_laws.centres_good q q.centres}) (but : t option)
    (r : {r : t option list | dates_told q (its_pairs q q.first) q.first r}) :
    {u : unit | match Plain_crop.chosen_in q (Plain_crop.fit_for q) but q.centres q.centres 1Z with None -> true | Some c -> is_first q but r c.Plain_crop.at_number} =
  Date_laws.is_good_def q; let w = Kind_laws.last_unit q in Kind_laws.last_is q; Kind_laws.near_is q w (Crop_spec.wholes w (Kind_laws.all_values q)) but q.centres 1Z; Far_laws.chosen_first q but q.centres; first_told q but r q.centres 1Z; chosen_at q but q.centres 1Z;
  match Plain_crop.chosen_in q (Plain_crop.fit_for q) but q.centres q.centres 1Z with None -> () | Some c -> is_first_def q but r c.Plain_crop.at_number
(* The place that is given is the first of the nearest. Where a next class is given, it and its distance are those of the centre with the number that this function gives, which is the first of the nearest of
   another class. *)
let[@def] next_told (q : crop) (a : t option list) (n : t) : bool @ ghost = ghost_ (
  match a with
  | kind :: _ :: place :: _ :: next :: next_far :: _ ->
    (match place with Some p -> is_first q None (of_dates a) p | None -> true)
    && (match next with None -> true | Some k -> is_first q kind (of_dates a) n && (match centre_at (n - 1Z) q.centres with Some c -> c.kind = k && In_fits.Plain_series.is_near next_far (its_far q c) q.far_by | None -> false))
  | _ -> false)
let (next_is_nearest @ total) (q : {q : crop | why_not q = 0Z}) : {n : t | next_told q (Crop_spec.figures q) n} =
  let a = Crop_spec.figures q in let f = Plain_crop.fit_for q in
  let n = (match a with kind :: _ -> (match Plain_crop.chosen_in q f kind q.centres q.centres 1Z with Some c -> c.Plain_crop.at_number | None -> 0Z) | [] -> 0Z) in
  figures_told q; refused_when q; Question_spec.answer_def q; Cell_spec.refuse_def 2Z; Cell_spec.refuse_def (Crop_spec.refusal q); Rule_laws.good_is q; Kind_laws.figures_told q; Refusal_laws.even_is q; Plain_crop.no_question_def q; Refusal_laws.refusal_is q; days_are q; why_not_def q; Plain_crop.says_def q (Some 0Z :: a); of_dates_def a; next_told_def q a n;
  (match a with
  | kind :: why :: place :: far :: next :: next_far :: dates :: r ->
    Plain_crop.kind_right_def q f kind why place far next next_far dates; In_fits.Plain_series.is_gone_def next; In_fits.Plain_series.is_gone_def place;
    (match Plain_crop.chosen_in q f None q.centres q.centres 1Z with Some c ->
      let k = c.Plain_crop.centre_.kind in In_fits.Plain_series.is__def place c.Plain_crop.at_number; In_fits.Plain_series.is__def kind k; nearest_first q None r; nearest_first q (Some k) r; chosen_at q (Some k) q.centres 1Z;
      (match Plain_crop.chosen_in q f (Some k) q.centres q.centres 1Z with Some n -> far_is q n.Plain_crop.centre_; In_fits.Plain_series.is__def next n.Plain_crop.centre_.kind | None -> ()) | None -> ())
  | _ -> ()); n
