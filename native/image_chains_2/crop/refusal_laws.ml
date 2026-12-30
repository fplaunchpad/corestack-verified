(* Both statements refuse the same questions for the same reason, and find the same lines to be no question. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Crop_form
open Crop_spec
open Plain_crop

let (is_there @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (outside low v high)} = in__def low v high; outside_def low v high
let (dates_are @ total) (q : crop) : {u : unit | dates_in q === not (wrong_dates q)} =
  dates_in_def q; wrong_dates_def q; is_there 0Z q.first 84_005Z; is_there 0Z q.last 84_005Z; is_there 1Z q.step 366Z; is_there 1Z q.length 366Z; is_there 0Z q.ahead 366Z; is_there 0Z q.behind 366Z
let (one_more @ total) (x : t) (s : {s : t | 0Z < s}) : {u : unit | (x + s) / s = x / s + 1Z} =
  let a = x / s in let b = (x + s) / s in let _ : {u : unit | a * s <= x && x < a * s + s && b * s <= x + s && x + s < b * s + s} = () in let _ : {u : unit | (b - a - 1Z) * s = b * s - a * s - s} = () in
  if b < a + 1Z then (let _ : {u : unit | (a + 1Z - b) * s = a * s + s - b * s && s <= (a + 1Z - b) * s} = () in ()) else if a + 1Z < b then (let _ : {u : unit | s <= (b - a - 1Z) * s} = () in ()) else ()
let rec (counted @ total) (q : {q : crop | 0Z < q.step}) (d : {d : t | d <= q.last}) : {u : unit | dates_on q d = (q.last - d) / q.step + 1Z} =
  let e = d + q.step in dates_on_def q d; one_more (q.last - e) q.step; if q.last < e then begin dates_on_def q e; let _ : {u : unit | (q.last - d) / q.step = 0Z} = () in () end else counted q e
[@@decreases q.last - d + 1Z]
let (dates_counted @ total) (q : {q : crop | dates_in q}) : {u : unit | many_dates q = dates_on q q.first && 1Z <= many_dates q && 0Z < q.step} =
  dates_in_def q; in__def 1Z q.step 366Z; many_dates_def q; counted q q.first; let _ : {u : unit | 0Z <= (q.last - q.first) / q.step} = () in ()
let rec (long_are @ total) (n : t) (l : one_centre list) : {u : unit | all_long n l === not (uneven_centre n l)} = all_long_def n l; uneven_centre_def n l; match l with [] -> () | _ :: r -> long_are n r
let (even_is @ total) (q : crop) : {u : unit | is_even q === not (no_question q)} =
  is_even_def q; no_question_def q; Range_laws.even_is (chain_of q) q.shots; dates_are q; if dates_in q then begin dates_counted q; long_are (many_dates q) q.centres end else ()

let rec (numbers_are @ total) (l : Chain_spec.stored list) : {u : unit | stored_there l === not (odd_numbers l)} = stored_there_def l; odd_numbers_def l; match l with [] -> () | s :: r -> numbers_are r; Range_laws.stored_is s
let rec (centres_are @ total) (l : one_centre list) : {u : unit | centres_there l === not (odd_centre l) && kinds_there l === not (odd_kind l)} =
  centres_there_def l; odd_centre_def l; kinds_there_def l; odd_kind_def l; match l with [] -> () | c :: r -> centres_are r; numbers_are c.numbers; is_there 0Z c.kind 255Z
let rec (kinds_are @ total) (l : t list) : {u : unit | all_kinds l === not (odd_class l)} = all_kinds_def l; odd_class_def l; match l with [] -> () | v :: r -> kinds_are r; is_there 0Z v 255Z
(* The images of MODIS, with the two statements of native/image_fits. *)
let rec (seens_are @ total) (l : In_fits.Asked_spec.seen list) :
    {u : unit | In_fits.Fits_spec.seen_times_in l === not (In_fits.Plain_series.seen_too_late l) && In_fits.Fits_spec.greens_in_range l === not (In_fits.Plain_series.bad_green l) && In_fits.Fits_spec.qualities_in_range l === not (In_fits.Plain_series.bad_quality l) && In_fits.Asked_spec.many_seens l = In_fits.Plain_series.seen_count l} =
  In_fits.Fits_spec.seen_times_in_def l; In_fits.Plain_series.seen_too_late_def l; In_fits.Fits_spec.greens_in_range_def l; In_fits.Plain_series.bad_green_def l; In_fits.Fits_spec.qualities_in_range_def l; In_fits.Plain_series.bad_quality_def l; In_fits.Asked_spec.many_seens_def l; In_fits.Plain_series.seen_count_def l;
  match l with
  | [] -> ()
  | s :: r -> seens_are r; In_fits.Fits_spec.in__def 0Z s.In_fits.Asked_spec.taken 10_000_000_000_000Z; In_fits.Plain_series.bad_time_def s.In_fits.Asked_spec.taken; In_fits.Near_laws.maybe_there (-1_000_000_000Z) s.In_fits.Asked_spec.green 1_000_000_000Z; In_fits.Near_laws.maybe_there 0Z s.In_fits.Asked_spec.quality 3Z

let (first_of @ total) (c : check) (l : check list) : {u : unit | first_reason (c :: l) = (if c.holds_ then c.code else first_reason l)} = first_reason_def (c :: l)
let (images_refused @ total) (q : crop) : {u : unit | let n = Chain_spec.many_sensors q.sensors in Image_spec.refusal (chain_of q) =
    (if outside 1Z n 8Z || 10_001Z <= Chain_spec.many_shots q.shots || Plain_image.long_sensor q.sensors then 13Z else if Plain_image.odd_sensor q.sensors || Plain_image.nameless n q.shots then 14Z else if Plain_image.odd_time q.shots then 15Z
     else if Plain_image.odd_quality q.shots then 16Z else if Plain_image.odd_value q.shots then 17Z else 0Z)} =
  let c = chain_of q in chain_of_def q; Range_laws.refusal_is c; let l1 = Plain_image.image_checks c in Plain_image.image_checks_def c; let s = c.Chain_spec.scale in Range_laws.scale_is s; Pixel_spec.scale_in_def s; Pixel_spec.in__def 1Z 1Z 1_000_000_000Z;
  match l1 with a :: b :: d :: e :: f :: g :: _ -> first_of a [ b; d; e; f; g ]; first_of b [ d; e; f; g ]; first_of d [ e; f; g ]; first_of e [ f; g ]; first_of f [ g ]; first_of g []; first_reason_def [] | _ -> ()
let (refusal_is @ total) (q : crop) : {u : unit | refusal q = first_reason (checks q)} =
  refusal_def q; dates_are q; is_sized_def q; images_refused q; seens_are q.seens; centres_are q.centres; kinds_are q.leave; is_there 0Z q.fit_to 3Z; is_there 0Z q.mark 10Z; is_there 0Z q.reach 400Z; is_there 2Z q.pairs 400Z; is_there 1Z q.least (many_dates q);
  In_fits.Near_laws.scale_is q.by; In_fits.Near_laws.scale_is q.far_by; checks_def q; if dates_in q then dates_counted q else ();
  match checks q with
  | c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: c9 :: c10 :: c11 :: c12 :: c13 :: c14 :: _ ->
    first_reason_def []; first_of c14 []; first_of c13 [ c14 ]; first_of c12 [ c13; c14 ]; first_of c11 [ c12; c13; c14 ]; first_of c10 [ c11; c12; c13; c14 ]; first_of c9 [ c10; c11; c12; c13; c14 ]; first_of c8 [ c9; c10; c11; c12; c13; c14 ];
    first_of c7 [ c8; c9; c10; c11; c12; c13; c14 ]; first_of c6 [ c7; c8; c9; c10; c11; c12; c13; c14 ]; first_of c5 [ c6; c7; c8; c9; c10; c11; c12; c13; c14 ]; first_of c4 [ c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ];
    first_of c3 [ c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ]; first_of c2 [ c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ]; first_of c1 [ c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; c12; c13; c14 ]
  | _ -> ()
