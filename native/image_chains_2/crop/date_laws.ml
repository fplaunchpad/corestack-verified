(* The first value of each date: what crop_spec.ml works out from the first date to the last is what plain_crop.ml says of a day. *)
open Bigint
open Word_spec
open Frac_spec
open Plain_middle
open Plain_line
open Crop_form
open Crop_spec
open Plain_crop

(* What a question has that is not refused. *)
let[@def] is_good (q : crop) : bool = not (Plain_image.odd_sensor q.sensors) && 0Z < q.step && 0Z < q.by.b && 0Z < q.far_by.b
let (chain_good @ total) (q : {q : crop | is_good q}) : {u : unit | Means_laws.good (chain_of q)} = is_good_def q; chain_of_def q; Means_laws.good_def (chain_of q)
let[@def] seen_of (q : crop) : Image_spec.seen list = Image_spec.all_seen (chain_of q) q.shots

(* {1 The lists of a date} *)

let[@def] is_list (v : frac option) (l : frac list) : bool @ ghost = ghost_ (match v with None -> In_fits.Plain_series.none_in l | Some v -> not (In_fits.Plain_series.none_in l) && v === centre l && 0Z < v.low)
let (date_told @ total) (q : {q : crop | is_good q}) (d : t) :
    {u : unit | let e = date_at q (seen_of q) d in is_list e.In_fits.Series_spec.own (own_list q d) && is_list e.In_fits.Series_spec.seen (far_list q d) && e.In_fits.Series_spec.grade === grade_of q d && 0Z < e.In_fits.Series_spec.grade.low} =
  let s = series_of q in let c = chain_of q in let l = seen_of q in seen_of_def q; date_at_def q l d; series_of_def q; chain_of_def q; let w = In_fits.Series_spec.own_window s d in In_fits.Series_spec.own_window_def s d; own_stop_def q d; own_list_def q d; far_list_def q d; grade_of_def q d;
  chain_good q; Means_laws.lists_are c w.Window_spec.from w.Window_spec.behind q.shots; let v = Means_spec.all_index (Means_spec.within 0Z w l) in In_fits.Series_laws.middle_told v; In_fits.Series_laws.date_is s d;
  let e = date_at q l d in is_list_def e.In_fits.Series_spec.own (own_list q d); is_list_def e.In_fits.Series_spec.seen (far_list q d)
let rec (pairs_are @ total) (q : {q : crop | is_good q}) (d : t) : {u : unit | In_fits.Series_spec.pairs_of q.fit_to (dates_from q (seen_of q) d) === used q d && Least_laws.proper (used q d)} =
  let l = dates_from q (seen_of q) d in is_good_def q; dates_from_def q (seen_of q) d; used_def q d; In_fits.Series_spec.pairs_of_def q.fit_to l; Least_laws.proper_def (used q d);
  if q.last < d then () else begin
    pairs_are q (d + q.step); date_told q d; let e = date_at q (seen_of q) d in is_list_def e.In_fits.Series_spec.own (own_list q d); is_list_def e.In_fits.Series_spec.seen (far_list q d);
    In_fits.Series_spec.pair_of_def q.fit_to e; is_pair_def q d; Least_laws.proper_def (used q (d + q.step)) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] line_sums (q : crop) : Line_spec.sums = Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to (dates_from q (seen_of q) q.first))
let (line_told @ total) (q : {q : crop | is_good q}) : {u : unit | In_fits.Series_laws.is_fit (line_sums q) (fit_for q) && In_fits.Series_spec.because q.pairs (line_sums q) = no_line  (fit_for q) q.pairs} = line_sums_def q; fit_for_def q; pairs_are q q.first; In_fits.Series_laws.fit_told (used q q.first) q.pairs

(* {1 The value of a date}  The two can have other upper and lower numbers. *)

let[@def] same_worth (v : frac option) (w : frac option) : bool =
  match v, w with None, None -> true | Some v, Some w -> 0Z < v.low && 0Z < w.low && v.top * w.low = w.top * v.low | _ -> false
let[@def] told_at (q : crop) (d : t) : told = told_of q (line_sums q) (date_at q (seen_of q) d)
let (told_is @ total) (q : {q : crop | is_good q}) (d : t) : {u : unit | let v = told_at q d in let f = fit_for q in same_worth v.value (value_at q f d) && v.way = way_at q f d && v.mark_is === mark_at q f d} =
  let e = date_at q (seen_of q) d in let s = line_sums q in let f = fit_for q in told_at_def q d; told_of_def q s e; date_told q d; line_told q; is_list_def e.In_fits.Series_spec.own (own_list q d); is_list_def e.In_fits.Series_spec.seen (far_list q d);
  let k = way_at q f d in way_at_def q f d; value_at_def q f d; mark_at_def q f d; same_worth_def (told_at q d).value (value_at q f d); no_line_def f q.pairs;
  match e.In_fits.Series_spec.own with Some _ -> () | None -> (match e.In_fits.Series_spec.seen with None -> () | Some x -> if k = 3Z then () else begin In_fits.Series_laws.height_told s f x; In_fits.Series_laws.mark_is e.In_fits.Series_spec.grade end)
(* The first values from day [d] on. *)
let[@def] rec told_from (q : crop) (d : t) : told list = if q.last < d || q.step <= 0Z then [] else told_at q d :: told_from q (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (all_told_is @ total) (q : crop) (d : t) : {u : unit | all_told q (line_sums q) (dates_from q (seen_of q) d) === told_from q d} =
  let l = dates_from q (seen_of q) d in dates_from_def q (seen_of q) d; all_told_def q (line_sums q) l; told_from_def q d; if q.last < d || q.step <= 0Z then () else begin told_at_def q d; all_told_is q (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (series_is @ total) (q : crop) : {u : unit | told_series q === told_from q q.first} = told_series_def q; seen_of_def q; line_sums_def q; all_told_is q q.first
