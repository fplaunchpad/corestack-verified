(* Sections 8 and 9: the second statement says what the definition says. *)
open Bigint
open Basic_spec
open Series_spec
open Plain
open Plain_laws
open Plain_series

(* {1 Section 8} *)

let (kept_is @ total) (drop : t list) (x : date) : {u : unit | value_kept drop x === good drop x && is_bad drop x === (match good drop x with None -> true | Some _ -> false)} =
  value_kept_def drop x; is_bad_def drop x; good_def drop x; match x.weight with None -> () | Some w -> one_of_is w drop
let rec (good_told @ total) (drop : t list) (l : date list) (more : t list) : {u : unit | maybes_written (good_said drop l) more === good_values drop l more} =
  good_said_def drop l; good_values_def drop l more; maybes_written_def (good_said drop l) more; match l with [] -> () | x :: rest -> good_told drop rest more; kept_is drop x
let rec (window_told @ total) (closed : bool) (first : t) (last : {b : t | first <= b}) (drop : t list) (l : date list) :
    {u : unit | let p = behind closed last in
      dates_at Everywhere l - dates_at (Before first) l - dates_at p l = window_count closed first last l
      && goods_at Everywhere drop l - goods_at (Before first) drop l - goods_at p drop l = good_count closed first last drop l && 0Z <= good_count closed first last drop l
      && sum_at Everywhere drop l - sum_at (Before first) drop l - sum_at p drop l = good_sum closed first last drop l} =
  let p = behind closed last in behind_def closed last; window_count_def closed first last l; good_count_def closed first last drop l; good_sum_def closed first last drop l;
  dates_at_def Everywhere l; dates_at_def (Before first) l; dates_at_def p l; goods_at_def Everywhere drop l; goods_at_def (Before first) drop l; goods_at_def p drop l;
  sum_at_def Everywhere drop l; sum_at_def (Before first) drop l; sum_at_def p drop l; yes_def true; yes_def false; one_if_def true; one_if_def false;
  match l with [] -> () | x :: rest -> window_told closed first last drop rest; in_window_def closed first last x; lies_def Everywhere x; lies_def (Before first) x; lies_def p x; kept_is drop x
let (green_told @ total) (closed : bool) (first : t) (last : {b : t | first <= b}) (drop : t list) (l : date list) : {u : unit | green_said closed first last drop l === green_answer closed first last drop l} =
  green_said_def closed first last drop l; green_answer_def closed first last drop l; window_told closed first last drop l; let k = good_count closed first last drop l in let s = good_sum closed first last drop l in
  let v = if k = 0Z then None else Some (nearest s k) in (if k = 0Z then () else rounded_is s k); let more = [ k; window_count closed first last l ] in
  maybe_is v more; maybes_is (good_said drop l) (maybe_written v more); good_told drop l (maybe_written v more)
let rec (dates_out @ total) (l : date list) : {u : unit | day_out l === not (Question_spec.days_right l) && ndvi_out l === not (Question_spec.ndvi_right l) && weight_out l === not (Question_spec.weights_right l)} =
  day_out_def l; ndvi_out_def l; weight_out_def l; Question_spec.days_right_def l; Question_spec.ndvi_right_def l; Question_spec.weights_right_def l;
  match l with [] -> () | x :: rest -> dates_out rest; out_is (-1_000_000Z) x.day 1_000_000Z; maybe_out_is (-10_000Z) x.ndvi 10_000Z; maybe_out_is 0Z x.weight 100Z
let (green_refused @ total) (g : Question_spec.green) : {u : unit | first_reason (green_reasons g.first_day g.last_day g.drop g.dates) === Question_spec.green_refusal g} =
  let first = g.first_day in let last = g.last_day in let drop = g.drop in let l = g.dates in
  green_reasons_def first last drop l; Question_spec.green_refusal_def g; reasons_end ();
  let r5 = { given_out = [ 84Z ]; holds_ = weight_out l || some_out 0Z 100Z drop } in let r4 = { given_out = [ 83Z ]; holds_ = ndvi_out l } in let r3 = { given_out = [ 82Z ]; holds_ = day_out l } in
  let r2 = { given_out = [ 81Z ]; holds_ = out (-1_000_000Z) first 1_000_000Z || out (-1_000_000Z) last 1_000_000Z || last < first } in
  first_reason_def [ r5 ]; first_reason_def [ r4; r5 ]; first_reason_def [ r3; r4; r5 ]; first_reason_def [ r2; r3; r4; r5 ]; first_reason_def (green_reasons first last drop l);
  amount_is l; amount_is drop; out_is (-1_000_000Z) first 1_000_000Z; out_is (-1_000_000Z) last 1_000_000Z; dates_out l; some_out_is 0Z 100Z drop;
  all_from_to_def (-1_000_000Z) 1_000_000Z [ first; last ]; all_from_to_def (-1_000_000Z) 1_000_000Z [ last ]; all_from_to_def (-1_000_000Z) 1_000_000Z []

(* {1 Section 9} *)

let[@def transparent] which (f : figure) : t = match f with Power -> 1Z | Peak -> 2Z | Days -> 3Z
let (figure_is @ total) (f : figure) (x : fire) : {u : unit | figure_of f x === fire_number (which f) x} = figure_of_def f x; fire_number_def (which f) x
let (times_part @ total) (v : t) (p : t) : {u : unit | v * p = p * v} = ()
let rec (sums_are @ total) (f : figure) (l : {l : fire list | Question_spec.insides_right l}) :
    {u : unit | inside_all l = all_parts l && inside_all l - inside_without f l = part_sum (which f) l && with_part f l = weighed_sum (which f) l && 0Z <= part_sum (which f) l && none_known f l === (part_sum (which f) l = 0Z)} =
  inside_all_def l; all_parts_def l; inside_without_def f l; part_sum_def (which f) l; with_part_def f l; weighed_sum_def (which f) l; none_known_def f l; Question_spec.insides_right_def l;
  match l with [] -> () | x :: rest -> sums_are f rest; figure_is f x; from_to_def 1Z x.inside 1_000_000Z; (match figure_of f x with None -> () | Some v -> times_part v x.inside)
let[@def transparent] both_of (a : t option) (b : t option) : t option = match a, b with None, m -> m | Some v, None -> Some v | Some v, Some w -> Some (if v < w then w else v)
let rec (peak_told @ total) (m : t option) (l : fire list) : {u : unit | peak_from m l === both_of m (largest_peak l)} =
  peak_from_def m l; largest_peak_def l; match l with [] -> () | x :: rest -> let next = both_of m x.peak in peak_told next rest
let (fires_told @ total) (years : {y : t | 0Z < y}) (least : t) (l : {l : fire list | Question_spec.insides_right l}) : {u : unit | fires_said years least l === fires_answer years least l} =
  fires_said_def years least l; fires_answer_def years least l; sums_are Power l; sums_are Days l; peak_told None l; mean_power_def years l; days_a_year_def years least l;
  let p = part_sum 1Z l in times_part years p; (if p = 0Z then () else begin Point_laws.product years p; rounded_is (100Z * weighed_sum 1Z l) (years * p) end); rounded_is (weighed_sum 3Z l) (1_000Z * years);
  with_number_def Power l; with_number_def Days l; let more = [ all_parts l; part_sum 3Z l ] in maybe_is (days_a_year years least l) more; let next = maybe_written (days_a_year years least l) more in maybe_is (largest_peak l) next; maybe_is (mean_power years l) (maybe_written (largest_peak l) next)
let rec (fires_out @ total) (l : fire list) : {u : unit | inside_out l === not (Question_spec.insides_right l) && figure_out l === not (Question_spec.fires_right l)} =
  inside_out_def l; figure_out_def l; Question_spec.insides_right_def l; Question_spec.fires_right_def l;
  match l with [] -> () | x :: rest -> fires_out rest; Question_spec.fire_right_def x; out_is 1Z x.inside 1_000_000Z; maybe_out_is 0Z x.power 600_000_000Z; maybe_out_is 0Z x.peak 10_000_000Z; maybe_out_is 0Z x.days 21_960Z
let (fires_refused @ total) (years : t) (least : t) (l : fire list) : {u : unit | first_reason (fires_reasons years least l) === Question_spec.fires_refusal years least l} =
  fires_reasons_def years least l; Question_spec.fires_refusal_def years least l; reasons_end ();
  let r5 = { given_out = [ 94Z ]; holds_ = figure_out l } in let r4 = { given_out = [ 93Z ]; holds_ = inside_out l } in let r3 = { given_out = [ 92Z ]; holds_ = out 0Z least 1_000_000Z } in let r2 = { given_out = [ 91Z ]; holds_ = out 1Z years 60Z } in
  first_reason_def [ r5 ]; first_reason_def [ r4; r5 ]; first_reason_def [ r3; r4; r5 ]; first_reason_def [ r2; r3; r4; r5 ]; first_reason_def (fires_reasons years least l);
  amount_is l; out_is 1Z years 60Z; out_is 0Z least 1_000_000Z; fires_out l
