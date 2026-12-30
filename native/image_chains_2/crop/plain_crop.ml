(* Section 3 of rule_10.md a second time: what is right for the kind of crop. Of the definition only the types of a question are used, and the two questions that crop_form.ml
   puts together from its parts. Each date is asked for by its day, from the images on, and all numbers are fractions: there is no unit and no list of first values. *)
open Bigint
open Word_spec
open Frac_spec
open Plain
open Common_plain
open Plain_middle
open Plain_line
open Crop_form

(* {1 The dates}  The values of the images from day [d] up to and without the day of [own_stop]. *)

let[@def] own_stop (q : crop) (d : t) : t = if q.cut && q.last <= d + q.length then q.last else d + q.length
let[@def] own_list (q : crop) (d : t) : frac list = Plain_means.values_of (chain_of q) Plain_means.Of_index d (own_stop q d) q.shots
let[@def] far_list (q : crop) (d : t) : frac list = In_fits.Plain_series.seen_values (series_of q) d
let[@def] grade_of (q : crop) (d : t) : frac = In_fits.Plain_series.grade_at (series_of q) d
let[@def] is_pair (q : crop) (d : t) : bool = not (In_fits.Plain_series.none_in (own_list q d)) && not (In_fits.Plain_series.none_in (far_list q d)) && not (q.fit_to * (grade_of q d).low < (grade_of q d).top)
(* The pairs of the dates from [d] on. *)
let[@def] rec used (q : crop) (d : t) : Line_spec.pair list =
  if q.step <= 0Z || q.last < d then []
  else if is_pair q d then { Line_spec.x = centre (far_list q d); y = centre (own_list q d) } :: used q (d + q.step) else used q (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] fit_for (q : crop) : fit = fit_of (used q q.first)

(* {1 The first value of a date}  [f] is the line through the pairs. *)

let[@def] way_at (q : crop) (f : fit) (d : t) : t =
  if not (In_fits.Plain_series.none_in (own_list q d)) then 0Z else if In_fits.Plain_series.none_in (far_list q d) then 2Z else if no_line f q.pairs <> 0Z then 3Z else 1Z
let[@def] value_at (q : crop) (f : fit) (d : t) : frac option =
  let k = way_at q f d in if k = 0Z then Some (centre (own_list q d)) else if k = 1Z then Some (height f (centre (far_list q d))) else None
let[@def] mark_at (q : crop) (f : fit) (d : t) : t option = let k = way_at q f d in if k = 0Z then Some 10Z else if k = 1Z then Some (In_fits.Plain_series.mark_for (grade_of q d)) else None

(* {1 The gaps}  A value is kept when its mark is not below [mark]. For a gap the dates are gone through from it, one step after the other, to the first with a kept value. *)

let[@def] kept_at (q : crop) (f : fit) (d : t) : frac option = match mark_at q f d with None -> None | Some m -> if m < q.mark then None else value_at q f d
type kept = { on_day : t; is_worth : frac }
let[@def] rec back_from (q : crop) (f : fit) (d : t) (u : t) : kept option =
  if q.step <= 0Z || u < q.first || q.reach < d - u then None else match kept_at q f u with Some v -> Some { on_day = u; is_worth = v } | None -> back_from q f d (u - q.step)
[@@decreases if u < q.first then 0Z else u - q.first + 1Z]
let[@def] rec on_from (q : crop) (f : fit) (d : t) (u : t) : kept option =
  if q.step <= 0Z || q.last < u || q.reach < u - d then None else match kept_at q f u with Some v -> Some { on_day = u; is_worth = v } | None -> on_from q f d (u + q.step)
[@@decreases if q.last < u then 0Z else q.last - u + 1Z]
(* On the straight line between two dates each value counts with the days to the other one. *)
let[@def] between (s : kept) (e : kept) (d : t) : frac =
  let v = s.is_worth in let w = e.is_worth in { top = v.top * w.low * (e.on_day - d) + w.top * v.low * (d - s.on_day); low = v.low * w.low * (e.on_day - s.on_day) }
(* The value of a date in the full series, and its way: 0 to 3, or without a value 4 or 5. *)
let[@def] full_way (q : crop) (f : fit) (d : t) : t =
  match kept_at q f d with
  | Some _ -> 0Z
  | None ->
    (match back_from q f d (d - q.step), on_from q f d (d + q.step) with
      | Some _, Some _ -> 1Z | Some _, None -> if q.both_sides then 5Z else 2Z | None, Some _ -> if q.both_sides then 5Z else 3Z | None, None -> 4Z)
let[@def] full_at (q : crop) (f : fit) (d : t) : frac option =
  match kept_at q f d with
  | Some v -> Some v
  | None ->
    (match back_from q f d (d - q.step), on_from q f d (d + q.step) with
      | Some s, Some e -> Some (between s e d) | Some s, None -> if q.both_sides then None else Some s.is_worth | None, Some e -> if q.both_sides then None else Some e.is_worth | None, None -> None)

(* {1 The centres}  A stored number is n / 2^e. The numbers of a centre are those of the dates from [d] on. *)

let[@def] rec known_dates (q : crop) (f : fit) (d : t) : t =
  if q.step <= 0Z || q.last < d then 0Z else known_dates q f (d + q.step) + (match full_at q f d with None -> 0Z | Some _ -> 1Z)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] rec has_hole (q : crop) (f : fit) (d : t) (l : Chain_spec.stored list) : bool =
  match l with [] -> false | c :: r -> has_hole q f (d + q.step) r || (match full_at q f d, c.Chain_spec.n with Some _, None -> true | _ -> false)
let[@def] apart_squared (v : frac) (n : t) (b : t) : frac = let x = n * v.low - v.top * b in { top = x * x; low = v.low * b * (v.low * b) }
let[@def] rec squares_from (q : crop) (f : fit) (d : t) (l : Chain_spec.stored list) : frac list =
  match l with
  | [] -> []
  | c :: r -> let more = squares_from q f (d + q.step) r in (match full_at q f d, c.Chain_spec.n with Some v, Some n -> apart_squared v n (Plain_image.power_of_2 c.Chain_spec.e) :: more | _ -> more)
let[@def] far_of (q : crop) (f : fit) (c : one_centre) : frac = let l = squares_from q f q.first c.numbers in { top = Plain_means.all_top l; low = Plain_means.all_low l }
let[@def] rec is_left (v : t) (l : t list) : bool = match l with [] -> false | w :: r -> is_left v r || v = w
(* [but] is the class that the next one may not have. *)
let[@def] usable (q : crop) (f : fit) (but : t option) (c : one_centre) : bool =
  not (is_left c.kind q.leave) && (match but with None -> true | Some k -> c.kind <> k) && not (has_hole q f q.first c.numbers)
let[@def] rec none_nearer (q : crop) (f : fit) (but : t option) (x : one_centre) (l : one_centre list) : bool =
  match l with [] -> true | c :: r -> none_nearer q f but x r && (not (usable q f but c) || not (smaller_value (far_of q f c) (far_of q f x)))
(* The first centre in [l] that may be used and than which none of [all] is nearer, with its number, which is [i] for the first of [l]. *)
type chosen = { at_number : t; centre_ : one_centre }
let[@def] rec chosen_in (q : crop) (f : fit) (but : t option) (all : one_centre list) (l : one_centre list) (i : t) : chosen option =
  match l with [] -> None | c :: r -> if usable q f but c && none_nearer q f but c all then Some { at_number = i; centre_ = c } else chosen_in q f but all r (i + 1Z)

(* {1 What is right} *)

let[@def] kind_right (q : crop) (f : fit) (kind : t option) (why : t option) (place : t option) (far : t option) (next : t option) (next_far : t option) (dates : t option) : bool =
  let k = known_dates q f q.first in let l = q.centres in
  In_fits.Plain_series.is_ dates k
  && (match (if k < q.least then None else chosen_in q f None l l 1Z) with
      | None -> In_fits.Plain_series.is_ why (if k < q.least then 1Z else 2Z) && In_fits.Plain_series.is_gone kind && In_fits.Plain_series.is_gone place && In_fits.Plain_series.is_gone far && In_fits.Plain_series.is_gone next && In_fits.Plain_series.is_gone next_far
      | Some c ->
        In_fits.Plain_series.is_ why 0Z && In_fits.Plain_series.is_ kind c.centre_.kind && In_fits.Plain_series.is_ place c.at_number && In_fits.Plain_series.is_near far (far_of q f c.centre_) q.far_by
        && (match chosen_in q f (Some c.centre_.kind) l l 1Z with
            | None -> In_fits.Plain_series.is_gone next && In_fits.Plain_series.is_gone next_far
            | Some n -> In_fits.Plain_series.is_ next n.centre_.kind && In_fits.Plain_series.is_near next_far (far_of q f n.centre_) q.far_by))
let[@def] date_right (q : crop) (f : fit) (d : t) (v : t option) (way : t option) (mark : t option) (how : t option) : bool =
  (match full_at q f d with None -> In_fits.Plain_series.is_gone v | Some x -> In_fits.Plain_series.is_near v x q.by) && In_fits.Plain_series.is_ way (way_at q f d)
  && (match mark_at q f d with None -> In_fits.Plain_series.is_gone mark | Some m -> In_fits.Plain_series.is_ mark m) && In_fits.Plain_series.is_ how (full_way q f d)
(* Four values for each date from [d] on, and nothing behind them. *)
let[@def] rec dates_right (q : crop) (f : fit) (d : t) (a : t option list) : bool =
  if q.step <= 0Z || q.last < d then (match a with [] -> true | _ :: _ -> false) else match a with v :: way :: mark :: how :: r -> date_right q f d v way mark how && dates_right q f (d + q.step) r | _ -> false
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] says (q : crop) (a : t option list) : bool =
  let f = fit_for q in match a with _ :: kind :: why :: place :: far :: next :: next_far :: dates :: r -> kind_right q f kind why place far next next_far dates && dates_right q f q.first r | _ -> false

(* {1 What is wrong} *)

let[@def] wrong_dates (q : crop) : bool =
  outside 0Z q.first 84_005Z || outside 0Z q.last 84_005Z || q.last < q.first || outside 1Z q.step 366Z || outside 1Z q.length 366Z || outside 0Z q.ahead 366Z || outside 0Z q.behind 366Z
(* How many of the days [d], d + S, ... are not behind B. *)
let[@def] rec dates_on (q : crop) (d : t) : t = if q.step <= 0Z || q.last < d then 0Z else dates_on q (d + q.step) + 1Z
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] rec uneven_centre (n : t) (l : one_centre list) : bool = match l with [] -> false | c :: r -> uneven_centre n r || many_stored c.numbers <> n
let[@def] no_question (q : crop) : bool = Plain_image.uneven (chain_of q) q.shots || (not (wrong_dates q) && uneven_centre (dates_on q q.first) q.centres)
let[@def] rec odd_numbers (l : Chain_spec.stored list) : bool = match l with [] -> false | s :: r -> odd_numbers r || Plain_image.odd_stored s
let[@def] rec odd_centre (l : one_centre list) : bool = match l with [] -> false | c :: r -> odd_centre r || odd_numbers c.numbers
let[@def] rec odd_kind (l : one_centre list) : bool = match l with [] -> false | c :: r -> odd_kind r || outside 0Z c.kind 255Z
let[@def] rec odd_class (l : t list) : bool = match l with [] -> false | v :: r -> odd_class r || outside 0Z v 255Z
(* The refusals in the order of the rule. Those of the images stand behind the first two, without their scale, which this question does not have. *)
let[@def] checks (q : crop) : check list =
  let n = Chain_spec.many_sensors q.sensors in
  [ { code = 11Z; holds_ = wrong_dates q };
    { code = 13Z; holds_ = 401Z <= dates_on q q.first || 10_001Z <= In_fits.Plain_series.seen_count q.seens || 1_001Z <= many_centres q.centres || 257Z <= Asked_spec.many_numbers q.leave
        || outside 1Z n 8Z || 10_001Z <= Chain_spec.many_shots q.shots || Plain_image.long_sensor q.sensors };
    { code = 14Z; holds_ = Plain_image.odd_sensor q.sensors || Plain_image.nameless n q.shots }; { code = 15Z; holds_ = Plain_image.odd_time q.shots };
    { code = 16Z; holds_ = Plain_image.odd_quality q.shots }; { code = 17Z; holds_ = Plain_image.odd_value q.shots };
    { code = 15Z; holds_ = In_fits.Plain_series.seen_too_late q.seens }; { code = 17Z; holds_ = In_fits.Plain_series.bad_green q.seens || odd_centre q.centres };
    { code = 16Z; holds_ = In_fits.Plain_series.bad_quality q.seens || outside 0Z q.fit_to 3Z }; { code = 19Z; holds_ = odd_kind q.centres || odd_class q.leave };
    { code = 20Z; holds_ = outside 0Z q.mark 10Z }; { code = 21Z; holds_ = outside 0Z q.reach 400Z }; { code = 22Z; holds_ = outside 2Z q.pairs 400Z || outside 1Z q.least (dates_on q q.first) };
    { code = 18Z; holds_ = In_fits.Plain_series.bad_scale q.by || In_fits.Plain_series.bad_scale q.far_by } ]
