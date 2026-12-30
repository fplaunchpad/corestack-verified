(* The words for what a reader expects of the answer: comparisons, counts and lists, without a word of plain_crop.ml or of the definition. What holds of them is proved in
   expect_laws.ml and there_laws.ml. [r] are the figures of the dates: value, way, mark and way of the gap, for one date after the other. *)
open Bigint
open Frac_spec
open Crop_form

(* {1 Another question} *)

let[@def] changed (q : crop) (shots : Chain_spec.shot list) (seens : In_fits.Asked_spec.seen list) (centres : one_centre list) (by : scale) (far_by : scale) : crop = { q with shots; seens; centres; by; far_by }
(* One more image. [i] says behind how many of the others it stands. *)
let[@def] rec put_shot (i : t) (s : Chain_spec.shot) (l : Chain_spec.shot list) : Chain_spec.shot list = match l with [] -> [ s ] | v :: r -> if i <= 0Z then s :: l else v :: put_shot (i - 1Z) s r
let[@def] with_shots (q : crop) (l : Chain_spec.shot list) : crop = changed q l q.seens q.centres q.by q.far_by
(* The first day behind the window of date [d]. *)
let[@def] stop_of (q : crop) (d : t) : t = if q.cut && q.last < d + q.length then q.last else d + q.length
(* A time that is in the window of no date from [d] on. *)
let[@def] rec no_window (q : crop) (d : t) (time : t) : bool = if q.last < d || q.step <= 0Z then true else (time < 86_400_000Z * d || 86_400_000Z * stop_of q d <= time) && no_window q (d + q.step) time
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] rec put_seen (i : t) (s : In_fits.Asked_spec.seen) (l : In_fits.Asked_spec.seen list) : In_fits.Asked_spec.seen list = match l with [] -> [ s ] | v :: r -> if i <= 0Z then s :: l else v :: put_seen (i - 1Z) s r
let[@def] with_seens (q : crop) (l : In_fits.Asked_spec.seen list) : crop = changed q q.shots l q.centres q.by q.far_by
(* A time that is beside no date from [d] on. *)
let[@def] rec beside_none (q : crop) (d : t) (time : t) : bool = if q.last < d || q.step <= 0Z then true else (time < 86_400_000Z * (d - q.ahead) || 86_400_000Z * (d + q.behind) <= time) && beside_none q (d + q.step) time
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
(* The one number [i], counted from 0, and the next change places. *)
let[@def] rec turned_shots (i : t) (l : Chain_spec.shot list) : Chain_spec.shot list = match l with [] -> [] | v :: r -> if 0Z < i then v :: turned_shots (i - 1Z) r else (match r with [] -> l | w :: s -> w :: v :: s)
let[@def] rec turned_seens (i : t) (l : In_fits.Asked_spec.seen list) : In_fits.Asked_spec.seen list = match l with [] -> [] | v :: r -> if 0Z < i then v :: turned_seens (i - 1Z) r else (match r with [] -> l | w :: s -> w :: v :: s)

(* {1 The figures of an answer} *)

(* The mark is there and not below [least]. *)
let[@def] is_kept (least : t) (mark : t option) : bool = match mark with Some m -> least <= m | None -> false
(* Some date from day [low] to day [high] has a kept value. [d] is the day of the first of [r]. *)
let[@def] rec kept_between (q : crop) (low : t) (high : t) (d : t) (r : t option list) : bool =
  match r with _ :: _ :: mark :: _ :: s -> (low <= d && d <= high && is_kept q.mark mark) || kept_between q low high (d + q.step) s | _ -> false
let[@def] is_some (v : t option) : bool = match v with Some _ -> true | None -> false
(* What the value and the way of the gap are for each date of [r]: [all] are those of all dates. *)
let[@def] rec gaps_told (q : crop) (all : t option list) (d : t) (r : t option list) : bool @ ghost = ghost_ (
  match r with
  | v :: _ :: mark :: how :: s ->
    let own = is_kept q.mark mark in let before = kept_between q (d - q.reach) (d - 1Z) q.first all in let behind = kept_between q (d + 1Z) (d + q.reach) q.first all in
    is_some v === (own || (before && behind) || ((before || behind) && not q.both_sides))
    && how === Some (if own then 0Z else if before && behind then 1Z else if not (before || behind) then 4Z else if q.both_sides then 5Z else if before then 2Z else 3Z)
    && gaps_told q all (d + q.step) s
  | _ -> true)
(* The figures behind the first seven. *)
let[@def] of_dates (a : t option list) : t option list = match a with _ :: _ :: _ :: _ :: _ :: _ :: _ :: r -> r | _ -> []
(* How many dates have a value. *)
let[@def] rec dates_known (r : t option list) : t = match r with v :: _ :: _ :: _ :: s -> (if is_some v then 1Z else 0Z) + dates_known s | _ -> 0Z
(* The centre has a number on each date with a value. *)
let[@def] rec has_all (l : Chain_spec.stored list) (r : t option list) : bool =
  match r with v :: _ :: _ :: _ :: s -> (match l with [] -> false | c :: k -> (not (is_some v) || is_some c.Chain_spec.n) && has_all k s) | _ -> true
let[@def] rec on_list (v : t) (l : t list) : bool = match l with [] -> false | w :: r -> v = w || on_list v r
let[@def] can_be (leave : t list) (r : t option list) (c : one_centre) : bool = not (on_list c.kind leave) && has_all c.numbers r
let[@def] rec some_can (leave : t list) (r : t option list) (l : one_centre list) : bool = match l with [] -> false | c :: s -> can_be leave r c || some_can leave r s
(* Centre number [i] of a list, counted from 0. *)
let[@def] rec centre_at (i : t) (l : one_centre list) : one_centre option = match l with [] -> None | c :: r -> if i <= 0Z then Some c else centre_at (i - 1Z) r
let[@def] is_none (v : t option) : bool = match v with None -> true | Some _ -> false
(* What the first seven figures are: the reason 0, the class of the centre in that place, which can be, and a next class exactly when a centre of another class can be. Or no class,
   and the reason 1 or 2. *)
let[@def] class_told (q : crop) (a : t option list) : bool @ ghost = ghost_ (
  match a with
  | kind :: why :: place :: far :: next :: next_far :: dates :: r ->
    let k = dates_known r in dates === Some k
    && (if q.least <= k && some_can q.leave r q.centres then
          why === Some 0Z && is_some far
          && (match kind, place with
              | Some kind, Some place ->
                1Z <= place && (match centre_at (place - 1Z) q.centres with Some c -> c.kind = kind && can_be q.leave r c | None -> false)
                && is_some next === some_can (kind :: q.leave) r q.centres && is_some next_far === is_some next
              | _ -> false)
        else why === Some (if k < q.least then 1Z else 2Z) && is_none kind && is_none place && is_none far && is_none next && is_none next_far)
  | _ -> false)
let[@def] rec put_centre_in (i : t) (c : one_centre) (l : one_centre list) : one_centre list = match l with [] -> [ c ] | v :: r -> if i <= 0Z then c :: l else v :: put_centre_in (i - 1Z) c r
let[@def] with_centres (q : crop) (l : one_centre list) : crop = changed q q.shots q.seens l q.by q.far_by
(* The places behind [i] are one more. *)
let[@def] moved (i : t) (place : t option) : t option = match place with Some p -> Some (if p <= i then p else p + 1Z) | None -> None
let[@def] with_place (i : t) (a : t option list) : t option list = match a with kind :: why :: place :: r -> kind :: why :: moved i place :: r | _ -> a
let[@def] first_two (a : t option list) : (t option * t option) = match a with kind :: why :: _ -> (kind, why) | _ -> (None, None)
let[@def] with_scales (q : crop) (by : scale) (far_by : scale) : crop = changed q q.shots q.seens q.centres by far_by
(* All but the values: each stands as 0 when it is there. *)
let[@def] there (v : t option) : t option = match v with None -> None | Some _ -> Some 0Z
let[@def] rec dates_bare (r : t option list) : t option list = match r with v :: way :: mark :: how :: s -> there v :: way :: mark :: how :: dates_bare s | _ -> r
let[@def] bare (a : t option list) : t option list = match a with kind :: why :: place :: far :: next :: next_far :: dates :: r -> kind :: why :: place :: there far :: next :: there next_far :: dates :: dates_bare r | _ -> a
let[@def] rec number_put (i : t) (v : t option) (l : t option list) : t option list = match l with [] -> [] | x :: r -> if i <= 0Z then v :: r else x :: number_put (i - 1Z) v r
let[@def] rec number_at (i : t) (l : t option list) : t option = match l with [] -> None | x :: r -> if i <= 0Z then x else number_at (i - 1Z) r
let[@def] square_at (x : t option) (y : t option) : t = match x, y with Some x, Some y -> (x - y) * (x - y) | _ -> 0Z
(* Dates that have a value of their own and one of MODIS, whose quality is no worse than [fit_to]. *)
let[@def] is_there (v : frac option) : bool = match v with Some _ -> true | None -> false
let[@def] rec pairs_there (fit_to : t) (l : In_fits.Series_spec.date list) : t =
  match l with [] -> 0Z | e :: r -> (if is_there e.In_fits.Series_spec.own && is_there e.In_fits.Series_spec.seen && e.In_fits.Series_spec.grade.top <= fit_to * e.In_fits.Series_spec.grade.low then 1Z else 0Z) + pairs_there fit_to r
