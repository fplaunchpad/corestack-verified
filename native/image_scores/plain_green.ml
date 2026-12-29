(* Section 3 of rule_7.md a second time: what is right for a question. The values of a window are written down as a list and then the largest or the mean is taken, and the
   days of an image in a window are counted one by one. Of the definition only the types of asked_spec.ml are used. [a] are the values of an answer: 0, the VCI, the
   reason, and two weights. *)
open Bigint
open Word_spec
open Plain
open Asked_spec
open Plain_range

(* A number over another one above 0. *)
type part = { over_ : t; under_ : t }
let[@def] is_less (p : part) (q : part) : bool = p.over_ * q.under_ < q.over_ * p.under_

(* {1 One image} *)

(* Of the [n] days from [f] on, those of the window. *)
let[@def] rec days_inside (w : window) (f : t) (n : t) : t = if n <= 0Z then 0Z else days_inside w f (n - 1Z) + (if off w.from (f + n - 1Z) (w.behind - 1Z) then 0Z else 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] takes (i : inside) (w : window) (f : t) : bool = match i with Start -> not (off w.from f (w.behind - 1Z)) | Days n -> n <= days_inside w f 8Z
(* (u - v) / (u + v). *)
let[@def] ratio (g : green_asked) (u : t option) (v : t option) : part option =
  match u, v with
  | Some u, Some v ->
    if off g.lo u g.hi || off g.lo v g.hi then None else if 0Z < u + v then Some { over_ = u - v; under_ = u + v } else if u + v < 0Z then Some { over_ = 0Z - (u - v); under_ = 0Z - (u + v) }
    else if g.zeroed then Some { over_ = 0Z; under_ = 1Z } else None
  | _ -> None
type which = First | Second
let[@def] value_at (g : green_asked) (x : which) (s : shot) : part option = match x with First -> ratio g s.near s.red | Second -> if g.green then ratio g s.third s.near else ratio g s.near s.third
(* Digits 0 and 1 make 0, 1, 2 or 3; digit 2 is 0 when what the digits 0 to 2 make is below 4, and digit 10 when what the digits 0 to 10 make is below 1,024. *)
let[@def] looks_clear (quality : t option) : bool = match quality with None -> false | Some v -> (v mod 4Z = 0Z || v mod 4Z = 3Z) && v mod 8Z < 4Z && v mod 2_048Z < 1_024Z

(* {1 The value of a window} *)

(* The values of the images of the window, all of them or the clear ones. *)
let[@def] rec taken (g : green_asked) (x : which) (w : window) (clear_only : bool) (starts : t list) (l : shot list) : part list =
  match starts, l with
  | f :: later_, s :: r ->
    let behind_ = taken g x w clear_only later_ r in
    if takes g.inside w f && (not clear_only || looks_clear s.quality) then (match value_at g x s with Some v -> v :: behind_ | None -> behind_) else behind_
  | _ -> []
let[@def] rec largest_in (l : part list) : part option = match l with [] -> None | v :: r -> (match largest_in r with Some u -> if is_less v u then Some u else Some v | None -> Some v)
let[@def] rec smallest_in (l : part list) : part option = match l with [] -> None | v :: r -> (match smallest_in r with Some u -> if is_less u v then Some u else Some v | None -> Some v)
(* The sum of the values is [sum_over] / [sum_under]. *)
let[@def] rec sum_under (l : part list) : t = match l with [] -> 1Z | v :: r -> v.under_ * sum_under r
let[@def] rec sum_over (l : part list) : t = match l with [] -> 0Z | v :: r -> v.over_ * sum_under r + v.under_ * sum_over r
let[@def] figure_of (g : green_asked) (l : part list) : part option =
  match l with [] -> None | _ :: _ -> if g.mean then Some { over_ = sum_over l; under_ = sum_under l * amount_of l } else largest_in l
let[@def] is_none_in (l : part list) : bool = match l with [] -> true | _ :: _ -> false
let[@def] window_value (g : green_asked) (x : which) (w : window) (l : shot list) : part option =
  let every = taken g x w false g.starts l in let good = taken g x w true g.starts l in
  match g.clouds with All -> figure_of g every | Never -> figure_of g good | Last -> if is_none_in good then figure_of g every else figure_of g good
let[@def] is_cloudy (g : green_asked) (x : which) (w : window) (l : shot list) : bool =
  match g.clouds with Last -> is_none_in (taken g x w true g.starts l) && not (is_none_in (taken g x w false g.starts l)) | All | Never -> false

(* {1 The condition of a pixel} *)

(* The values that make the range. *)
let[@def] rec range_values (g : green_asked) (x : which) (windows : window list) (l : shot list) : part list =
  match windows with
  | [] -> []
  | w :: rest -> let behind_ = range_values g x rest l in (match window_value g x w l with Some v -> if g.leaves && is_cloudy g x w l then behind_ else v :: behind_ | None -> behind_)
let[@def] rec last_window (l : window list) : window = match l with [] -> { from = 0Z; behind = 0Z } | w :: r -> (match r with [] -> w | _ :: _ -> last_window r)
(* (v - low) / (high - low), and then 0 in place of a number below 0 and 1 in place of one above 1. *)
let[@def] cut (p : part) : part = if p.over_ < 0Z then { over_ = 0Z; under_ = 1Z } else if p.under_ < p.over_ then { over_ = 1Z; under_ = 1Z } else p
let[@def] between_ (v : part) (low : part) (high : part) : part =
  cut { over_ = (v.over_ * low.under_ - low.over_ * v.under_) * high.under_; under_ = v.under_ * (high.over_ * low.under_ - low.over_ * high.under_) }
let[@def] index_condition (g : green_asked) (x : which) (l : shot list) : part option =
  let r = range_values g x g.windows l in
  match window_value g x (last_window g.windows) l with
  | None -> None
  | Some v ->
    if amount_of r < g.least_values then None
    else (match smallest_in r, largest_in r with Some low, Some high -> if is_less low high then Some (between_ v low high) else if g.flat_zero then Some { over_ = 0Z; under_ = 1Z } else None | _ -> None)
let[@def] pixel_share (g : green_asked) (l : shot list) : part option =
  match index_condition g First l, index_condition g Second l with
  | None, None -> None
  | Some p, None -> if g.both_needed then None else Some p
  | None, Some q -> if g.both_needed then None else Some q
  | Some p, Some q -> if is_less q p then Some q else Some p
let[@def] cloudy_season (g : green_asked) (l : shot list) : bool = is_cloudy g First (last_window g.windows) l || is_cloudy g Second (last_window g.windows) l

(* {1 The area}  The sum of weight and condition is [shares_over] / [shares_under]. *)

let[@def] rec shares_under (g : green_asked) (l : pixel list) : t = match l with [] -> 1Z | p :: r -> (match pixel_share g p.shots with Some v -> v.under_ * shares_under g r | None -> shares_under g r)
let[@def] rec shares_over (g : green_asked) (l : pixel list) : t =
  match l with [] -> 0Z | p :: r -> (match pixel_share g p.shots with Some v -> p.weight * v.over_ * shares_under g r + v.under_ * shares_over g r | None -> shares_over g r)
let[@def] rec weight_known (g : green_asked) (l : pixel list) : t = match l with [] -> 0Z | p :: r -> weight_known g r + (match pixel_share g p.shots with Some _ -> p.weight | None -> 0Z)
let[@def] rec weight_clouded (g : green_asked) (l : pixel list) : t =
  match l with [] -> 0Z | p :: r -> weight_clouded g r + (match pixel_share g p.shots with Some _ -> if cloudy_season g p.shots then p.weight else 0Z | None -> 0Z)
let[@def] rec weight_all (l : pixel list) : t = match l with [] -> 0Z | p :: r -> weight_all r + p.weight
(* The weight that the sum of the conditions is divided by. *)
let[@def] under_all_of (g : green_asked) : t = match g.gone with Leave -> weight_known g g.pixels | Zero | Always -> weight_all g.pixels
(* [k] is the whole number at most p / q, or the nearest one. *)
let[@def] is_rounded (half_up : bool) (p : t) (q : t) (k : t) : bool = if half_up then is_nearest p q k else k * q <= p && p < (k + 1Z) * q
let[@def] says_green (g : green_asked) (a : t option list) : bool =
  let known = weight_known g g.pixels in
  match a with
  | [ _; v; Some why; Some k; Some c ] ->
    if known = 0Z then (match g.gone, v with Always, Some v -> v = 0Z && why = 0Z | Always, None -> false | _, None -> why = 1Z | _, Some _ -> false) && k = 0Z && c = 0Z
    else
      why = 0Z && k = known && c = weight_clouded g g.pixels
      && (match v with Some v -> is_rounded g.half_up (100Z * shares_over g g.pixels * g.green_scale.a) (shares_under g g.pixels * under_all_of g * g.green_scale.b) v | None -> false)
  | _ -> false
