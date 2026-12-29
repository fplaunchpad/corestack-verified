(* The second statement of sections 8 and 9. A pixel is given with the types of the question. *)
open Bigint
open Plain
type dated = Series_spec.date
type burnt = Series_spec.fire

(* {1 Section 8}  What is in the window is what there is, less what comes before it and what comes after it. *)

(* The value cannot be used: it is missing, or weights are asked for and its own is missing or one of those that are dropped. *)
let[@def] is_bad (drop : t list) (x : dated) : bool =
  (match x.Series_spec.ndvi with None -> true | Some _ -> false) || (match drop with [] -> false | _ -> (match x.Series_spec.weight with None -> true | Some w -> one_of w drop))
let[@def] value_kept (drop : t list) (x : dated) : t option = if is_bad drop x then None else x.Series_spec.ndvi
let[@def] rec good_said (drop : t list) (l : dated list) : t option list = match l with [] -> [] | x :: rest -> value_kept drop x :: good_said drop rest
type place_ = Everywhere | Before of t | After of t | From_on of t
let[@def] lies (p : place_) (x : dated) : bool = match p with Everywhere -> true | Before a -> x.Series_spec.day < a | After b -> b < x.Series_spec.day | From_on b -> b <= x.Series_spec.day
(* Dates, good values and their sum at a place. *)
let[@def] rec dates_at (p : place_) (l : dated list) : t = match l with [] -> 0Z | x :: rest -> dates_at p rest + yes (lies p x)
let[@def] rec goods_at (p : place_) (drop : t list) (l : dated list) : t = match l with [] -> 0Z | x :: rest -> goods_at p drop rest + yes (lies p x && not (is_bad drop x))
let[@def] rec sum_at (p : place_) (drop : t list) (l : dated list) : t =
  match l with [] -> 0Z | x :: rest -> sum_at p drop rest + (if lies p x then (match value_kept drop x with None -> 0Z | Some v -> v) else 0Z)
(* The last day is in the window when it is [closed], and else what is from this day on comes after it. *)
let[@def] behind (closed : bool) (last : t) : place_ = if closed then After last else From_on last
let[@def] green_said (closed : bool) (first : t) (last : t) (drop : t list) (l : dated list) : t list =
  let later = behind closed last in
  let k = goods_at Everywhere drop l - goods_at (Before first) drop l - goods_at later drop l in let s = sum_at Everywhere drop l - sum_at (Before first) drop l - sum_at later drop l in
  follow (maybes_said (good_said drop l)) (follow (maybe_said (if k = 0Z then None else Some (rounded s k))) [ k; dates_at Everywhere l - dates_at (Before first) l - dates_at later l ])
let[@def] rec day_out (l : dated list) : bool = match l with [] -> false | x :: rest -> out (-1_000_000Z) x.Series_spec.day 1_000_000Z || day_out rest
let[@def] rec ndvi_out (l : dated list) : bool = match l with [] -> false | x :: rest -> maybe_out (-10_000Z) x.Series_spec.ndvi 10_000Z || ndvi_out rest
let[@def] rec weight_out (l : dated list) : bool = match l with [] -> false | x :: rest -> maybe_out 0Z x.Series_spec.weight 100Z || weight_out rest
let[@def] green_reasons (first : t) (last : t) (drop : t list) (l : dated list) : reason list =
  [ { given_out = [ 80Z ]; holds_ = 100_000Z < amount l || 1_000Z < amount drop };
    { given_out = [ 81Z ]; holds_ = out (-1_000_000Z) first 1_000_000Z || out (-1_000_000Z) last 1_000_000Z || last < first };
    { given_out = [ 82Z ]; holds_ = day_out l }; { given_out = [ 83Z ]; holds_ = ndvi_out l }; { given_out = [ 84Z ]; holds_ = weight_out l || some_out 0Z 100Z drop } ]

(* {1 Section 9}  A sum over the pixels with a number is that over all pixels less that over those without it. *)

type figure = Power | Peak | Days
let[@def] figure_of (f : figure) (x : burnt) : t option = match f with Power -> x.Series_spec.power | Peak -> x.Series_spec.peak | Days -> x.Series_spec.days
let[@def] rec inside_all (l : burnt list) : t = match l with [] -> 0Z | x :: rest -> inside_all rest + x.Series_spec.inside
let[@def] rec inside_without (f : figure) (l : burnt list) : t = match l with [] -> 0Z | x :: rest -> inside_without f rest + (match figure_of f x with None -> x.Series_spec.inside | Some _ -> 0Z)
let[@def] rec with_part (f : figure) (l : burnt list) : t = match l with [] -> 0Z | x :: rest -> with_part f rest + (match figure_of f x with None -> 0Z | Some v -> v) * x.Series_spec.inside
let[@def] rec none_known (f : figure) (l : burnt list) : bool = match l with [] -> true | x :: rest -> (match figure_of f x with None -> true | Some _ -> false) && none_known f rest
(* The largest so far is [m], and the pixels are gone through one after the other. *)
let[@def] rec peak_from (m : t option) (l : burnt list) : t option =
  match l with
  | [] -> m
  | x :: rest -> peak_from (match x.Series_spec.peak with None -> m | Some v -> (match m with None -> Some v | Some w -> if w <= v then Some v else m)) rest
(* The parts of the pixels with a number. *)
let[@def] with_number (f : figure) (l : burnt list) : t = inside_all l - inside_without f l
let[@def] fires_said (years : t) (least : t) (l : burnt list) : t list =
  let days = with_part Days l in
  follow (maybe_said (if none_known Power l then None else Some (rounded (with_part Power l * 100Z) (with_number Power l * years))))
    (follow (maybe_said (peak_from None l))
      (follow (maybe_said (if none_known Days l then None else if least * 1_000Z <= days then Some (rounded days (years * 1_000Z)) else Some 0Z)) [ inside_all l; with_number Days l ]))
let[@def] rec inside_out (l : burnt list) : bool = match l with [] -> false | x :: rest -> out 1Z x.Series_spec.inside 1_000_000Z || inside_out rest
let[@def] rec figure_out (l : burnt list) : bool =
  match l with
  | [] -> false
  | x :: rest -> maybe_out 0Z x.Series_spec.power 600_000_000Z || maybe_out 0Z x.Series_spec.peak 10_000_000Z || maybe_out 0Z x.Series_spec.days 21_960Z || figure_out rest
let[@def] fires_reasons (years : t) (least : t) (l : burnt list) : reason list =
  [ { given_out = [ 90Z ]; holds_ = 1_000_000Z < amount l }; { given_out = [ 91Z ]; holds_ = out 1Z years 60Z }; { given_out = [ 92Z ]; holds_ = out 0Z least 1_000_000Z };
    { given_out = [ 93Z ]; holds_ = inside_out l }; { given_out = [ 94Z ]; holds_ = figure_out l } ]
