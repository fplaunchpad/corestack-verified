(* What follows from the definition, and what an answer says at every place. *)
open Landforms_spec
open Ring
open Measure
open Landforms

(* {1 The classes} *)

let[@def] rank (p : place) = match p with Low -> 0 | Middle -> 1 | High -> 2

(* The twelve rules one after the other, each over the ones before it, in the order of CoRE Stack.
   [s] and [l] are ranks, and [slope] is a level from 0 to 3. *)
let[@def] by_rules (s : int) (l : int) (slope : int) =
  let c : int = 0 in
  let c : int = if s = 1 && l = 1 && slope < 1 then 5 else c in
  let c : int = if s = 1 && l = 1 && 1 <= slope && slope < 3 then 6 else c in
  let c : int = if s = 1 && l = 2 && slope < 2 then 7 else c in
  let c : int = if s = 1 && l = 1 && 3 <= slope then 8 else c in
  let c : int = if s = 1 && l = 2 && 2 <= slope then 8 else c in
  let c : int = if s = 1 && l = 0 then 4 else c in
  let c : int = if s = 0 && l = 1 then 2 else c in
  let c : int = if s = 2 && l = 1 then 10 else c in
  let c : int = if s = 0 && l = 2 then 3 else c in
  let c : int = if s = 0 && l = 0 then 1 else c in
  let c : int = if s = 2 && l = 2 then 11 else c in
  if s = 2 && l = 0 then 9 else c

(* How many of the twelve rules hold. *)
let[@def] one (b : bool) = if b then 1 else 0
let[@def] rules_that_hold (s : int) (l : int) (slope : int) =
  one (s = 1 && l = 1 && slope < 1) + one (s = 1 && l = 1 && 1 <= slope && slope < 3) + one (s = 1 && l = 2 && slope < 2)
  + one (s = 1 && l = 1 && 3 <= slope) + one (s = 1 && l = 2 && 2 <= slope) + one (s = 1 && l = 0)
  + one (s = 0 && l = 1) + one (s = 2 && l = 1) + one (s = 0 && l = 2) + one (s = 0 && l = 0)
  + one (s = 2 && l = 2) + one (s = 2 && l = 0)

(* Exactly one rule holds for each pixel, so the order of the rules does not matter. *)
let (rules_agree @ total) (s : place) (l : place) (slope : {v : int | 0 <= v && v <= 3}) :
    {u : unit | landform s l slope = by_rules (rank s) (rank l) slope && rules_that_hold (rank s) (rank l) slope = 1
      && 1 <= landform s l slope && landform s l slope <= 11} =
  rank_def s; rank_def l; landform_def s l slope; by_rules_def (rank s) (rank l) slope;
  rules_that_hold_def (rank s) (rank l) slope; one_def true; one_def false;
  by_slope_def slope 5 6 8 1 3; by_slope_def slope 7 8 8 2 3

(* Without a slope there is a landform wherever the slope decides nothing. *)
let (without_slope @ total) (s : place) (l : place) (slope : {v : int | v < 0 || v = 4}) :
    {u : unit | landform s l slope
      = (if rank s = 1 && 1 <= rank l then (if slope < 0 then 14 else 13) else by_rules (rank s) (rank l) 0)} =
  rank_def s; rank_def l; landform_def s l slope; by_rules_def (rank s) (rank l) 0;
  by_slope_def slope 5 6 8 1 3; by_slope_def slope 7 8 8 2 3

(* {1 Positions} *)

module Raise = struct
  open Bigint
  (* A datum moves all heights by the same amount [c], and no position changes. *)
  let (datum @ total) (h : int) (cells : int) (sum : int) (t : int) (c : int) (h' : {x : int | of_int x = of_int h + of_int c})
      (sum' : {x : int | of_int x = of_int sum + of_int cells * of_int c}) :
      {u : unit | (not (Exact.is_above_mean h' cells sum' t) || Exact.is_above_mean h cells sum t)
        && (not (Exact.is_above_mean h cells sum t) || Exact.is_above_mean h' cells sum' t)} =
    Exact.is_above_mean_def h cells sum t; Exact.is_above_mean_def h' cells sum' t

  (* On level ground every position is 0. *)
  let (level_ground @ total) (h : int) (cells : {c : int | of_int c > 0Z}) (sum : {x : int | of_int x = of_int cells * of_int h})
      (t : {t : int | Exact.is_above_mean h cells sum t}) : {u : unit | of_int t = 0Z} =
    Exact.is_above_mean_def h cells sum t

  (* A position in the middle of all is not below, nor above, the limit. *)
  let (middle @ total) (c : {c : Bigint.t | c > 0Z}) (v : {v : Bigint.t | v > 0Z}) :
      {u : unit | Exact.below_root 0Z c v} =
    Exact.below_root_def 0Z c v; Spread.square_from_0 c;
    let _ : {u : unit | c * c > 0Z} = () in
    ()
end

(* The pixel with the mean position is in the middle. *)
let (mean_is_middle @ total) (s : sums) (k : {k : int | 300 <= k && k <= 3000})
    (t : {t : int | Bigint.equal (Bigint.mul s.n (Bigint.of_int t)) s.sum}) : {u : unit | place_of s k t === Middle} =
  place_of_def s k t; Exact.distance_def s.n s.sum t; Exact.minus_def (Exact.distance s.n s.sum t);
  Exact.shifted_def k 5; Exact.shifted_def k (-5);
  if Bigint.compare (spread s) 0Z > 0 then begin
    Raise.middle (Exact.shifted k 5) (spread s); Raise.middle (Exact.shifted k (-5)) (spread s)
  end else ()

(* {1 What an answer says at every place} *)

(* With [clip] the rings see the heights of the zone alone. Off the map there is nothing. *)
let (clipped_at @ total) (r : rule) (m : maps) (o : {o : outcome | right r m o && o.status = 0}) (y : int) (x : int) :
    {u : unit | at o.clipped y x = (if inside (at m.zone y x) && is_height (at m.heights y x) then at m.heights y x else none ())} =
  right_def r m o; answered_def r m o;
  let c = { heights = m.heights; zone = m.zone } in
  let w = Clipped c in
  place w m.heights o.clipped y x; wanted_def w y x (at o.clipped y x);
  if 0 <= x && x < width m.heights y then () else beyond m.heights y x

let (positions_at @ total) (r : rule) (m : maps) (o : {o : outcome | right r m o && o.status = 0}) (y : int) (x : int) :
    {u : unit | is_position (if r.clip then o.clipped else m.heights) r.small y x (at o.small_position y x)
      && is_position (if r.clip then o.clipped else m.heights) r.large y x (at o.large_position y x)} =
  right_def r m o; answered_def r m o; clipped_at r m o y x;
  let seen : grid = if r.clip then o.clipped else m.heights in
  positions_def seen r.small; positions_def seen r.large;
  let s = positions seen r.small in
  let l = positions seen r.large in
  place s m.heights o.small_position y x; place l m.heights o.large_position y x;
  wanted_def s y x (at o.small_position y x); wanted_def l y x (at o.large_position y x);
  if 0 <= x && x < width m.heights y then () else begin
    beyond m.heights y x; is_position_def seen r.small y x (none ()); is_position_def seen r.large y x (none ())
  end

let (classes_at @ total) (r : rule) (m : maps) (o : {o : outcome | right r m o && o.status = 0}) (y : int)
    (x : {x : int | 0 <= x && x < width m.heights y}) :
    {u : unit | at o.classes y x = class_at m.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums y x
      && sums_of o.small_position o.small_sums && sums_of o.large_position o.large_sums && sums_of o.clipped o.relief
      && limit_right r.limit o.relief o.shown o.limit_used && width o.classes y = width m.heights y
      && Iarray.length o.classes = Iarray.length m.heights} =
  right_def r m o; answered_def r m o;
  let c = { within = m.zone; small = o.small_position; large = o.large_position; slopes = m.slopes;
            limit = o.limit_used; s = o.small_sums; l = o.large_sums } in
  let w = Landform c in
  place w m.heights o.classes y x; wanted_def w y x (at o.classes y x); holds_def w m.heights o.classes;
  width_def m.heights y; row_of w m.heights o.classes (Iarray.length m.heights) y

(* A place outside the zone has 15, and one inside never has. Inside, 14 says that a height, a ring
   or a slope that decides is missing. *)
let (class_range @ total) (r : rule) (m : maps) (o : {o : outcome | right r m o && o.status = 0}) (y : int)
    (x : {x : int | 0 <= x && x < width m.heights y}) :
    {u : unit | 1 <= at o.classes y x && at o.classes y x <= 15 && at o.classes y x <> 12
      && (at o.classes y x = 15) = not (inside (at m.zone y x))
      && (inside (at m.zone y x) || at o.classes y x = 15)
      && (not (inside (at m.zone y x)) || is_height (at m.heights y x) || at o.classes y x = 14)} =
  classes_at r m o y x; positions_at r m o y x; clipped_at r m o y x;
  let seen : grid = if r.clip then o.clipped else m.heights in
  class_at_def m.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums y x;
  is_position_def seen r.small y x (at o.small_position y x);
  let s = place_of o.small_sums o.limit_used (at o.small_position y x) in
  let l = place_of o.large_sums o.limit_used (at o.large_position y x) in
  let v : {v : int | v = at m.slopes y x} = at m.slopes y x in
  landform_def s l v; by_slope_def v 5 6 8 1 3; by_slope_def v 7 8 8 2 3
