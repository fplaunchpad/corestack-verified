(* Step 4 and the refusals of section 2 of rule_10.md a second time. Of the definition only the types of the question are used. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Chain_spec
open Plain_scene

(* {1 A window}  The scenes whose day is one of the days of the window. *)

let[@def] rec scenes_there (from : t) (behind : t) (l : scene list) : t = match l with [] -> 0Z | s :: r -> scenes_there from behind r + (if falls_in from behind 0Z s.at then 1Z else 0Z)
let[@def] rec valued_there (c : chain) (from : t) (behind : t) (l : scene list) : t =
  match l with [] -> 0Z | s :: r -> valued_there c from behind r + (if falls_in from behind 0Z s.at && has_value c s then 1Z else 0Z)
let[@def] rec sum_there (c : chain) (trees : tree list) (from : t) (behind : t) (l : scene list) : t =
  match l with [] -> 0Z | s :: r -> sum_there c trees from behind r + (if falls_in from behind 0Z s.at && has_value c s then trees_add c s trees else 0Z)
let[@def] is (v : t option) (w : t) : bool = match v with None -> false | Some v -> v = w
let[@def] window_right (c : chain) (trees : tree list) (from : t) (behind : t) (figure : t option) (why : t option) (number : t option) (with_value : t option) : bool =
  let n = scenes_there from behind c.scenes in let m = valued_there c from behind c.scenes in
  is number n && is with_value m && is why (if n = 0Z then 1Z else if m = 0Z then 2Z else 0Z)
  && (match figure with None -> m = 0Z | Some r -> 1Z <= m && is_nearest (c.scale.a * sum_there c trees from behind c.scenes) (c.scale.b * (Plain_range.amount_of trees * m)) r)
(* The windows are pairs of numbers: the first day, and the day behind the last. Each has four values, in the same order, and there is nothing else. *)
let[@def] rec each_right (c : chain) (trees : tree list) (days : t option list) (r : t option list) : bool =
  match days with
  | Some from :: Some behind :: more -> (match r with figure :: why :: number :: known :: later -> window_right c trees from behind figure why number known && each_right c trees more later | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)

(* {1 What is wrong} *)

let[@def] odd_moment (v : t) : bool = outside 0Z v 10_000_000_000_000Z
let[@def] rec odd_scene (l : scene list) : bool = match l with [] -> false | s :: r -> odd_scene r || odd_moment s.at
let[@def] rec odd_weather (l : weather list) : bool = match l with [] -> false | w :: r -> odd_weather r || odd_moment w.given_at || (match r with [] -> false | n :: _ -> n.given_at <= w.given_at)
let[@def] rec odd_layers (l : four list list) : bool = match l with [] -> false | v :: r -> odd_layers r || Plain_range.bad_fours v
let[@def] rec odd_numbers (l : weather list) : bool = match l with [] -> false | w :: r -> odd_numbers r || odd_layers w.layers
let[@def] rec all_seen_at (c : chain) (l : scene list) : pixel list = match l with [] -> [] | s :: r -> seen_at c s :: all_seen_at c r
let[@def] odd_trees (l : tree list) : bool = outside 1Z (Plain_range.amount_of l) 1_000Z || Plain_range.bad_trees l
(* The refusals behind those of the windows, in the order of the rule: 13 Size, 14 Scene, 15 Time, 16 Weather, 17 Place, 18 Tree and 19 Scale. *)
let[@def] month_checks (c : chain) (trees : tree list) : check list =
  [ { code = 13Z; holds_ = 101Z <= Plain_range.amount_of c.scenes || 1_001Z <= Plain_range.amount_of c.weathers || outside 1Z c.side 4Z }; { code = 14Z; holds_ = Plain_range.bad_scene (all_seen_at c c.scenes) };
    { code = 15Z; holds_ = odd_scene c.scenes || odd_weather c.weathers }; { code = 16Z; holds_ = odd_numbers c.weathers };
    { code = 17Z; holds_ = outside 0Z c.to_right 1_000_000_000Z || outside 0Z c.upward 1_000_000_000Z }; { code = 18Z; holds_ = odd_trees trees }; { code = 19Z; holds_ = Plain_range.bad_scale c.scale } ]
