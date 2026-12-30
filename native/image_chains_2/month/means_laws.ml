(* The figures of the windows and the refusals: the definition is right by the second statement, and no other figures are. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Chain_spec
open Means_spec
open Plain_scene
open Plain_month

(* {1 A window} *)

(* What a question that is not refused has. *)
let[@def] is_good (c : chain) (trees : tree list) : bool = Scene_laws.is_well c && Range_spec.trees_in trees && 1Z <= many trees && Range_spec.scenes_in (pixels_of c c.scenes) && 1Z <= c.scale.a && 1Z <= c.scale.b
let (scene_is @ total) (c : chain) (s : scene) : {u : unit | Scene_spec.pixel_of c s === seen_at c s} = Scene_spec.pixel_of_def c s; seen_at_def c s
let rec (found_is @ total) (c : {c : chain | Scene_laws.is_well c}) (trees : {l : tree list | Range_spec.trees_in l}) (from : t) (behind : t) (l : {l : scene list | Range_spec.scenes_in (pixels_of c l)}) :
    {u : unit | let f = found_in { Window_spec.from; behind } (all_valued c trees l) in
      f.number = scenes_there from behind l && f.with_value = valued_there c from behind l && f.adds = sum_there c trees from behind l && 0Z <= f.with_value && f.with_value <= f.number} =
  let w = { Window_spec.from; behind } in let v = all_valued c trees l in all_valued_def c trees l; found_in_def w v; scenes_there_def from behind l; valued_there_def c from behind l; sum_there_def c trees from behind l;
  pixels_of_def c l; Range_spec.scenes_in_def (pixels_of c l);
  match l with [] -> () | s :: r -> scene_is c s; Feature_laws.is_stored_def (seen_at c s); Common_laws.in_is 0Z w s.at; Scene_laws.value_is c trees s; found_is c trees from behind r
let (denominator @ total) (m : {m : t | 1Z <= m}) (n : {n : t | 1Z <= n}) (b : {b : t | 1Z <= b}) : {u : unit | 0Z < b * (n * m) && b * (n * m) = m * n * b} = Weather_laws.up_product n m; Weather_laws.up_product b (n * m)
let (is_told @ total) (v : t option) (w : t) : {u : unit | is v w === (v === Some w)} = is_def v w
let (window_is @ total) (c : chain) (trees : {trees : tree list | is_good c trees}) (from : t) (behind : t) (figure : t option) (why : t option) (number : t option) (known : t option) :
    {u : unit | let f = found_in { Window_spec.from; behind } (all_valued c trees c.scenes) in
      window_right c trees from behind figure why number known === (figure === (if why_of f = 0Z then Some (Cell_spec.nearest (f.adds * c.scale.a) (f.with_value * many trees * c.scale.b)) else None)
        && why === Some (why_of f) && number === Some f.number && known === Some f.with_value)} =
  is_good_def c trees; window_right_def c trees from behind figure why number known; found_is c trees from behind c.scenes; let f = found_in { Window_spec.from; behind } (all_valued c trees c.scenes) in why_of_def f; Range_laws.amount_is trees;
  is_told number f.number; is_told known f.with_value; is_told why (why_of f);
  if 1Z <= f.with_value then begin
    denominator f.with_value (many trees) c.scale.b; let p = f.adds * c.scale.a in let q = f.with_value * many trees * c.scale.b in let r = Cell_spec.nearest p q in Place_laws.nearest_is p q;
    match figure with Some v -> if is_nearest p q v then Forest_laws.nearest_one p q v r else () | None -> () end
  else ()
let rec (figures_are @ total) (c : chain) (trees : {trees : tree list | is_good c trees}) (days : t option list) : {u : unit | each_right c trees days (figures c (many trees) (all_valued c trees c.scenes) days)} =
  let v = all_valued c trees c.scenes in let a = figures c (many trees) v days in figures_def c (many trees) v days; each_right_def c trees days a;
  match days with
  | Some from :: Some behind :: r -> (match a with figure :: why :: number :: known :: _ -> window_is c trees from behind figure why number known | _ -> ()); figures_are c trees r
  | _ -> ()
let rec (figures_one @ total) (c : chain) (trees : {trees : tree list | is_good c trees}) (days : t option list) (a : {a : t option list | each_right c trees days a}) : {u : unit | a === figures c (many trees) (all_valued c trees c.scenes) days} =
  let v = all_valued c trees c.scenes in figures_def c (many trees) v days; each_right_def c trees days a;
  match days with
  | Some from :: Some behind :: r -> (match a with figure :: why :: number :: known :: b -> window_is c trees from behind figure why number known; figures_one c trees r b | _ -> ())
  | _ -> ()

(* {1 The refusals} *)

let (between @ total) (low : t) (v : t) (high : t) : {u : unit | Range_spec.in_ low v high === not (outside low v high)} = Range_spec.in__def low v high; outside_def low v high
let (moment_is @ total) (v : t) : {u : unit | moment_in v === not (odd_moment v)} = moment_in_def v; odd_moment_def v; outside_def 0Z v 10_000_000_000_000Z
let rec (scenes_timed_is @ total) (l : scene list) : {u : unit | scenes_timed l === not (odd_scene l)} = scenes_timed_def l; odd_scene_def l; match l with [] -> () | s :: r -> moment_is s.at; scenes_timed_is r
let rec (weathers_timed_is @ total) (last : t) (l : weather list) : {u : unit | weathers_timed last l === (not (odd_weather l) && (match l with [] -> true | w :: _ -> last < w.given_at))} =
  weathers_timed_def last l; odd_weather_def l; match l with [] -> () | w :: r -> moment_is w.given_at; weathers_timed_is w.given_at r
let rec (layers_in_is @ total) (l : four list list) : {u : unit | layers_in l === not (odd_layers l)} = layers_in_def l; odd_layers_def l; match l with [] -> () | v :: r -> Range_laws.fours_are v; layers_in_is r
let rec (weathers_in_is @ total) (l : weather list) : {u : unit | weathers_in l === not (odd_numbers l)} = weathers_in_def l; odd_numbers_def l; match l with [] -> () | w :: r -> layers_in_is w.layers; weathers_in_is r
let rec (pixels_are @ total) (c : chain) (l : scene list) : {u : unit | pixels_of c l === all_seen_at c l} = pixels_of_def c l; all_seen_at_def c l; match l with [] -> () | s :: r -> scene_is c s; pixels_are c r
let (trees_fine @ total) (l : tree list) : {u : unit | Range_spec.forests_in (forest_of l) === not (odd_trees l) && (odd_trees l || (Range_spec.trees_in l && 1Z <= many l))} =
  forest_of_def l; Range_spec.forests_in_def (forest_of l); Range_spec.forests_in_def []; odd_trees_def l; Range_laws.amount_is l; between 1Z (many l) 1_000Z; Range_spec.in__def 1Z (many l) 1_000Z; Range_laws.trees_are l
let (refusal_is @ total) (c : chain) (trees : tree list) : {u : unit | refusal c trees = first_reason (month_checks c trees)} =
  refusal_def c trees; let l = month_checks c trees in month_checks_def c trees; Range_laws.amount_is c.scenes; Range_laws.amount_is c.weathers; between 1Z c.side 4Z; pixels_are c c.scenes; Range_laws.scenes_are (all_seen_at c c.scenes);
  scenes_timed_is c.scenes; weathers_timed_is (-1Z) c.weathers; odd_weather_def c.weathers; (match c.weathers with [] -> () | w :: _ -> odd_moment_def w.given_at; outside_def 0Z w.given_at 10_000_000_000_000Z);
  weathers_in_is c.weathers; between 0Z c.to_right 1_000_000_000Z; between 0Z c.upward 1_000_000_000Z; trees_fine trees; Range_laws.scale_is c.scale;
  first_reason_def l;
  match l with
  | [ _; b; c; d; e; f; g ] -> first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
  | _ -> ()
let (good_is @ total) (c : {c : chain | has_room c}) (trees : {trees : tree list | refusal c trees = 0Z}) : {u : unit | is_good c trees} =
  refusal_def c trees; is_good_def c trees; has_room_def c; Scene_laws.is_well_def c; Range_spec.in__def 1Z c.side 4Z; Range_spec.in__def 0Z c.to_right 1_000_000_000Z; Range_spec.in__def 0Z c.upward 1_000_000_000Z; trees_fine trees;
  Range_spec.scale_in_def c.scale; Range_spec.in__def 1Z c.scale.a 1_000_000_000Z; Range_spec.in__def 1Z c.scale.b 1_000_000_000Z
