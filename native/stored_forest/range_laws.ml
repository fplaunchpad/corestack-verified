(* A question is refused by the definition exactly when the second statement refuses it, with the same name. *)
open Bigint
open Common_plain
open Asked_spec
open Range_spec
open Reading_laws
open Plain_range
open Named_laws

let rec (amount_is @ total) (l : ('a : immutable_data) list) : {u : unit | many l = amount_of l && 0Z <= amount_of l} = amount_of_def l; many_none l; match l with [] -> () | v :: r -> amount_is r; many_step v r
let (is_there @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (off low v high)} = in__def low v high; off_def low v high
let (is_known_there @ total) (low : t) (v : t option) (high : t) : {u : unit | in_or_missing low v high === not (off_known low v high)} =
  in_or_missing_def low v high; off_known_def low v high; match v with Some v -> is_there low v high | None -> ()
let (stored_is @ total) (v : t option) : {u : unit | stored_in v === not (bad_stored v)} = stored_in_def v; bad_stored_def v; is_known_there 0Z v 65_535Z
let rec (scenes_are @ total) (l : pixel list) : {u : unit | scenes_in l === not (bad_scene l)} =
  scenes_in_def l; bad_scene_def l;
  match l with [] -> () | p :: r -> stored_is p.b1; stored_is p.b2; stored_is p.b3; stored_is p.b4; stored_is p.b5; stored_is p.b6; stored_is p.b7; stored_is p.heat; scenes_are r
let (moment_is @ total) (v : t) : {u : unit | time_in v === not (bad_moment v)} = time_in_def v; bad_moment_def v; is_there (-100_000_000_000_000Z) v 100_000_000_000_000Z
let rec (times_are @ total) (last : {d : t | -100_000_000_000_001Z <= d}) (l : image list) : {u : unit | times_rise last l === (not (bad_times l) && (match l with [] -> true | i :: _ -> last < i.taken))} =
  times_rise_def last l; bad_times_def l;
  match l with [] -> () | i :: r -> bad_moment_def i.taken; off_def (-100_000_000_000_000Z) i.taken 100_000_000_000_000Z; if last < i.taken then times_are i.taken r else ()
let (measure_is @ total) (v : t option) : {u : unit | weather_in v === not (bad_measure v)} = weather_in_def v; bad_measure_def v; is_known_there (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z
let rec (fours_are @ total) (l : four list) : {u : unit | fours_in l === not (bad_fours l)} =
  fours_in_def l; bad_fours_def l; match l with [] -> () | v :: r -> measure_is v.lower_left; measure_is v.lower_right; measure_is v.upper_left; measure_is v.upper_right; fours_are r
let rec (weathers_are @ total) (l : image list) : {u : unit | weathers_in l === not (bad_weather l)} = weathers_in_def l; bad_weather_def l; match l with [] -> () | i :: r -> fours_are i.quantities; weathers_are r
let (far_is @ total) (v : t) : {u : unit | far_in v === not (bad_far v)} = far_in_def v; bad_far_def v; is_there (-1_000_000_000_000Z) v 1_000_000_000_000Z
let (place_is @ total) (p : place) : {u : unit | place_in p === not (bad_place p)} = place_in_def p; bad_place_def p; far_is p.left; far_is p.right; far_is p.below; far_is p.above
let rec (inside_are @ total) (p : place) (l : pixel list) : {u : unit | pixels_inside p l === not (some_outside p l)} =
  pixels_inside_def p l; some_outside_def p l; match l with [] -> () | v :: r -> in__def p.left v.x p.right; in__def p.below v.y p.above; inside_are p r
let rec (new_is @ total) (z : t) (l : t list) : {u : unit | is_new z l === (times_there z l = 0Z) && 0Z <= times_there z l} = is_new_def z l; times_there_def z l; match l with [] -> () | _ :: r -> new_is z r
let rec (zones_are @ total) (l : t list) : {u : unit | zones_in l === not (bad_zones l)} = zones_in_def l; bad_zones_def l; match l with [] -> () | z :: r -> is_there 1Z z 100Z; new_is z r; zones_are r
let rec (same_zones @ total) (l : forest list) : {u : unit | zones_of l === zones_with l} = zones_of_def l; zones_with_def l; match l with [] -> () | _ :: r -> same_zones r
let (node_is @ total) (n : t) (i : t) (v : node) : {u : unit | node_in n i v === not (bad_node n i v)} =
  node_in_def n i v; bad_node_def n i v;
  match v with
  | Leaf v -> is_there (-1_000_000_000_000Z) v 1_000_000_000_000Z
  | Split s -> is_there 0Z s.feature 25Z; is_there (-1_000_000_000_000_000_000Z) s.limit 1_000_000_000_000_000_000Z; bad_way_def n i s.at_most; bad_way_def n i s.beyond
let rec (nodes_are @ total) (n : t) (i : t) (l : node list) : {u : unit | nodes_in n i l === not (bad_nodes n i l)} = nodes_in_def n i l; bad_nodes_def n i l; match l with [] -> () | v :: r -> node_is n i v; nodes_are n (i + 1Z) r
let rec (trees_are @ total) (l : tree list) : {u : unit | trees_in l === not (bad_trees l)} =
  trees_in_def l; bad_trees_def l; match l with [] -> () | v :: r -> bad_tree_def v; amount_is v.nodes; is_there 1Z (many v.nodes) 100_000Z; nodes_are (many v.nodes) 0Z v.nodes; (if nodes_in (many v.nodes) 0Z v.nodes then named_is (many v.nodes) v.nodes else ()); trees_are r
let rec (forests_are @ total) (l : forest list) : {u : unit | forests_in l === not (bad_forests l)} =
  forests_in_def l; bad_forests_def l; match l with [] -> () | f :: r -> amount_is f.trees; is_there 1Z (many f.trees) 1_000Z; trees_are f.trees; forests_are r
let (scale_is @ total) (s : scale) : {u : unit | scale_in s === not (bad_scale s)} = scale_in_def s; bad_scale_def s; is_there 1Z s.a 1_000_000_000Z; is_there 1Z s.b 1_000_000_000Z

(* What a question that is not refused has, as far as the figures need it. *)
let[@def] is_sound (q : question) : bool = scenes_in q.pixels && place_in q.place && pixels_inside q.place q.pixels && zones_in (zones_of q.forests) && forests_in q.forests && 1Z <= q.scale.a && 1Z <= q.scale.b
let (refused_is @ total) (q : question) : {u : unit | refusal_of q = first_reason (checks_of q) && (refusal_of q <> 0Z || is_sound q)} =
  refusal_of_def q; checks_of_def q; is_sound_def q; amount_is q.images; amount_is q.zones; amount_is q.forests; scenes_are q.pixels; moment_is q.time; times_are (-100_000_000_000_001Z) q.images; bad_times_def q.images;
  (match q.images with [] -> () | i :: _ -> bad_moment_def i.taken; off_def (-100_000_000_000_000Z) i.taken 100_000_000_000_000Z);
  weathers_are q.images; place_is q.place; inside_are q.place q.pixels; zones_are q.zones; same_zones q.forests; zones_are (zones_of q.forests); forests_are q.forests; scale_is q.scale; scale_in_def q.scale;
  in__def 1Z q.scale.a 1_000_000_000Z; in__def 1Z q.scale.b 1_000_000_000Z;
  match checks_of q with
  | [ a; b; c; d; e; f; g; h ] ->
    first_reason_def [ a; b; c; d; e; f; g; h ]; first_reason_def [ b; c; d; e; f; g; h ]; first_reason_def [ c; d; e; f; g; h ]; first_reason_def [ d; e; f; g; h ]; first_reason_def [ e; f; g; h ]; first_reason_def [ f; g; h ];
    first_reason_def [ g; h ]; first_reason_def [ h ]; first_reason_def []
  | _ -> ()
