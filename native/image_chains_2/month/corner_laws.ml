(* The corners of a day: the numbers that the definition comes to are those of the second statement. *)
open Bigint
open Word_spec
open Asked_spec
open Forest_spec
open Chain_spec
open Scene_spec
open Reading_laws
open Plain_forest
open Weather_laws
open Plain_scene

(* {1 One layer} *)

let rec (layer_is @ total) (j : {j : t | 0Z <= j}) (l : {l : four list list | layers_even l && j < many l}) : {u : unit | many (layer_in j l) = 17Z && layer_in j l === layer_said j l} =
  layers_even_def l; layer_in_def j l; layer_said_def j l; many_none l; match l with [] -> () | v :: r -> many_step v r; if j = 0Z then () else layer_is (j - 1Z) r
let rec (layers_are @ total) (time : t) (j : t) (k : t) (is_right : bool) (is_upper : bool) (n : {n : t | 0Z <= j && j < n}) (l : {l : weather list | weathers_even n l}) :
    {u : unit | let m = layer_of j l in images_even m && has_day time m === not (no_weather time l) && total_in time k is_right is_upper m = total_days time j k is_right is_upper l && known_in time k is_right is_upper m = known_days time j k is_right is_upper l} =
  let m = layer_of j l in weathers_even_def n l; layer_of_def j l; images_even_def m; has_day_def time m; no_weather_def time l; total_in_def time k is_right is_upper m; known_in_def time k is_right is_upper m;
  total_days_def time j k is_right is_upper l; known_days_def time j k is_right is_upper l;
  match l with [] -> () | w :: r -> layer_is j w.layers; day_is time { taken = w.given_at; quantities = layer_in j w.layers }; number_said_def j k is_right is_upper w; layers_are time j k is_right is_upper n r
let[@def] layer_day (time : t) (j : t) (l : weather list) : held_four list = day_over time (layer_of j l) (nothings 17Z)
let (layer_day_is @ total) (time : t) (j : t) (k : t) (is_right : bool) (is_upper : bool) (n : {n : t | 0Z <= j && j < n}) (l : {l : weather list | weathers_even n l}) :
    {u : unit | let a = cell_held is_right is_upper (held_at k (layer_day time j l)) in many (layer_day time j l) = 17Z && a.total = total_days time j k is_right is_upper l && a.count = known_days time j k is_right is_upper l && 0Z <= a.count} =
  layer_day_def time j l; layers_are time j k is_right is_upper n l; nothings_are 17Z k; day_adds time k is_right is_upper (layer_of j l) (nothings 17Z); nothing_def (); cell_held_def is_right is_upper (nothing ())

(* {1 All layers} *)

let[@def] rec lines_at (k : t) (l : four_lines list) : four_lines = match l with [] -> start () | y :: r -> if k <= 0Z then y else lines_at (k - 1Z) r
let[@def] cell_line (is_right : bool) (is_upper : bool) (y : four_lines) : line = if is_upper then (if is_right then y.l4 else y.l3) else if is_right then y.l2 else y.l1
let rec (starts_are @ total) (n : {n : t | 0Z <= n}) (k : t) : {u : unit | many (starts n) = n && lines_at k (starts n) === start ()} =
  let l = starts n in starts_def n; lines_at_def k l; many_none l; if n = 0Z then () else begin many_step (start ()) (starts (n - 1Z)); starts_are (n - 1Z) (k - 1Z) end
[@@decreases n]
let rec (sizes_kept @ total) (y : four_lines list) (d : {d : held_four list | many d = many y}) : {u : unit | many (with_layer y d) = many y} =
  with_layer_def y d; many_none y; many_none d; match y, d with v :: s, h :: r -> many_step v s; many_step h r; sizes_kept s r; (match with_layer y d with [] -> () | a :: b -> many_step a b) | _ -> ()
let rec (layer_added @ total) (k : {k : t | 0Z <= k}) (is_right : bool) (is_upper : bool) (y : {y : four_lines list | k < many y}) (d : {d : held_four list | many d = many y}) :
    {u : unit | let z = with_layer y d in many z = many y && cell_line is_right is_upper (lines_at k z) === with_cell (cell_line is_right is_upper (lines_at k y)) 1Z (cell_held is_right is_upper (held_at k d))} =
  let z = with_layer y d in with_layer_def y d; lines_at_def k z; lines_at_def k y; held_at_def k d; many_none y; many_none d; cell_line_def is_right is_upper (lines_at k y); cell_line_def is_right is_upper (lines_at k z);
  cell_held_def is_right is_upper (held_at k d);
  match y, d with
  | v :: s, h :: r -> many_step v s; many_step h r; sizes_kept y d; if k = 0Z then () else layer_added (k - 1Z) is_right is_upper s r
  | _ -> ()
let rec (layers_drawn @ total) (c : {c : chain | weathers_even (c.side * c.side) c.weathers}) (time : t) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) (j : {j : t | 0Z <= j}) (n : {n : t | 0Z <= n && j + n <= c.side * c.side})
    (y : {y : four_lines list | many y = 17Z}) :
    {u : unit | let z = over_layers time c.weathers j n y in many z = 17Z && cell_line is_right is_upper (lines_at k z) === drawn (cell_line is_right is_upper (lines_at k y)) (members c time k is_right is_upper j (j + n))} =
  over_layers_def time c.weathers j n y; let l = members c time k is_right is_upper j (j + n) in members_def c time k is_right is_upper j (j + n); let v = cell_line is_right is_upper (lines_at k y) in drawn_def v l;
  if n = 0Z then ()
  else begin
    layer_day_is time j k is_right is_upper (c.side * c.side) c.weathers; layer_day_def time j c.weathers; let d = layer_day time j c.weathers in layer_added k is_right is_upper y d;
    layers_drawn c time k is_right is_upper (j + 1Z) (n - 1Z) (with_layer y d) end
[@@decreases n]

(* {1 The mean of a corner} *)

(* Each part has the weight 1, and none has fewer than 0 images. *)
let[@def] rec are_ones (l : part list) : bool = match l with [] -> true | m :: r -> m.heavy = 1Z && 0Z <= m.known && are_ones r
let rec (known_up @ total) (time : t) (j : t) (k : t) (is_right : bool) (is_upper : bool) (l : weather list) : {u : unit | 0Z <= known_days time j k is_right is_upper l} =
  known_days_def time j k is_right is_upper l; match l with [] -> () | _ :: r -> known_up time j k is_right is_upper r
let rec (members_ones @ total) (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) : {u : unit | are_ones (members c time k is_right is_upper j n)} =
  let l = members c time k is_right is_upper j n in members_def c time k is_right is_upper j n; are_ones_def l; if n <= j then () else begin known_up time j k is_right is_upper c.weathers; members_ones c time k is_right is_upper (j + 1Z) n end
[@@decreases if n <= j then 0Z else n - j]
let rec (ones_drawn @ total) (y : line) (l : {l : part list | are_ones l}) :
    {u : unit | let z = drawn y l in are_parts l && z.sum.low = y.sum.low * unders l && z.weight = y.weight + members_known l && 0Z <= members_known l && 0Z < unders l && (members_known l <> 0Z || excess 0Z l = 0Z)} =
  drawn_def y l; are_ones_def l; are_parts_def l; unders_def l; members_known_def l; excess_def 0Z l;
  match l with
  | [] -> ()
  | m :: r -> is_part_def m; let h = { total = m.adds; count = m.known } in with_cell_def y m.heavy h; ones_drawn (with_cell y m.heavy h) r; if m.known = 0Z then () else begin product_of_3 y.sum.low m.known (unders r); up_product m.known (unders r) end
let rec (means_held @ total) (k : {k : t | 0Z <= k}) (is_right : bool) (is_upper : bool) (l : {l : four_lines list | k < many l}) :
    {u : unit | many (corners_of l) = many l && cell_held is_right is_upper (held_at k (corners_of l)) === mean_held (cell_line is_right is_upper (lines_at k l))} =
  let z = corners_of l in corners_of_def l; lines_at_def k l; held_at_def k z; many_none l; cell_line_def is_right is_upper (lines_at k l); cell_held_def is_right is_upper (held_at k z);
  match l with [] -> () | y :: r -> many_step y r; many_none r; corners_of_def r; (match z with [] -> () | a :: b -> many_step a b; many_none b; if k = 0Z then (if many r = 0Z then () else means_held 0Z is_right is_upper r) else means_held (k - 1Z) is_right is_upper r)
(* A corner of the definition is that of the second statement, as the same two numbers. *)
let (corner_is @ total) (c : {c : chain | weathers_even (c.side * c.side) c.weathers}) (time : t) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) :
    {u : unit | let h = cell_held is_right is_upper (held_at k (corners c time)) in let p = corner c time k is_right is_upper in many (corners c time) = 17Z && h.total = p.adds && h.count = p.known && 0Z <= p.known && (p.known <> 0Z || p.adds = 0Z)} =
  let n = c.side * c.side in let l = members c time k is_right is_upper 0Z n in let y = starts 17Z in corners_def c time; corner_def c time k is_right is_upper; starts_are 17Z k; start_def (); cell_line_def is_right is_upper (start ());
  let _ : {u : unit | 0Z <= n} = () in layers_drawn c time k is_right is_upper 0Z n y; let z = over_layers time c.weathers 0Z n y in means_held k is_right is_upper z; members_ones c time k is_right is_upper 0Z n;
  let s = cell_line is_right is_upper (start ()) in ones_drawn s l; drawn_is 0Z s l; let v = drawn s l in over_limit_def 0Z s; over_limit_def 0Z v; mean_held_def v;
  if members_known l = 0Z then () else up_product (members_known l) (unders l)
