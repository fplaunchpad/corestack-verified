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

(* {1 One image} *)

let rec (layer_is @ total) (j : {j : t | 0Z <= j}) (l : {l : four list list | layers_even l && j < many l}) : {u : unit | many (layer_in j l) = 17Z && layer_in j l === layer_said j l} =
  layers_even_def l; layer_in_def j l; layer_said_def j l; many_none l; match l with [] -> () | v :: r -> many_step v r; if j = 0Z then () else layer_is (j - 1Z) r
let rec (layers_sum @ total) (w : {w : weather | layers_even w.layers}) (k : t) (is_right : bool) (is_upper : bool) (j : {j : t | 0Z <= j}) (n : {n : t | n <= many w.layers}) :
    {u : unit | let m = layers_from w j n in images_even m && total_in w.given_at k is_right is_upper m = image_adds k is_right is_upper w j n && known_in w.given_at k is_right is_upper m = image_known k is_right is_upper w j n} =
  let time = w.given_at in let m = layers_from w j n in layers_from_def w j n; images_even_def m; total_in_def time k is_right is_upper m; known_in_def time k is_right is_upper m; image_adds_def k is_right is_upper w j n; image_known_def k is_right is_upper w j n;
  if n <= j then ()
  else begin
    layer_is j w.layers; number_said_def j k is_right is_upper w; number_there_def j k is_right is_upper w; number_adds_def j k is_right is_upper w; in_day_def time time; Plain_range.off_def (-43_200_000Z) 0Z 43_199_999Z; layers_sum w k is_right is_upper (j + 1Z) n end
[@@decreases if n <= j then 0Z else n - j]
let (image_sums_are @ total) (w : {w : weather | layers_even w.layers}) (k : t) (is_right : bool) (is_upper : bool) (n : {n : t | n <= many w.layers}) :
    {u : unit | let a = cell_held is_right is_upper (held_at k (image_sums w n)) in many (image_sums w n) = 17Z && a.total = image_adds k is_right is_upper w 0Z n && a.count = image_known k is_right is_upper w 0Z n && 0Z <= a.count} =
  image_sums_def w n; layers_sum w k is_right is_upper 0Z n; nothings_are 17Z k; day_adds w.given_at k is_right is_upper (layers_from w 0Z n) (nothings 17Z); nothing_def (); cell_held_def is_right is_upper (nothing ())
let (scene_day @ total) (time : t) (w : weather) : {u : unit | is_of_scene time w === in_day time w.given_at} = is_of_scene_def time w; day_is time { taken = w.given_at; quantities = [] }
let rec (has_images_is @ total) (time : t) (l : weather list) : {u : unit | has_images time l === not (no_weather time l)} =
  has_images_def time l; no_weather_def time l; match l with [] -> () | w :: r -> scene_day time w; has_images_is time r
let rec (image_none @ total) (k : t) (is_right : bool) (is_upper : bool) (w : weather) (j : t) (n : t) : {u : unit | let m = image_known k is_right is_upper w j n in 0Z <= m && (m <> 0Z || image_adds k is_right is_upper w j n = 0Z)} =
  image_known_def k is_right is_upper w j n; image_adds_def k is_right is_upper w j n; number_there_def j k is_right is_upper w; number_adds_def j k is_right is_upper w; if n <= j then () else image_none k is_right is_upper w (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]

(* {1 All images of the day} *)

let[@def] rec lines_at (k : t) (l : four_lines list) : four_lines = match l with [] -> start () | y :: r -> if k <= 0Z then y else lines_at (k - 1Z) r
let[@def] cell_line (is_right : bool) (is_upper : bool) (y : four_lines) : line = if is_upper then (if is_right then y.l4 else y.l3) else if is_right then y.l2 else y.l1
let rec (starts_are @ total) (n : {n : t | 0Z <= n}) (k : t) : {u : unit | many (starts n) = n && lines_at k (starts n) === start ()} =
  let l = starts n in starts_def n; lines_at_def k l; many_none l; if n = 0Z then () else begin many_step (start ()) (starts (n - 1Z)); starts_are (n - 1Z) (k - 1Z) end
[@@decreases n]
let rec (sizes_kept @ total) (y : four_lines list) (d : {d : held_four list | many d = many y}) : {u : unit | many (with_sums y d) = many y} =
  with_sums_def y d; many_none y; many_none d; match y, d with v :: s, h :: r -> many_step v s; many_step h r; sizes_kept s r; (match with_sums y d with [] -> () | a :: b -> many_step a b) | _ -> ()
let rec (sums_added @ total) (k : {k : t | 0Z <= k}) (is_right : bool) (is_upper : bool) (y : {y : four_lines list | k < many y}) (d : {d : held_four list | many d = many y}) :
    {u : unit | let z = with_sums y d in many z = many y && cell_line is_right is_upper (lines_at k z) === with_cell (cell_line is_right is_upper (lines_at k y)) 1Z (cell_held is_right is_upper (held_at k d))} =
  let z = with_sums y d in with_sums_def y d; lines_at_def k z; lines_at_def k y; held_at_def k d; many_none y; many_none d; cell_line_def is_right is_upper (lines_at k y); cell_line_def is_right is_upper (lines_at k z);
  cell_held_def is_right is_upper (held_at k d);
  match y, d with
  | v :: s, h :: r -> many_step v s; many_step h r; sizes_kept y d; if k = 0Z then () else sums_added (k - 1Z) is_right is_upper s r
  | _ -> ()
let rec (images_drawn @ total) (time : t) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) (m : t) (n : {n : t | n <= m}) (l : {l : weather list | weathers_even m l}) (y : {y : four_lines list | many y = 17Z}) :
    {u : unit | let z = over_images time n l y in many z = 17Z && cell_line is_right is_upper (lines_at k z) === drawn (cell_line is_right is_upper (lines_at k y)) (images_told time k is_right is_upper n l)} =
  weathers_even_def m l; over_images_def time n l y; images_told_def time k is_right is_upper n l; drawn_def (cell_line is_right is_upper (lines_at k y)) (images_told time k is_right is_upper n l);
  match l with
  | [] -> ()
  | w :: r -> scene_day time w;
    if in_day time w.given_at then begin image_sums_are w k is_right is_upper n; let d = image_sums w n in sums_added k is_right is_upper y d; images_drawn time k is_right is_upper m n r (with_sums y d) end
    else images_drawn time k is_right is_upper m n r y

(* {1 The mean of a corner} *)

(* Each part has the weight 1, and none has fewer than 0 images. *)
let[@def] rec are_ones (l : part list) : bool = match l with [] -> true | m :: r -> m.heavy = 1Z && 0Z <= m.known && are_ones r
let rec (told_ones @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (l : weather list) : {u : unit | are_ones (images_told time k is_right is_upper n l)} =
  let m = images_told time k is_right is_upper n l in images_told_def time k is_right is_upper n l; are_ones_def m; match l with [] -> () | w :: r -> image_none k is_right is_upper w 0Z n; told_ones time k is_right is_upper n r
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
  let n = c.side * c.side in let l = images_told time k is_right is_upper n c.weathers in let y = starts 17Z in corners_def c time; corner_def c time k is_right is_upper; starts_are 17Z k; start_def (); cell_line_def is_right is_upper (start ());
  images_drawn time k is_right is_upper n n c.weathers y; let z = over_images time n c.weathers y in means_held k is_right is_upper z; told_ones time k is_right is_upper n c.weathers;
  let s = cell_line is_right is_upper (start ()) in ones_drawn s l; drawn_is 0Z s l; let v = drawn s l in over_limit_def 0Z s; over_limit_def 0Z v; mean_held_def v;
  if members_known l = 0Z then () else up_product (members_known l) (unders l)
