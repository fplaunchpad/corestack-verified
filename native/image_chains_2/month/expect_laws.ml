(* What a reader expects of the figures: weather near no scene, the lowest and the highest leaf, one scene with a value, and a cell without a number. *)
open Bigint
open Word_spec
open Asked_spec
open Forest_spec
open Chain_spec
open Reading_laws
open Plain_range
open Plain_forest
open Weather_laws
open Feature_laws
open Side_laws
open Lead_laws
open Walk_laws
open Plain_scene

(* {1 A weather image near no scene}  [far w l] says that no scene of [l] has [w] on its day. [put_in i w l] is [l] with [w] at place [i]. *)

let[@def] rec far (w : weather) (l : scene list) : bool = match l with [] -> true | s :: r -> not (in_day s.at w.given_at) && far w r
let[@def] rec put_in (i : t) (w : weather) (l : weather list) : weather list = match l with [] -> [ w ] | v :: r -> if i <= 0Z then w :: l else v :: put_in (i - 1Z) w r
let[@def] with_weather (c : chain) (l : weather list) : chain = { c with weathers = l }
let rec (layer_far @ total) (time : t) (j : t) (i : t) (w : {w : weather | not (in_day time w.given_at)}) (l : weather list) (day : held_four list) :
    {u : unit | let a = Scene_spec.layer_of j (put_in i w l) in let b = Scene_spec.layer_of j l in day_over time a day === day_over time b day && has_day time a === has_day time b} =
  let a = Scene_spec.layer_of j (put_in i w l) in let b = Scene_spec.layer_of j l in put_in_def i w l; Scene_spec.layer_of_def j l; Scene_spec.layer_of_def j (put_in i w l); Scene_spec.layer_of_def j [];
  let x = { taken = w.given_at; quantities = Scene_spec.layer_in j w.layers } in day_is time x; day_over_def time a day; day_over_def time b day; has_day_def time a; has_day_def time b;
  match l with
  | [] -> ()
  | v :: r -> if i <= 0Z then () else begin let y = { taken = v.given_at; quantities = Scene_spec.layer_in j v.layers } in layer_far time j (i - 1Z) w r (if is_of_day time y then with_image day y.quantities else day) end
let rec (layers_far @ total) (time : t) (i : t) (w : {w : weather | not (in_day time w.given_at)}) (l : weather list) (j : t) (n : t) (y : Scene_spec.four_lines list) :
    {u : unit | Scene_spec.over_layers time (put_in i w l) j n y === Scene_spec.over_layers time l j n y} =
  Scene_spec.over_layers_def time (put_in i w l) j n y; Scene_spec.over_layers_def time l j n y;
  if n <= 0Z then () else begin layer_far time j i w l (nothings 17Z); layers_far time i w l (j + 1Z) (n - 1Z) (Scene_spec.with_layer y (day_over time (Scene_spec.layer_of j l) (nothings 17Z))) end
[@@decreases if n <= 0Z then 0Z else n]
let (value_far @ total) (c : chain) (trees : tree list) (i : t) (w : weather) (s : {s : scene | not (in_day s.at w.given_at)}) : {u : unit | Scene_spec.value_of (with_weather c (put_in i w c.weathers)) trees s === Scene_spec.value_of c trees s} =
  let d = with_weather c (put_in i w c.weathers) in with_weather_def c (put_in i w c.weathers); Scene_spec.value_of_def d trees s; Scene_spec.value_of_def c trees s; Scene_spec.pixel_of_def c s; Scene_spec.pixel_of_def d s;
  layer_far s.at 0Z i w c.weathers []; Scene_spec.corners_def c s.at; Scene_spec.corners_def d s.at; layers_far s.at i w c.weathers 0Z (c.side * c.side) (Scene_spec.starts 17Z)
let rec (values_far @ total) (c : chain) (trees : tree list) (i : t) (w : weather) (l : {l : scene list | far w l}) : {u : unit | Means_spec.all_valued (with_weather c (put_in i w c.weathers)) trees l === Means_spec.all_valued c trees l} =
  far_def w l; Means_spec.all_valued_def c trees l; Means_spec.all_valued_def (with_weather c (put_in i w c.weathers)) trees l; match l with [] -> () | s :: r -> value_far c trees i w s; values_far c trees i w r
let rec (figures_far @ total) (c : chain) (l : weather list) (n : t) (v : Means_spec.valued list) (days : t option list) : {u : unit | Means_spec.figures (with_weather c l) n v days === Means_spec.figures c n v days} =
  with_weather_def c l; Means_spec.figures_def c n v days; Means_spec.figures_def (with_weather c l) n v days; match days with Some _ :: Some _ :: r -> figures_far c l n v r | _ -> ()
(* So with it or without it the answer is the same, when neither question is refused. *)
let (far_weather @ total) (c : chain) (i : t) (w : {w : weather | far w c.scenes}) :
    {u : unit | let d = with_weather c (put_in i w c.weathers) in let trees = Sheet_spec.trees_of c.stored in Means_spec.refusal c trees <> 0Z || Means_spec.refusal d trees <> 0Z || Question_spec.answer d === Question_spec.answer c} =
  let l = put_in i w c.weathers in let d = with_weather c l in let trees = Sheet_spec.trees_of c.stored in with_weather_def c l; Question_spec.answer_def c; Question_spec.answer_def d; Question_spec.window_line_def c; Question_spec.window_line_def d; values_far c trees i w c.scenes;
  match Window_spec.windows_reply (Question_spec.window_line c) with _ :: _ :: days -> figures_far c l (many trees) (Means_spec.all_valued c trees c.scenes) days | _ -> ()

(* {1 A cell without a number}  Where [short] = none gives a value, [leave] gives the same. *)

let[@def] leaving (c : chain) : chain = { c with leave = true }
let (four_left @ total) (w : weights) (h : held_four) : {u : unit | match between_four false w h with None -> true | Some f -> between_four true w h === Some f} = between_four_def false w h; between_four_def true w h
let rec (quantities_left @ total) (w : weights) (day : held_four list) : {u : unit | match quantities_at false w day with None -> true | Some l -> quantities_at true w day === Some l} =
  quantities_at_def false w day; quantities_at_def true w day; match day with [] -> () | h :: r -> four_left w h; quantities_left w r
let (leave_same @ total) (c : {c : chain | not c.leave}) (trees : tree list) (s : scene) : {u : unit | match Scene_spec.value_of c trees s with None -> true | Some v -> Scene_spec.value_of (leaving c) trees s === Some v} =
  let d = leaving c in leaving_def c; Scene_spec.value_of_def c trees s; Scene_spec.value_of_def d trees s; Scene_spec.pixel_of_def c s; Scene_spec.pixel_of_def d s; Scene_spec.corners_def c s.at; Scene_spec.corners_def d s.at;
  quantities_left (weights_of (Scene_spec.square ()) c.to_right c.upward) (Scene_spec.corners c s.at)

(* {1 Between the leaves} *)

let[@def] rec leaves_within (low : t) (high : t) (l : node list) : bool = match l with [] -> true | v :: r -> leaves_within low high r && (match v with Leaf n -> low <= n && n <= high | Split _ -> true)
let[@def] rec trees_within (low : t) (high : t) (l : tree list) : bool = match l with [] -> true | v :: r -> trees_within low high r && leaves_within low high v.nodes
let rec (leaf_within @ total) (low : t) (high : t) (l : {l : node list | leaves_within low high l}) (e : {e : t | is_leaf (node_at l e)}) : {u : unit | low <= number_of (node_at l e) && number_of (node_at l e) <= high} =
  leaves_within_def low high l; node_at_def l e; is_leaf_def (node_at l e); number_of_def (node_at l e); match l with [] -> () | _ :: r -> if e <= 0Z then () else leaf_within low high r (e - 1Z)
let rec (sum_within @ total) (q : question) (p : {p : pixel | is_pixel q p}) (f : {f : feature_value list | features_of q p === Some f}) (low : t) (high : t) (l : {l : tree list | trees_within low high l && Range_spec.trees_in l}) :
    {u : unit | low * many l <= trees_sum q p l && trees_sum q p l <= high * many l} =
  trees_within_def low high l; Range_spec.trees_in_def l; trees_sum_def q p l; many_none l;
  match l with
  | [] -> ()
  | v :: r -> let n = many v.nodes in many_step v r; Range_spec.in__def 1Z n 100_000Z; Side_laws.is_tree_def v.nodes; Range_laws.amount_is v.nodes; Named_laws.named_is n v.nodes; let e = tree_is q p f v.nodes in leaf_within low high v.nodes e; sum_within q p f low high r
let (value_within @ total) (c : {c : chain | Scene_laws.is_well c}) (low : t) (high : t) (trees : {l : tree list | Range_spec.trees_in l && trees_within low high l}) (s : {s : scene | Feature_laws.is_stored (seen_at c s)}) :
    {u : unit | match Scene_spec.value_of c trees s with None -> true | Some v -> low * many trees <= v && v <= high * many trees} =
  let q = Scene_laws.full c s in let p = seen_at c s in Scene_laws.value_is c trees s; Scene_spec.value_of_def c trees s; Scene_spec.pixel_of_def c s; seen_at_def c s; Scene_laws.is_well_def c; Scene_laws.full_part c s 0Z false false; Scene_laws.full_def c s; Scene_spec.square_def ();
  is_inside_def q p; Scene_laws.full_day c s; Feature_laws.features_of_def q p;
  match bands_of p with
  | None -> ()
  | Some v -> (match quantities_at c.leave (weights_of (Scene_spec.square ()) c.to_right c.upward) (Scene_spec.corners c s.at) with None -> () | Some l -> is_pixel_def q p; Scene_laws.trees_are c s trees; sum_within q p (nine v l) low high trees)
let (one_more @ total) (m : t) (h : t) (n : t) : {u : unit | h * n * (m + 1Z) = h * n * m + h * n} = ()
let rec (found_within @ total) (c : {c : chain | Scene_laws.is_well c}) (low : t) (high : t) (trees : {l : tree list | Range_spec.trees_in l && trees_within low high l}) (w : Window_spec.window) (l : {l : scene list | Range_spec.scenes_in (Means_spec.pixels_of c l)}) :
    {u : unit | let f = Means_spec.found_in w (Means_spec.all_valued c trees l) in 0Z <= f.with_value && low * many trees * f.with_value <= f.adds && f.adds <= high * many trees * f.with_value} =
  Means_spec.all_valued_def c trees l; Means_spec.found_in_def w (Means_spec.all_valued c trees l); Means_spec.pixels_of_def c l; Range_spec.scenes_in_def (Means_spec.pixels_of c l);
  match l with
  | [] -> ()
  | s :: r -> Means_laws.scene_is c s; Feature_laws.is_stored_def (seen_at c s); value_within c low high trees s; found_within c low high trees w r;
    let f = Means_spec.found_in w (Means_spec.all_valued c trees r) in one_more f.with_value low (many trees); one_more f.with_value high (many trees)
let (product_up @ total) (p : {p : t | 0Z <= p}) (q : {q : t | 0Z <= q}) : {u : unit | 0Z <= p * q} = ()
let (nearest_order @ total) (p : t) (q : {q : t | 0Z < q}) (r : {r : t | Plain.is_nearest p q r}) (x : t) (y : {y : t | 0Z < y && p * y <= x * q}) (s : {s : t | Plain.is_nearest x y s}) : {u : unit | r <= s} =
  Plain.is_nearest_def p q r; Plain.is_nearest_def x y s;
  if s < r then begin
    let a = 2Z * p + q - 2Z * (r * q) in let b = 2Z * (s * y) - 2Z * x + y in up_product b q; product_up a y; product_up (r - s - 1Z) (q * y);
    let _ : {u : unit | a * y = 2Z * (p * y) + q * y - 2Z * (r * (q * y))} = () in let _ : {u : unit | b * q = 2Z * (s * (q * y)) - 2Z * (x * q) + q * y} = () in let _ : {u : unit | (r - s - 1Z) * (q * y) = r * (q * y) - s * (q * y) - q * y} = () in () end else ()
let (times_over @ total) (n : {n : t | 0Z <= n}) (s : t) (h : {h : t | s <= h * n}) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | s * a * b <= h * a * (n * b)} =
  product_up (h * n - s) a; product_up ((h * n - s) * a) b; let _ : {u : unit | (h * n - s) * a * b = h * a * (n * b) - s * a * b} = () in ()
let (times_under @ total) (n : {n : t | 0Z <= n}) (s : t) (h : {h : t | h * n <= s}) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | h * a * (n * b) <= s * a * b} =
  product_up (s - h * n) a; product_up ((s - h * n) * a) b; let _ : {u : unit | (s - h * n) * a * b = s * a * b - h * a * (n * b)} = () in ()
(* The answer has four values for each window, and the first is its figure. It lies between the lowest and the highest leaf, each scaled and rounded as the figure is. *)
let (within_leaves @ total) (c : chain) (trees : {trees : tree list | Means_laws.is_good c trees}) (from : t) (behind : t) (later : t option list) (low : t) (high : {h : t | trees_within low h trees})
    (least : {r : t | Plain.is_nearest (low * c.scale.a) c.scale.b r}) (most : {r : t | Plain.is_nearest (high * c.scale.a) c.scale.b r}) : 
    {u : unit | match Means_spec.figures c (many trees) (Means_spec.all_valued c trees c.scenes) (Some from :: Some behind :: later) with Some n :: _ -> least <= n && n <= most | None :: _ -> true | [] -> false} =
  let w = { Window_spec.from; behind } in Means_laws.is_good_def c trees; Means_spec.figures_def c (many trees) (Means_spec.all_valued c trees c.scenes) (Some from :: Some behind :: later); found_within c low high trees w c.scenes; let f = Means_spec.found_in w (Means_spec.all_valued c trees c.scenes) in Means_spec.why_of_def f;
  if 1Z <= f.with_value then begin
    let m = f.with_value * many trees in Means_laws.denominator f.with_value (many trees) c.scale.b; up_product f.with_value (many trees); up_product m c.scale.b; let s = f.adds in let a = c.scale.a in let b = c.scale.b in
    let _ : {u : unit | low * many trees * f.with_value = low * m && high * many trees * f.with_value = high * m} = () in
    times_over m s high a b; times_under m s low a b; Place_laws.nearest_is (s * a) (m * b); let n = Cell_spec.nearest (s * a) (m * b) in nearest_order (s * a) (m * b) n (high * a) b most; nearest_order (low * a) b least (s * a) (m * b) n end
  else ()

(* {1 One scene with a value} *)

let[@def] rec scene_at (i : t) (l : scene list) : scene option = match l with [] -> None | s :: r -> if i <= 0Z then Some s else scene_at (i - 1Z) r
let rec (none_adds @ total) (c : chain) (trees : tree list) (w : Window_spec.window) (l : scene list) : {u : unit | let f = Means_spec.found_in w (Means_spec.all_valued c trees l) in 0Z <= f.with_value && f.with_value <= f.number && (f.with_value <> 0Z || f.adds = 0Z)} =
  Means_spec.all_valued_def c trees l; Means_spec.found_in_def w (Means_spec.all_valued c trees l); match l with [] -> () | _ :: r -> none_adds c trees w r
let rec (some_here @ total) (c : chain) (trees : tree list) (w : Window_spec.window) (l : scene list) (i : t) (s : {s : scene | scene_at i l === Some s && Window_spec.is_in 0Z w s.at && not (Scene_spec.value_of c trees s === None)}) :
    {u : unit | 1Z <= (Means_spec.found_in w (Means_spec.all_valued c trees l)).with_value} =
  scene_at_def i l; Means_spec.all_valued_def c trees l; Means_spec.found_in_def w (Means_spec.all_valued c trees l); match l with [] -> () | _ :: r -> none_adds c trees w r; if i <= 0Z then () else some_here c trees w r (i - 1Z) s
let rec (one_adds @ total) (c : chain) (trees : tree list) (w : Window_spec.window) (l : {l : scene list | (Means_spec.found_in w (Means_spec.all_valued c trees l)).with_value = 1Z}) (i : t) (s : {s : scene | scene_at i l === Some s && Window_spec.is_in 0Z w s.at})
    (v : {v : t | Scene_spec.value_of c trees s === Some v}) : {u : unit | (Means_spec.found_in w (Means_spec.all_valued c trees l)).adds = v} =
  scene_at_def i l; Means_spec.all_valued_def c trees l; Means_spec.found_in_def w (Means_spec.all_valued c trees l);
  match l with
  | [] -> ()
  | x :: r -> none_adds c trees w r; if i <= 0Z then () else begin some_here c trees w r (i - 1Z) s; one_adds c trees w r (i - 1Z) s v end
(* With one number in each corner, and one scene of the window with a value, the figure is the number that native/stored_forest gives to a pixel with the numbers of this scene. *)
let (one_scene @ total) (c : {c : chain | Scene_laws.is_well c && c.side = 1Z}) (trees : tree list) (from : t) (behind : t) (later : t option list) (i : t)
    (s : {s : scene | scene_at i c.scenes === Some s && Window_spec.is_in 0Z { Window_spec.from; behind } s.at && not (Scene_spec.value_of c trees s === None) && (Means_spec.found_in { Window_spec.from; behind } (Means_spec.all_valued c trees c.scenes)).with_value = 1Z}) :
    {u : unit | match Means_spec.figures c (many trees) (Means_spec.all_valued c trees c.scenes) (Some from :: Some behind :: later), figures (Chain_laws.alone c trees s) with n :: _, m :: _ -> n === m | _ -> false} =
  let w = { Window_spec.from; behind } in Chain_laws.scene_alone c trees s; Means_spec.figures_def c (many trees) (Means_spec.all_valued c trees c.scenes) (Some from :: Some behind :: later); let f = Means_spec.found_in w (Means_spec.all_valued c trees c.scenes) in Means_spec.why_of_def f; none_adds c trees w c.scenes;
  match Scene_spec.value_of c trees s with None -> () | Some v -> one_adds c trees w c.scenes i s v
