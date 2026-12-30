(* Two laws about the whole: with one number in each corner a scene has the value of a pixel in native/stored_forest, and a text that is no tree is refused. *)
open Bigint
open Word_spec
open Asked_spec
open Forest_spec
open Chain_spec
open Reading_laws
open Plain_forest
open Weather_laws
open Plain_scene
open Corner_laws

(* {1 One number in each corner} *)

(* The question of native/stored_forest for scene [s]: its weather images are those here, each with its first layer, and there is one zone with the trees. *)
let[@def] rec first_layers (l : weather list) : image list = match l with [] -> [] | w :: r -> { taken = w.given_at; quantities = layer_said 0Z w.layers } :: first_layers r
let[@def] alone (c : chain) (trees : tree list) (s : scene) : question =
  { leave = c.leave; scale = c.scale; time = s.at; place = { left = 0Z; right = 1_000_000_000Z; below = 0Z; above = 1_000_000_000Z }; zones = [ 1Z ]; images = first_layers c.weathers; forests = [ { zone = 1Z; trees } ]; pixels = [ seen_at c s ] }
let rec (first_is @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : {l : weather list | weathers_even 1Z l}) :
    {u : unit | let m = first_layers l in let n = images_told time k is_right is_upper 1Z l in images_even m && has_day time m === Scene_spec.has_images time l
      && unders n = 1Z && excess 0Z n = total_in time k is_right is_upper m && members_known n = known_in time k is_right is_upper m && 0Z <= members_known n} =
  let m = first_layers l in let n = images_told time k is_right is_upper 1Z l in weathers_even_def 1Z l; first_layers_def l; images_even_def m; has_day_def time m; Scene_spec.has_images_def time l; images_told_def time k is_right is_upper 1Z l;
  unders_def n; excess_def 0Z n; members_known_def n; total_in_def time k is_right is_upper m; known_in_def time k is_right is_upper m;
  match l with
  | [] -> ()
  | w :: r -> first_is time k is_right is_upper r; layer_is 0Z w.layers; scene_day time w; day_is time { taken = w.given_at; quantities = layer_said 0Z w.layers };
    image_known_def k is_right is_upper w 0Z 1Z; image_known_def k is_right is_upper w 1Z 1Z; image_adds_def k is_right is_upper w 0Z 1Z; image_adds_def k is_right is_upper w 1Z 1Z;
    number_there_def 0Z k is_right is_upper w; number_adds_def 0Z k is_right is_upper w; number_said_def 0Z k is_right is_upper w
let (alone_part @ total) (c : {c : chain | Scene_laws.is_well c && c.side = 1Z}) (trees : tree list) (s : scene) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) :
    {u : unit | let q = alone c trees s in let a = cell_held is_right is_upper (held_at k (day_of q)) in let b = cell_held is_right is_upper (held_at k (Scene_spec.corners c s.at)) in is_even q && a.count = b.count && (a.count = 0Z || a.total = b.total) && 0Z <= a.count} =
  let q = alone c trees s in Scene_laws.is_well_def c; alone_def c trees s; is_even_def q; first_is s.at k is_right is_upper c.weathers; day_of_is q k is_right is_upper; corner_is c s.at k is_right is_upper; corner_def c s.at k is_right is_upper
(* A cell without a number counts for nothing, whatever stands in its sum. *)
let[@def] alike (a : held) (b : held) : bool = a.count = b.count && (a.count = 0Z || a.total = b.total)
let (cell_alike @ total) (y : line) (w : t) (a : held) (b : {b : held | alike a b}) : {u : unit | with_cell y w a === with_cell y w b} = alike_def a b; with_cell_def y w a; with_cell_def y w b
let (four_alike @ total) (leave : bool) (w : weights) (a : held_four) (b : {b : held_four | alike a.h1 b.h1 && alike a.h2 b.h2 && alike a.h3 b.h3 && alike a.h4 b.h4}) : {u : unit | between_four leave w a === between_four leave w b} =
  between_four_def leave w a; between_four_def leave w b; let y = { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } in cell_alike y w.w1 a.h1 b.h1; let y = with_cell y w.w1 a.h1 in cell_alike y w.w2 a.h2 b.h2; let y = with_cell y w.w2 a.h2 in cell_alike y w.w3 a.h3 b.h3;
  let y = with_cell y w.w3 a.h3 in cell_alike y w.w4 a.h4 b.h4
let rec (quantities_alike @ total) (c : {c : chain | Scene_laws.is_well c && c.side = 1Z}) (trees : tree list) (s : scene) (w : weights) (k : {k : t | 0Z <= k && k <= 17Z}) :
    {u : unit | quantities_at c.leave w (held_from k (day_of (alone c trees s))) === quantities_at c.leave w (held_from k (Scene_spec.corners c s.at))} =
  let a = day_of (alone c trees s) in let b = Scene_spec.corners c s.at in alone_part c trees s 0Z false false; day_of_is (alone c trees s) 0Z false false; Scene_laws.is_well_def c; corner_is c s.at 0Z false false; held_on a k; held_on b k;
  quantities_at_def c.leave w (held_from k a); quantities_at_def c.leave w (held_from k b);
  if k = 17Z then ()
  else begin
    let x = held_at k a in let y = held_at k b in alone_part c trees s k false false; alone_part c trees s k true false; alone_part c trees s k false true; alone_part c trees s k true true;
    cell_held_def false false x; cell_held_def true false x; cell_held_def false true x; cell_held_def true true x; cell_held_def false false y; cell_held_def true false y; cell_held_def false true y; cell_held_def true true y;
    alike_def x.h1 y.h1; alike_def x.h2 y.h2; alike_def x.h3 y.h3; alike_def x.h4 y.h4; four_alike c.leave w x y; quantities_alike c trees s w (k + 1Z) end
[@@decreases 17Z - k]
(* The figures of native/stored_forest for this question are a number, its reason and the zone. The number is that of the value here, scaled, and there is one exactly when there is a value here. *)
let (scene_alone @ total) (c : {c : chain | Scene_laws.is_well c && c.side = 1Z}) (trees : tree list) (s : scene) :
    {u : unit | match figures (alone c trees s) with
      | [ n; Some why; zone ] -> zone === Some 1Z && (match Scene_spec.value_of c trees s with Some v -> why = 0Z && n === Some (Cell_spec.nearest (v * c.scale.a) (many trees * c.scale.b)) | None -> (why = 3Z || why = 4Z || why = 5Z) && n === None)
      | _ -> false} =
  let q = alone c trees s in let p = seen_at c s in alone_def c trees s; figures_def q; trees_for_def 1Z q.forests; let day = day_of q in day_of_def q; let some = has_day q.time q.images in over_pixels_def q day some trees 1Z [ p ] [];
  let a = pixel_told q day some trees p in let f : t option list = [ Some 1Z; Some a.why; a.number ] in let f1 : t option list = [ Some a.why; a.number ] in let f2 : t option list = [ a.number ] in let b1 : t option list = [ Some 1Z ] in let b2 = Some a.why :: b1 in
  over_pixels_def q day some trees 1Z [] f; onto_def f []; onto_def f1 b1; onto_def f2 b2; onto_def [] (a.number :: b2);
  pixel_told_def q day some trees p; without_def 3Z; without_def 4Z; without_def 5Z; Scene_spec.value_of_def c trees s; Means_laws.scene_is c s; Scene_laws.is_well_def c; first_is s.at 0Z false false c.weathers; Scene_spec.square_def (); seen_at_def c s;
  quantities_alike c trees s (weights_of q.place p.x p.y) 0Z; held_from_def 0Z day; held_from_def 0Z (Scene_spec.corners c s.at)

(* {1 Texts that are no tree} *)

let[@def] is_unread (g : Sheet_spec.given) : bool = match g with Sheet_spec.Listed _ -> false | Sheet_spec.Stored w -> (match Stored_spec.nodes_said w with Some _ -> false | None -> true)
let[@def] rec some_unread (l : Sheet_spec.given list) : bool = match l with [] -> false | g :: r -> is_unread g || some_unread r
let rec (unread_is_bad @ total) (l : {l : Sheet_spec.given list | some_unread l}) : {u : unit | Plain_range.bad_trees (Sheet_spec.trees_of l)} =
  some_unread_def l; Sheet_spec.trees_of_def l; Plain_range.bad_trees_def (Sheet_spec.trees_of l);
  match l with
  | [] -> ()
  | g :: r -> is_unread_def g; Sheet_spec.tree_of_def g; Plain_range.bad_tree_def (Sheet_spec.tree_of g); Plain_range.amount_of_def ([] : node list); Plain_range.off_def 1Z 0Z 100_000Z; if is_unread g then () else unread_is_bad r
(* So a question with such a text is never given a figure. *)
let (unread_refused @ total) (c : {c : chain | some_unread c.stored}) : {u : unit | Means_spec.refusal c (Sheet_spec.trees_of c.stored) <> 0Z} =
  let l = Sheet_spec.trees_of c.stored in unread_is_bad c.stored; Plain_month.odd_trees_def l; Means_laws.trees_fine l; Means_spec.refusal_def c l
