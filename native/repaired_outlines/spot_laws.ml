(* How a point at a height lies to two lines whose places at this height are known, and what holds for two sides that are in one line. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws
open Border_spec
open Count_laws

(* How far the line of [e] is to the east of the point, times what is below the lines. *)
let[@def transparent] lead (e : side) (w : height_spot) : t = e.cut * w.n_ + w.y_ * e.lean - w.x_ * e.rise
let (place_led @ total) (e : side) (y : item) (w : {w : height_spot | level y w}) : {u : unit | w.n_ * place e y = y.below * lead e w + y.below * (w.x_ * e.rise)} =
  place_def e y; level_def y w;
  let _ : {u : unit | w.n_ * (e.cut * y.below + y.above * e.lean) = y.below * (e.cut * w.n_) + (y.above * w.n_) * e.lean && (w.y_ * y.below) * e.lean = y.below * (w.y_ * e.lean)} = () in ()
let (west_led @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise}) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) : {u : unit | is_west e f y === (lead e w * f.rise < lead f w * e.rise)} =
  place_led e y w; place_led f y w; is_west_def e f y; let n = w.n_ in let b = y.below in let x = w.x_ in let p = place e y in let q = place f y in let c = lead e w in let d = lead f w in
  scaled n (p * f.rise) (q * e.rise); scaled b (c * f.rise) (d * e.rise);
  let _ : {u : unit | n * (p * f.rise) = (n * p) * f.rise && n * (q * e.rise) = (n * q) * e.rise} = () in
  let _ : {u : unit | (b * c + b * (x * e.rise)) * f.rise = b * (c * f.rise) + b * (x * (e.rise * f.rise)) && (b * d + b * (x * f.rise)) * e.rise = b * (d * e.rise) + b * (x * (e.rise * f.rise))} = () in ()
let (west_told @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise}) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) :
    {u : unit | (not (is_west e f y) || east_of_side e w || west_of_side f w) && (is_west e f y || ((not (west_of_side f w) || west_of_side e w) && (east_of_side f w || not (east_of_side e w))))} =
  west_led e f y w; west_of_side_def e w; west_of_side_def f w; east_of_side_def e w; east_of_side_def f w; product (lead e w) f.rise; product (lead f w) e.rise

(* Two sides in one line. *)
let (same_line @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise && one_line e f}) (w : height_spot) : {u : unit | west_of_side e w === west_of_side f w && east_of_side e w === east_of_side f w} =
  one_line_def e f; west_of_side_def e w; west_of_side_def f w; east_of_side_def e w; east_of_side_def f w; let c = lead e w in let d = lead f w in
  let _ : {u : unit | c * f.rise = (e.cut * f.rise) * w.n_ + w.y_ * (e.lean * f.rise) - w.x_ * (e.rise * f.rise) && d * e.rise = (f.cut * e.rise) * w.n_ + w.y_ * (f.lean * e.rise) - w.x_ * (e.rise * f.rise)} = () in
  product c f.rise; product d e.rise
let (same_way @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise && one_line e f}) (dx : t) (dy : t) : {u : unit | along_way e dx dy === along_way f dx dy} =
  one_line_def e f; along_way_def e dx dy; along_way_def f dx dy; product e.rise (f.lean * dy - f.rise * dx); product f.rise (e.lean * dy - e.rise * dx);
  let _ : {u : unit | f.rise * (e.lean * dy - e.rise * dx) = (e.lean * f.rise) * dy - (e.rise * f.rise) * dx && e.rise * (f.lean * dy - f.rise * dx) = (f.lean * e.rise) * dy - (e.rise * f.rise) * dx} = () in ()
let (same_corner @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise && one_line e f}) (y : item) (w : height_spot) : {u : unit | is_corner e y w === is_corner f y w} = same_line e f w; is_corner_def e y w; is_corner_def f y w; on_line_of_def e w; on_line_of_def f w
(* Two sides with one direction that have a point in common are in one line. *)
let (one_way @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise}) (w : {w : height_spot | on_line_of e w && on_line_of f w}) (dx : t) (dy : {d : t | along_way e dx d && along_way f dx d}) : {u : unit | one_line e f} =
  one_line_def e f; along_way_def e dx dy; along_way_def f dx dy; on_line_of_def e w; on_line_of_def f w; west_of_side_def e w; west_of_side_def f w; east_of_side_def e w; east_of_side_def f w;
  let a = e.lean * f.rise - f.lean * e.rise in
  let _ : {u : unit | dy * a = f.rise * (e.lean * dy) - e.rise * (f.lean * dy) && f.rise * (e.rise * dx) = e.rise * (f.rise * dx)} = () in product dy a;
  let c = e.cut * f.rise - f.cut * e.rise in
  let _ : {u : unit | w.n_ * c = f.rise * (e.cut * w.n_) - e.rise * (f.cut * w.n_)} = () in
  let _ : {u : unit | f.rise * (w.x_ * e.rise - w.y_ * e.lean) = w.x_ * (e.rise * f.rise) - w.y_ * (e.lean * f.rise) && e.rise * (w.x_ * f.rise - w.y_ * f.lean) = w.x_ * (e.rise * f.rise) - w.y_ * (f.lean * e.rise)} = () in product w.n_ c
