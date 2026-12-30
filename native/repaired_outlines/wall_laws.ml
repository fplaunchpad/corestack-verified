(* The walls of one row keep their order from its base to its top: between the two no wall touches the next, and at both none is past it. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws
open Border_spec
open Count_laws
open Spot_laws
open Meet_laws

(* {1 Two walls} *)

(* How far [e] is east of [f] at a height, times what is below the lines. *)
let[@def] gap (e : side) (f : side) (y : item) : t = place e y * f.rise - place f y * e.rise
(* What two heights are apart, times what is below their lines. *)
let[@def transparent] rises (a : item) (b : item) : t = b.above * a.below - a.above * b.below
let (gap_said @ total) (e : side) (f : side) (y : item) : {u : unit | gap e f y = y.above * turn_between e f - (f.cut * e.rise - e.cut * f.rise) * y.below} = gap_def e f y; place_def e y; place_def f y; turn_between_def e f
let (times_both @ total) (t_ : t) (p : t) (q : {q : t | p = q}) : {u : unit | t_ * p = t_ * q} = ()
let (spread_out @ total) (t_ : t) (a : t) (i : t) (b : t) (j : t) : {u : unit | t_ * (a * i + b * j) = (a * t_) * i + (b * t_) * j} = ()
let (less_out @ total) (p : t) (q : t) (k : t) : {u : unit | (p - q) * k = p * k - q * k} = ()
let (moved_out @ total) (t_ : t) (p : t) (k : t) : {u : unit | (p * t_) * k = t_ * (p * k)} = ()
let (blended @ total) (turn : t) (v : t) (a : item) (i : t) (b : item) (j : t) (h : item) (k : {k : t | h.above * k = a.above * i + b.above * j && h.below * k = a.below * i + b.below * j}) :
    {u : unit | (h.above * turn - v * h.below) * k = (a.above * turn - v * a.below) * i + (b.above * turn - v * b.below) * j} =
  times_both turn (h.above * k) (a.above * i + b.above * j); times_both v (h.below * k) (a.below * i + b.below * j); spread_out turn a.above i b.above j; spread_out v a.below i b.below j;
  less_out (h.above * turn) (v * h.below) k; less_out (a.above * turn) (v * a.below) i; less_out (b.above * turn) (v * b.below) j; moved_out turn h.above k; moved_out v h.below k
let (named @ total) (g : t) (x : {x : t | g = x}) (g1 : t) (x1 : {x : t | g1 = x}) (g2 : t) (x2 : {x : t | g2 = x}) (i : t) (j : t) (k : {k : t | x * k = x1 * i + x2 * j}) : {u : unit | g * k = g1 * i + g2 * j} = ()
(* A height between two others is made of both: the numbers of [h] by those of [a] and [b]. *)
let (blended_above @ total) (ha : t) (hb : t) (aa : t) (ab : t) (ba : t) (bb : t) : {u : unit | ha * (ba * ab - aa * bb) = aa * (ba * hb - ha * bb) + ba * (ha * ab - aa * hb)} = ()
let (blended_below @ total) (ha : t) (hb : t) (aa : t) (ab : t) (ba : t) (bb : t) : {u : unit | hb * (ba * ab - aa * bb) = ab * (ba * hb - ha * bb) + bb * (ha * ab - aa * hb)} = ()
let (gap_between @ total) (e : side) (f : side) (a : item) (b : item) (h : item) : {u : unit | gap e f h * rises a b = gap e f a * rises h b + gap e f b * rises a h} =
  gap_said e f a; gap_said e f b; gap_said e f h; blended_above h.above h.below a.above a.below b.above b.below; blended_below h.above h.below a.above a.below b.above b.below;
  let turn = turn_between e f in let v = f.cut * e.rise - e.cut * f.rise in
  blended turn v a (rises h b) b (rises a h) h (rises a b);
  named (gap e f h) (h.above * turn - v * h.below) (gap e f a) (a.above * turn - v * a.below) (gap e f b) (b.above * turn - v * b.below) (rises h b) (rises a h) (rises a b)
(* When the lines do not cross between [a] and [b], [e] is not west of [f] at the one and east of it at the other. *)
let (no_change @ total) (e : side) (f : side) (a : item) (b : {b : item | good_slab a b && not (cross_between e f a b)}) :
    {u : unit | not (gap e f a < 0Z && 0Z < gap e f b) && not (gap e f b < 0Z && 0Z < gap e f a) && gap e f b * a.below - gap e f a * b.below = turn_between e f * rises a b} =
  let turn = turn_between e f in let v = f.cut * e.rise - e.cut * f.rise in cross_between_def e f a b; strictly_between_def v turn a b; gap_said e f a; gap_said e f b;
  let _ : {u : unit | gap e f b * a.below - gap e f a * b.below = turn * rises a b} = () in
  product (gap e f b) a.below; product (gap e f a) b.below; product turn (rises a b);
  let _ : {u : unit | (0Z - v) * a.below = 0Z - v * a.below && (0Z - v) * b.below = 0Z - v * b.below && a.above * (0Z - turn) = 0Z - a.above * turn && b.above * (0Z - turn) = 0Z - b.above * turn} = () in ()
(* So when it is east of it somewhere between, it is not west of it at either. *)
let (never_past @ total) (e : side) (f : side) (a : item) (b : {b : item | good_slab a b && not (cross_between e f a b)}) (m : {m : item | 0Z < rises a m && 0Z < rises m b && 0Z < gap e f m}) : {u : unit | 0Z <= gap e f a && 0Z <= gap e f b && (0Z < gap e f a || 0Z < gap e f b)} =
  gap_between e f a b m; no_change e f a b; product (gap e f m) (rises a b); product (gap e f a) (rises m b); product (gap e f b) (rises a m)
(* And when both are at one place somewhere between, they are in one line. *)
let (meets_never @ total) (e : side) (f : side) (a : item) (b : {b : item | good_slab a b && not (cross_between e f a b)}) (m : {m : item | 0Z < rises a m && 0Z < rises m b && gap e f m = 0Z}) : {u : unit | one_line e f} =
  gap_between e f a b m; no_change e f a b; product (gap e f a) (rises m b); product (gap e f b) (rises a m); product (turn_between e f) (rises a b);
  let _ : {u : unit | gap e f a = 0Z && gap e f b = 0Z} = () in
  gap_said e f a; turn_between_def e f; one_line_def e f; product (f.cut * e.rise - e.cut * f.rise) a.below

(* [f] is west of [e] at the middle of the row, and their lines do not cross within it. *)
let[@def] mid (a : item) (b : item) : item = height (mid_above a b) (mid_below a b)
let[@def] clear_west (e : side) (f : side) (a : item) (b : item) : bool = is_west f e (mid a b) && not (cross_between e f a b)
let (mid_between @ total) (a : item) (b : {b : item | good_slab a b}) : {u : unit | 0Z < rises a (mid a b) && 0Z < rises (mid a b) b && 0Z < (mid a b).below} = mid_def a b; mid_right a b; height_def (mid_above a b) (mid_below a b)
let (stays_west @ total) (e : side) (f : side) (a : item) (b : {b : item | good_slab a b && clear_west e f a b}) (h : {h : item | 0Z <= rises a h && 0Z <= rises h b}) :
    {u : unit | not (is_west e f h) && (rises a h = 0Z || rises h b = 0Z || is_west f e h)} =
  clear_west_def e f a b; mid_between a b; let m = mid a b in is_west_def f e m; is_west_def e f h; is_west_def f e h; gap_def e f m; gap_def e f h; never_past e f a b m; gap_between e f a b h;
  product (gap e f a) (rises h b); product (gap e f b) (rises a h); product (gap e f h) (rises a b)

(* {1 All walls of a row} *)

let[@def] rec all_clear (e : side) (l : wall list) (a : item) (b : item) : bool = match l with [] -> true | v :: rest -> clear_west e v.along a b && all_clear e rest a b
let[@def] rec good_walls (now : bool) (l : wall list) (a : item) (b : item) : bool =
  match l with [] -> not now | v :: rest -> 0Z < v.along.rise && differ v.north now && all_clear v.along rest a b && good_walls v.north rest a b
let[@def] at_heights (a : item) (b : item) (h : item) : bool = 0Z <= rises a h && 0Z <= rises h b
let rec (walls_fine @ total) (now : bool) (last : side option) (l : wall list) (a : item) (b : {b : item | good_slab a b && good_walls now l a b && (match last with None -> true | Some e -> 0Z < e.rise && all_clear e l a b)}) (h : {h : item | at_heights a b h}) : {u : unit | fine h now last l} =
  good_walls_def now l a b; fine_def h now last l; at_heights_def a b h;
  match l with [] -> () | v :: rest -> not_east_at_def h last v.along; (match last with None -> () | Some e -> all_clear_def e l a b; stays_west e v.along a b h); walls_fine v.north (Some v.along) rest a b h

(* Strictly between the two heights a point is on one wall at most. *)
let[@def] in_row (a : item) (b : item) (w : height_spot) : bool = beneath a w && not (beneath b w) && not (level b w)
let[@def transparent] height_at (w : height_spot) : item = height w.y_ w.n_
let (in_row_is @ total) (a : item) (b : item) (w : height_spot) : {u : unit | let h = height_at w in level h w && h.below = w.n_ && (in_row a b w === (0Z < rises a h && 0Z < rises h b)) && (level a w === (rises a h = 0Z)) && (level b w === (rises h b = 0Z)) && (beneath a w === (0Z < rises a h)) && (beneath b w === (rises h b < 0Z))} =
  let h = height_at w in height_def w.y_ w.n_; in_row_def a b w; beneath_def a w; beneath_def b w; level_def a w; level_def b w; level_def h w
let rec (none_beside @ total) (e : {e : side | 0Z < e.rise}) (l : wall list) (now : bool) (a : item) (b : {b : item | good_slab a b && good_walls now l a b && all_clear e l a b}) (w : {w : height_spot | in_row a b w && not (west_of_side e w)}) : {u : unit | through w l = 0Z} =
  through_def w l; good_walls_def now l a b; all_clear_def e l a b;
  match l with [] -> () | v :: rest -> let h = height_at w in in_row_is a b w; stays_west e v.along a b h; west_told v.along e h w; on_line_of_def v.along w; none_beside e rest v.north a b w
let rec (one_wall @ total) (l : wall list) (now : bool) (a : item) (b : {b : item | good_slab a b && good_walls now l a b}) (w : {w : height_spot | in_row a b w}) : {u : unit | 0Z <= through w l && through w l <= 1Z} =
  through_def w l; good_walls_def now l a b;
  match l with [] -> () | v :: rest -> on_line_of_def v.along w; if on_line_of v.along w then none_beside v.along rest v.north a b w else one_wall rest v.north a b w

(* And at any height of the row it is on one wall at most in a given direction. *)
let rec (none_in_line @ total) (e : {e : side | 0Z < e.rise}) (l : wall list) (now : bool) (a : item) (b : {b : item | good_slab a b && good_walls now l a b && all_clear e l a b}) (dx : t) (dy : {d : t | along_way e dx d}) (w : {w : height_spot | on_line_of e w}) : {u : unit | through_so w dx dy l = 0Z} =
  through_so_def w dx dy l; good_walls_def now l a b; all_clear_def e l a b;
  match l with [] -> () | v :: rest ->
    none_in_line e rest v.north a b dx dy w;
    if on_line_of v.along w && along_way v.along dx dy then begin
      one_way e v.along w dx dy; clear_west_def e v.along a b; let m = mid a b in gap_said e v.along m; gap_def e v.along m; is_west_def v.along e m; one_line_def e v.along; turn_between_def e v.along end else ()
let rec (one_in_line @ total) (l : wall list) (now : bool) (a : item) (b : {b : item | good_slab a b && good_walls now l a b}) (dx : t) (dy : t) (w : height_spot) : {u : unit | through_so w dx dy l <= 1Z} =
  through_so_def w dx dy l; good_walls_def now l a b;
  match l with [] -> () | v :: rest -> if on_line_of v.along w && along_way v.along dx dy then none_in_line v.along rest v.north a b dx dy w else one_in_line rest v.north a b dx dy w
