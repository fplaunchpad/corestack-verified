(* The denominator of a shared area is above 0, for every two shapes and every unit above 0. So [Zone_area.more] compares the values of two areas, and "more"
   passes on from one area to the next. What the value is, is not said here but in lean/Zone.lean. *)
open Bigint
open Area_spec

let (above_0 @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let (rest_of @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | 0Z <= a mod b && a mod b < b} = ()
let (at_least_1 @ total) (d : t) (g : {g : t | 0Z < g && g <= d}) : {u : unit | 0Z < d / g} = ()

let[@def] good (f : fraction) = 0Z < f.d
let[@def] rec all_good (l : fraction list) = match l with [] -> true | f :: later -> good f && all_good later
let[@def] rec placed (l : place list) = match l with [] -> true | p :: later -> 0Z < p.below && placed later
let[@def] rec all_placed (l : place list list) = match l with [] -> true | p :: later -> placed p && all_placed later
let[@def] rec rising (l : edge list) = match l with [] -> true | e :: later -> 0Z < e.rise && rising later

(* {1 Fractions} *)

let rec (divisor_is @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= divisor a b && (b = 0Z || divisor a b <= b)} =
  divisor_def a b; if 0Z < b then begin rest_of a b; divisor_is b (a mod b); divisor_def b (a mod b) end else ()
[@@decreases let b : t = b in b]
let (zero_good @ total) (_ : unit) : {u : unit | good (zero ())} = zero_def (); good_def (zero ())
let (reduced_good @ total) (f : {f : fraction | good f}) : {u : unit | good (reduced f)} =
  good_def f; reduced_def f; good_def (reduced f); let n = if f.n < 0Z then 0Z - f.n else f.n in divisor_is n f.d; let g = divisor n f.d in if 1Z < g then at_least_1 f.d g else ()
let (plus_good @ total) (a : {a : fraction | good a}) (b : {b : fraction | good b}) : {u : unit | good (plus a b)} = good_def a; good_def b; plus_def a b; good_def (plus a b); above_0 a.d b.d
let rec (by_two_good @ total) (l : {l : fraction list | all_good l}) : {u : unit | all_good (by_two l)} =
  all_good_def l; by_two_def l; all_good_def (by_two l);
  match l with [] -> () | a :: later -> all_good_def later; (match later with [] -> all_good_def [] | b :: rest -> plus_good a b; reduced_good (plus a b); by_two_good rest)
let rec (one_by_one_good @ total) (l : {l : fraction list | all_good l}) : {u : unit | good (one_by_one l)} =
  all_good_def l; one_by_one_def l; match l with [] -> zero_good () | a :: later -> one_by_one_good later; plus_good a (one_by_one later)
let rec (sum_good @ total) (rounds : t) (l : {l : fraction list | all_good l}) : {u : unit | good (sum rounds l)} =
  sum_def rounds l; if 0Z < rounds then begin by_two_good l; sum_good (rounds - 1Z) (by_two l) end else one_by_one_good l
[@@decreases let rounds : t = rounds in if 0Z < rounds then rounds else 0Z]

(* {1 Edges} *)

let (side_rises @ total) (part : t) (a : corner) (b : corner) (rest : {l : edge list | rising l}) : {u : unit | rising (side part a b rest)} =
  side_def part a b rest; upward_def part a b; upward_def part b a; rising_def (side part a b rest)
let rec (sides_rise @ total) (part : t) (first : corner) (a : corner) (later : corner list) (rest : {l : edge list | rising l}) : {u : unit | rising (sides part first a later rest)} =
  sides_def part first a later rest;
  match later with [] -> side_rises part a first rest | b :: more -> sides_rise part first b more rest; side_rises part a b (sides part first b more rest)
let (ring_rises @ total) (part : t) (ring : corner list) (rest : {l : edge list | rising l}) : {u : unit | rising (ring_edges part ring rest)} =
  ring_edges_def part ring rest; match ring with [] -> () | a :: later -> sides_rise part a a later rest
let rec (part_rises @ total) (part : t) (rings : corner list list) (rest : {l : edge list | rising l}) : {u : unit | rising (part_edges part rings rest)} =
  part_edges_def part rings rest; match rings with [] -> () | ring :: later -> part_rises part later rest; ring_rises part ring (part_edges part later rest)
let rec (edges_rise @ total) (part : t) (step : t) (parts : corner list list list) (rest : {l : edge list | rising l}) : {u : unit | rising (edges part step parts rest)} =
  edges_def part step parts rest; match parts with [] -> () | p :: later -> edges_rise (part + step) step later rest; part_rises part p (edges (part + step) step later rest)
let rec (within_rises @ total) (low : t) (high : t) (l : {l : edge list | rising l}) : {u : unit | rising (within low high l)} =
  rising_def l; within_def low high l; rising_def (within low high l); match l with [] -> () | _ :: later -> within_rises low high later

(* {1 Places in order} *)

let rec (merged_placed @ total) (a : {l : place list | placed l}) (b : {l : place list | placed l}) : {u : unit | placed (merged a b)} =
  placed_def a; placed_def b; merged_def a b; placed_def (merged a b); size_def a; size_def b; size_least a; size_least b;
  match a with [] -> () | p :: a_later -> (match b with [] -> () | q :: b_later -> size_least a_later; size_least b_later; if before p q then merged_placed a_later b else merged_placed a b_later)
[@@decreases size a + size b]
let rec (merged_by_two_placed @ total) (l : {l : place list list | all_placed l}) : {u : unit | all_placed (merged_by_two l)} =
  all_placed_def l; merged_by_two_def l; all_placed_def (merged_by_two l);
  match l with [] -> () | a :: later -> all_placed_def later; (match later with [] -> all_placed_def [] | b :: rest -> merged_placed a b; merged_by_two_placed rest)
let rec (all_merged_placed @ total) (l : {l : place list list | all_placed l}) : {u : unit | placed (all_merged l)} =
  all_placed_def l; all_merged_def l; match l with [] -> placed_def [] | a :: later -> all_merged_placed later; merged_placed a (all_merged later)
let rec (merged_in_placed @ total) (rounds : t) (l : {l : place list list | all_placed l}) : {u : unit | placed (merged_in rounds l)} =
  merged_in_def rounds l; if 0Z < rounds then begin merged_by_two_placed l; merged_in_placed (rounds - 1Z) (merged_by_two l) end else all_merged_placed l
[@@decreases let rounds : t = rounds in if 0Z < rounds then rounds else 0Z]
let rec (single_placed @ total) (l : {l : place list | placed l}) : {u : unit | all_placed (single l)} =
  placed_def l; single_def l; all_placed_def (single l); match l with [] -> () | p :: later -> placed_def [p]; placed_def []; single_placed later
let (sorted_placed @ total) (l : {l : place list | placed l}) : {u : unit | placed (sorted l)} = sorted_def l; single_placed l; merged_in_placed 24Z (single l)

(* {1 Heights} *)

let (inner_placed @ total) (low : t) (high : t) (y : t) (rest : {l : place list | placed l}) : {u : unit | placed (inner low high y rest)} = inner_def low high y rest; placed_def (inner low high y rest)
let rec (ends_placed @ total) (low : t) (high : t) (l : edge list) (rest : {l : place list | placed l}) : {u : unit | placed (ends low high l rest)} =
  ends_def low high l rest;
  match l with [] -> () | e :: later -> ends_placed low high later rest; let r = ends low high later rest in inner_placed low high e.high r; inner_placed low high e.low (inner low high e.high r)
let (crossing_placed @ total) (low : t) (high : t) (e : edge) (f : edge) (rest : {l : place list | placed l}) : {u : unit | placed (crossing low high e f rest)} =
  crossing_def low high e f rest; placed_def (crossing low high e f rest)
let rec (crossings_of_placed @ total) (low : t) (high : t) (e : edge) (l : edge list) (rest : {l : place list | placed l}) : {u : unit | placed (crossings_of low high e l rest)} =
  crossings_of_def low high e l rest; match l with [] -> () | f :: later -> crossings_of_placed low high e later rest; crossing_placed low high e f (crossings_of low high e later rest)
let rec (crossings_placed @ total) (low : t) (high : t) (l : edge list) (rest : {l : place list | placed l}) : {u : unit | placed (crossings low high l rest)} =
  crossings_def low high l rest; match l with [] -> () | e :: later -> crossings_placed low high later rest; crossings_of_placed low high e later (crossings low high later rest)

(* {1 Slabs and strips} *)

let rec (at_height_placed @ total) (m : t) (d : t) (l : {l : edge list | rising l}) : {u : unit | placed (at_height m d l)} =
  rising_def l; at_height_def m d l; placed_def (at_height m d l); match l with [] -> () | _ :: later -> at_height_placed m d later
let rec (length_good @ total) (alone : bool) (was : bool) (odd : t list) (l : {l : place list | placed l}) : {u : unit | good (length_inside alone was odd l)} =
  placed_def l; length_inside_def alone was odd l;
  match l with
  | [] -> zero_good ()
  | p :: later ->
    let next = toggled p.of_part odd in let is = inside alone next in length_good alone is next later; let rest = length_inside alone is next later in
    good_def { n = 0Z - p.above; d = p.below }; good_def { n = p.above; d = p.below }; plus_good { n = 0Z - p.above; d = p.below } rest; plus_good { n = p.above; d = p.below } rest
let (slab_good @ total) (alone : bool) (l : {l : edge list | rising l}) (a : {a : place | 0Z < a.below}) (b : {b : place | 0Z < b.below}) : {u : unit | good (slab alone l a b)} =
  slab_def alone l a b; zero_good ();
  let high = b.above * a.below - a.above * b.below in let below = a.below * b.below in above_0 a.below b.below;
  let m = a.above * b.below + b.above * a.below in let d = 2Z * below in
  at_height_placed m d l; sorted_placed (at_height m d l); let s = sorted (at_height m d l) in length_good alone false [] s; let long = length_inside alone false [] s in
  good_def long; above_0 long.d d; above_0 (long.d * d) below; let f = { n = long.n * high; d = long.d * d * below } in good_def f; reduced_good f
let rec (slabs_good @ total) (alone : bool) (l : {l : edge list | rising l}) (a : {a : place | 0Z < a.below}) (heights : {l : place list | placed l}) : {u : unit | all_good (slabs alone l a heights)} =
  placed_def heights; slabs_def alone l a heights; all_good_def (slabs alone l a heights); match heights with [] -> () | b :: later -> slab_good alone l a b; slabs_good alone l b later
let (strip_good @ total) (alone : bool) (l : {l : edge list | rising l}) (low : t) (high : t) : {u : unit | good (strip alone l low high)} =
  strip_def alone l low high; within_rises low high l; let here = within low high l in let last = { above = high; below = 1Z; of_part = 0Z } in placed_def [last]; placed_def [];
  crossings_placed low high here [last]; ends_placed low high here (crossings low high here [last]); let h = ends low high here (crossings low high here [last]) in sorted_placed h;
  let from = { above = low; below = 1Z; of_part = 0Z } in slabs_good alone here from (sorted h); sum_good 24Z (slabs alone here from (sorted h))
let rec (strips_good @ total) (s : surface) (u : t) (alone : bool) (l : {l : edge list | rising l}) (top : t) (j : t) (low : t) : {z : unit | all_good (strips s u alone l top j low)} =
  strips_def s u alone l top j low; all_good_def (strips s u alone l top j low);
  if 0Z < u && low < top then begin
    strip_good alone l low (low + u); let f = strip alone l low (low + u) in good_def f; times_def (cell s j) f; good_def (times (cell s j) f); strips_good s u alone l top (j + 1Z) (low + u) end
  else ()
[@@decreases let low : t = low in let top : t = top in if low < top then top - low else 0Z]
let (measured_good @ total) (s : surface) (u : {u : t | 0Z < u}) (alone : bool) (l : {l : edge list | rising l}) (south : t) (north : t) : {z : unit | good (measured s u alone l south north)} =
  measured_def s u alone l south north; let j = south / u in strips_good s u alone l north j (j * u); let all = strips s u alone l north j (j * u) in sum_good 24Z all;
  let f = sum 24Z all in good_def f; in_cm2_def u f; above_0 u u; above_0 f.d (u * u); let g = { n = 10Z * f.n; d = f.d * (u * u) } in good_def g; reduced_good g
let (shared_good @ total) (s : surface) (u : {u : t | 0Z < u}) (shape : corner list list list) (other : corner list list list) : {z : unit | good (shared s u shape other)} =
  shared_def s u shape other; zero_good ();
  let other = near (shape_box shape Nothing) other in let shape = near (shape_box other Nothing) shape in
  match shape_box shape Nothing with
  | Nothing -> ()
  | Box (_, _, south, north) ->
    (match shape_box other Nothing with
     | Nothing -> ()
     | Box (_, _, south2, north2) ->
       rising_def []; edges_rise (-1Z) (-1Z) other []; edges_rise 0Z 1Z shape (edges (-1Z) (-1Z) other []);
       measured_good s u false (edges 0Z 1Z shape (edges (-1Z) (-1Z) other [])) (most south south2) (least north north2))

(* {1 More and less} *)

let (amount_good @ total) (u : {u : t | 0Z < u}) (v : {v : t | 0Z < v}) (o : corner list list list) (w : t) (s : t) (e : t) (n : t) : {z : unit | good (Zone_area.amount u v o w s e n)} =
  Zone_area.amount_def u v o w s e n; above_0 u v; shared_good Degrees (2Z * (u * v)) (Zone_area.larger_shape (5Z * v) o) (Zone_area.sides_at (200Z * u * w) (200Z * u * s) (200Z * u * e) (200Z * u * n))

let (scaled @ total) (a : t) (b : {b : t | a <= b}) (c : {c : t | 0Z <= c}) : {u : unit | a * c <= b * c} = ()
let (unscaled @ total) (a : t) (b : t) (c : {c : t | 0Z < c && a * c < b * c}) : {u : unit | a < b} = ()
let (strictly @ total) (a : t) (b : {b : t | a < b}) (c : {c : t | 0Z < c}) : {u : unit | a * c < b * c} = ()
(* From a >= b and b > c follows a > c, and from a > b and b >= c too. *)
let (passes_down @ total) (a : {a : fraction | good a}) (b : {b : fraction | good b && not (Zone_area.more b a)}) (c : {c : fraction | good c && Zone_area.more b c}) : {u : unit | Zone_area.more a c} =
  good_def a; good_def b; good_def c; Zone_area.more_def b a; Zone_area.more_def b c; Zone_area.more_def a c;
  scaled (b.n * a.d) (a.n * b.d) c.d; strictly (c.n * b.d) (b.n * c.d) a.d;
  let _ : {u : unit | c.n * a.d * b.d < a.n * c.d * b.d} = () in unscaled (c.n * a.d) (a.n * c.d) b.d
let (passes_up @ total) (a : {a : fraction | good a}) (b : {b : fraction | good b && Zone_area.more a b}) (c : {c : fraction | good c && not (Zone_area.more c b)}) : {u : unit | Zone_area.more a c} =
  good_def a; good_def b; good_def c; Zone_area.more_def a b; Zone_area.more_def c b; Zone_area.more_def a c;
  strictly (b.n * a.d) (a.n * b.d) c.d; scaled (c.n * b.d) (b.n * c.d) a.d;
  let _ : {u : unit | c.n * a.d * b.d < a.n * c.d * b.d} = () in unscaled (c.n * a.d) (a.n * c.d) b.d
