(* The number below the line of an area is above 0, for every outline: so [fit] of areas_spec.ml never puts 0 in the place of an area for that reason. The text is that of
   native/overlaps, and each lemma is for the function of its name there. *)
open Bigint
open Area_spec

let (above_two @ total) (a : t) (b : t) : {u : unit | not (0Z < a && 0Z < b) || 0Z < a * b} = ()
let[@def] rec all_above (l : fraction list) : bool = match l with [] -> true | f :: r -> 0Z < f.d && all_above r
let[@def] rec places_above (l : place list) : bool = match l with [] -> true | p :: r -> 0Z < p.below && places_above r
let[@def] rec lists_above (l : place list list) : bool = match l with [] -> true | p :: r -> places_above p && lists_above r
let[@def] rec edges_above (l : edge list) : bool = match l with [] -> true | e :: r -> 0Z < e.rise && edges_above r

(* {1 Fractions} *)

let rec (divisor_in @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | 0Z < divisor a b && divisor a b <= b} =
  divisor_def a b; let m = a mod b in divisor_def b m; if 0Z < m then divisor_in b m else ()
[@@decreases b]
let (over_in @ total) (d : t) (g : {g : t | 0Z < g && g <= d}) : {u : unit | 0Z < d / g} = ()
let (reduced_above @ total) (f : {f : fraction | 0Z < f.d}) : {u : unit | 0Z < (reduced f).d} =
  reduced_def f; let a = (if f.n < 0Z then 0Z - f.n else f.n) in divisor_in a f.d; over_in f.d (divisor a f.d)
let (plus_above @ total) (a : {f : fraction | 0Z < f.d}) (b : {f : fraction | 0Z < f.d}) : {u : unit | 0Z < (plus a b).d} = plus_def a b; above_two a.d b.d
let rec (by_two_above @ total) (l : {l : fraction list | all_above l}) : {u : unit | all_above (by_two l)} =
  let r = by_two l in by_two_def l; all_above_def l; all_above_def r;
  match l with [] -> () | a :: s -> all_above_def s; (match s with [] -> () | b :: t -> plus_above a b; reduced_above (plus a b); by_two_above t)
let rec (one_by_one_above @ total) (l : {l : fraction list | all_above l}) : {u : unit | 0Z < (one_by_one l).d} =
  one_by_one_def l; all_above_def l; zero_def (); match l with [] -> () | a :: s -> one_by_one_above s; plus_above a (one_by_one s)
let rec (sum_above @ total) (rounds : t) (l : {l : fraction list | all_above l}) : {u : unit | 0Z < (sum rounds l).d} =
  sum_def rounds l; if 0Z < rounds then (by_two_above l; sum_above (rounds - 1Z) (by_two l)) else one_by_one_above l
[@@decreases if 0Z < rounds then rounds else 0Z]

(* {1 Edges} *)

let (side_above @ total) (part : t) (a : corner) (b : corner) (l : {l : edge list | edges_above l}) : {u : unit | edges_above (side part a b l)} =
  side_def part a b l; upward_def part a b; upward_def part b a; edges_above_def (side part a b l)
let rec (sides_above @ total) (part : t) (first : corner) (a : corner) (later : corner list) (l : {l : edge list | edges_above l}) : {u : unit | edges_above (sides part first a later l)} =
  sides_def part first a later l; match later with [] -> side_above part a first l | b :: more -> sides_above part first b more l; side_above part a b (sides part first b more l)
let (ring_above @ total) (part : t) (r : corner list) (l : {l : edge list | edges_above l}) : {u : unit | edges_above (ring_edges part r l)} =
  ring_edges_def part r l; match r with [] -> () | a :: later -> sides_above part a a later l
let rec (part_above @ total) (part : t) (p : corner list list) (l : {l : edge list | edges_above l}) : {u : unit | edges_above (part_edges part p l)} =
  part_edges_def part p l; match p with [] -> () | r :: later -> part_above part later l; ring_above part r (part_edges part later l)
let rec (all_edges_above @ total) (part : t) (step : t) (o : corner list list list) (l : {l : edge list | edges_above l}) : {u : unit | edges_above (edges part step o l)} =
  edges_def part step o l; match o with [] -> () | p :: later -> all_edges_above (part + step) step later l; part_above part p (edges (part + step) step later l)
let rec (within_above @ total) (low : t) (high : t) (l : {l : edge list | edges_above l}) : {u : unit | edges_above (within low high l)} =
  within_def low high l; edges_above_def l; edges_above_def (within low high l); match l with [] -> () | _ :: later -> within_above low high later

(* {1 Order} *)

let rec (merged_above @ total) (a : {l : place list | places_above l}) (b : {l : place list | places_above l}) : {u : unit | places_above (merged a b)} =
  merged_def a b; places_above_def a; places_above_def b; places_above_def (merged a b); size_def a; size_def b;
  match a with [] -> () | p :: s -> (match b with [] -> () | q :: t -> size_least s; size_least t; if before p q then merged_above s b else merged_above a t)
[@@decreases size a + size b]
let rec (merged_by_two_above @ total) (l : {l : place list list | lists_above l}) : {u : unit | lists_above (merged_by_two l)} =
  merged_by_two_def l; lists_above_def l; lists_above_def (merged_by_two l); match l with [] -> () | a :: s -> lists_above_def s; (match s with [] -> () | b :: t -> merged_above a b; merged_by_two_above t)
let rec (all_merged_above @ total) (l : {l : place list list | lists_above l}) : {u : unit | places_above (all_merged l)} =
  all_merged_def l; lists_above_def l; places_above_def []; match l with [] -> () | a :: s -> all_merged_above s; merged_above a (all_merged s)
let rec (merged_in_above @ total) (rounds : t) (l : {l : place list list | lists_above l}) : {u : unit | places_above (merged_in rounds l)} =
  merged_in_def rounds l; if 0Z < rounds then (merged_by_two_above l; merged_in_above (rounds - 1Z) (merged_by_two l)) else all_merged_above l
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (single_above @ total) (l : {l : place list | places_above l}) : {u : unit | lists_above (single l)} =
  single_def l; places_above_def l; lists_above_def (single l); match l with [] -> () | p :: s -> single_above s; places_above_def [ p ]; places_above_def []
let (sorted_above @ total) (l : {l : place list | places_above l}) : {u : unit | places_above (sorted l)} = sorted_def l; single_above l; merged_in_above 24Z (single l)

(* {1 Heights} *)

let (inner_above @ total) (low : t) (high : t) (y : t) (l : {l : place list | places_above l}) : {u : unit | places_above (inner low high y l)} = inner_def low high y l; places_above_def (inner low high y l)
let rec (ends_above @ total) (low : t) (high : t) (l : edge list) (rest : {l : place list | places_above l}) : {u : unit | places_above (ends low high l rest)} =
  ends_def low high l rest; match l with [] -> () | e :: s -> let r = ends low high s rest in ends_above low high s rest; inner_above low high e.high r; inner_above low high e.low (inner low high e.high r)
let (crossing_above @ total) (low : t) (high : t) (e : edge) (f : edge) (l : {l : place list | places_above l}) : {u : unit | places_above (crossing low high e f l)} =
  crossing_def low high e f l; places_above_def (crossing low high e f l)
let rec (crossings_of_above @ total) (low : t) (high : t) (e : edge) (l : edge list) (rest : {l : place list | places_above l}) : {u : unit | places_above (crossings_of low high e l rest)} =
  crossings_of_def low high e l rest; match l with [] -> () | f :: s -> crossings_of_above low high e s rest; crossing_above low high e f (crossings_of low high e s rest)
let rec (crossings_above @ total) (low : t) (high : t) (l : edge list) (rest : {l : place list | places_above l}) : {u : unit | places_above (crossings low high l rest)} =
  crossings_def low high l rest; match l with [] -> () | e :: s -> crossings_above low high s rest; crossings_of_above low high e s (crossings low high s rest)

(* {1 Slabs and strips} *)

let rec (at_height_above @ total) (m : t) (d : t) (l : {l : edge list | edges_above l}) : {u : unit | places_above (at_height m d l)} =
  at_height_def m d l; edges_above_def l; places_above_def (at_height m d l); match l with [] -> () | _ :: s -> at_height_above m d s
let rec (length_above @ total) (alone : bool) (was : bool) (odd : t list) (l : {l : place list | places_above l}) : {u : unit | 0Z < (length_inside alone was odd l).d} =
  length_inside_def alone was odd l; places_above_def l; zero_def ();
  match l with
  | [] -> ()
  | p :: later ->
    let next = toggled p.of_part odd in let is = inside alone next in let rest = length_inside alone is next later in length_above alone is next later;
    plus_above { n = 0Z - p.above; d = p.below } rest; plus_above { n = p.above; d = p.below } rest
let (slab_above @ total) (alone : bool) (l : {l : edge list | edges_above l}) (a : {p : place | 0Z < p.below}) (b : {p : place | 0Z < p.below}) : {u : unit | 0Z < (slab alone l a b).d} =
  slab_def alone l a b; zero_def (); let high = b.above * a.below - a.above * b.below in let below = a.below * b.below in above_two a.below b.below;
  let m = a.above * b.below + b.above * a.below in let d = 2Z * below in
  at_height_above m d l; sorted_above (at_height m d l); let long = length_inside alone false [] (sorted (at_height m d l)) in length_above alone false [] (sorted (at_height m d l));
  above_two long.d d; above_two (long.d * d) below; reduced_above { n = long.n * high; d = long.d * d * below }
let rec (slabs_above @ total) (alone : bool) (l : {l : edge list | edges_above l}) (a : {p : place | 0Z < p.below}) (h : {l : place list | places_above l}) : {u : unit | all_above (slabs alone l a h)} =
  slabs_def alone l a h; places_above_def h; all_above_def (slabs alone l a h); match h with [] -> () | b :: later -> slab_above alone l a b; slabs_above alone l b later
let (strip_above @ total) (alone : bool) (l : {l : edge list | edges_above l}) (low : t) (high : t) : {u : unit | 0Z < (strip alone l low high).d} =
  strip_def alone l low high; within_above low high l; let here = within low high l in let last = { above = high; below = 1Z; of_part = 0Z } in let first = { above = low; below = 1Z; of_part = 0Z } in
  let one = [ last ] in places_above_def one; places_above_def []; crossings_above low high here one; let c = crossings low high here one in ends_above low high here c; sorted_above (ends low high here c);
  let heights = sorted (ends low high here c) in slabs_above alone here first heights; sum_above 24Z (slabs alone here first heights)
let rec (strips_above @ total) (s : surface) (u : t) (alone : bool) (l : {l : edge list | edges_above l}) (top : t) (j : t) (low : t) : {r : unit | all_above (strips s u alone l top j low)} =
  strips_def s u alone l top j low; all_above_def (strips s u alone l top j low);
  if 0Z < u && low < top then (strip_above alone l low (low + u); times_def (cell s j) (strip alone l low (low + u)); strips_above s u alone l top (j + 1Z) (low + u)) else ()
[@@decreases if low < top then top - low else 0Z]
let (area_above @ total) (s : surface) (u : {u : t | 0Z < u}) (o : corner list list list) : {r : unit | 0Z < (area s u o).d} =
  area_def s u o; zero_def ();
  match shape_box o Nothing with
  | Nothing -> ()
  | Box (_, _, south, north) ->
    let l = edges 0Z 1Z o [] in edges_above_def []; all_edges_above 0Z 1Z o []; measured_def s u true l south north; let j = south / u in let r = strips s u true l north j (j * u) in strips_above s u true l north j (j * u);
    sum_above 24Z r; let f = sum 24Z r in in_cm2_def u f; above_two u u; above_two f.d (u * u); reduced_above { n = 10Z * f.n; d = f.d * (u * u) }
