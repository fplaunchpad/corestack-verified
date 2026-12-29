(* A point is in an outline by the second statement exactly when it is by the definition. *)
open Bigint
open Outline_spec
open Plain
open Plain_grid

let (passed_is @ total) (a : corner) (b : corner) (x : t) (y : t) : {u : unit | is_passed a b x y === crosses { a; b } x y} =
  is_passed_def a b x y; crosses_def { a; b } x y; left_def { a; b } x y;
  let _ : {u : unit | left { a; b } x y = a.x * (b.y - a.y) + (y - a.y) * (b.x - a.x) - x * (b.y - a.y)} = () in ()
let (odd_next @ total) (n : {n : t | 0Z <= n}) (b : bool) : {u : unit | ((n + yes b) mod 2Z = 1Z) === differ b (n mod 2Z = 1Z)} = yes_def b
let (odd_both @ total) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) : {u : unit | ((n + m) mod 2Z = 1Z) === differ (m mod 2Z = 1Z) (n mod 2Z = 1Z)} = ()
let rec (from_is @ total) (first : corner) (from : corner) (later : ring) (x : t) (y : t) : {u : unit | let n = passed_from first from later x y in 0Z <= n && (n mod 2Z = 1Z) === odd_crossed (path first from later) x y} =
  passed_from_def first from later x y; path_def first from later; odd_crossed_def (path first from later) x y; odd_crossed_def [] x y;
  match later with [] -> passed_is from first x y; yes_def (is_passed from first x y) | c :: rest -> from_is first c rest x y; passed_is from c x y; yes_def (is_passed from c x y); odd_next (passed_from first c rest x y) (is_passed from c x y)
let rec (part_is @ total) (p : part) (x : t) (y : t) : {u : unit | let n = passed_of_part p x y in 0Z <= n && (n mod 2Z = 1Z) === in_part p x y} =
  passed_of_part_def p x y; in_part_def p x y;
  match p with [] -> () | r :: rest -> part_is rest x y; passed_of_def r x y; ring_edges_def r; odd_crossed_def [] x y; (match r with [] -> () | c :: later -> from_is c c later x y); odd_both (passed_of_part rest x y) (passed_of r x y)
let rec (inside_is @ total) (o : outline) (x : t) (y : t) : {u : unit | is_inside o x y === in_outline o x y} = is_inside_def o x y; in_outline_def o x y; match o with [] -> () | p :: rest -> inside_is rest x y; part_is p x y
