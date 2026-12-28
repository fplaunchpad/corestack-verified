(* An outline as rings and as the edges of its parts. *)
open Bigint
open Fraction_spec
open Region_spec

let rec (path_onto @ total) (from : point) (p : path) (onto : edge list) (s : spot) : {u : unit | odd_edges (path_edges from p onto) s === differ (odd_edges (path_edges from p []) s) (odd_edges onto s)} =
  path_edges_def from p onto; path_edges_def from p []; odd_edges_def [] s;
  match p with [] -> () | next :: rest -> let e = { a = from; b = next } in odd_edges_def (e :: path_edges next rest onto) s; odd_edges_def (e :: path_edges next rest []) s; path_onto next rest onto s
let (ring_onto @ total) (p : path) (onto : edge list) (s : spot) : {u : unit | odd_edges (ring_edges p onto) s === differ (in_ring p s) (odd_edges onto s)} =
  in_ring_def p s; ring_edges_def p onto; ring_edges_def p []; odd_edges_def [] s;
  match p with [] -> () | first :: rest -> let e = { a = last first rest; b = first } in odd_edges_def (e :: path_edges first rest onto) s; odd_edges_def (e :: path_edges first rest []) s; path_onto first rest onto s
let rec (part_is @ total) (p : part) (s : spot) : {u : unit | odd_edges (edges_of_part p) s === in_part p s} =
  edges_of_part_def p; in_part_def p s; odd_edges_def [] s; match p with [] -> () | r :: rest -> ring_onto r (edges_of_part rest) s; part_is rest s
let rec (region_is @ total) (r : region) (s : spot) : {u : unit | in_some (edges_of r) s === in_region r s} =
  edges_of_def r; in_region_def r s; in_some_def (edges_of r) s; match r with [] -> () | p :: rest -> part_is p s; region_is rest s
