(* Program A: the distances and the threshold a second time, for each pixel by row and column. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps
open Maps_laws

(* {1 Distances, section 5} *)

(* What stops the forest in a year: other land, land outside the district when argument 8 is 1, and what is not known when argument 9 is 1. *)
let[@def] stops (b : bytes) (m : made) (y : int) (r : int) (c : int) =
  let s = counts b m y r c in
  if s = 1 then on_new b m 0 r c <> 1 && Says.first b 8 = 1Z else if s = 0 then true else Says.first b 9 = 1Z || (Says.first b 8 = 1Z && on_new b m 0 r c <> 1)
let[@def] far_of (m : made) (y : int) = if y = 1 then m.far1 else if y = 2 then m.far2 else m.far3
let[@def] distance (m : made) (y : int) (r : int) (c : int) = Walk_spec.at (far_of m y) (spot m.grid.d r c)
type year = {y : int | 1 <= y && y <= 3}
let[@def] mark_of (m : made) (y : int) : Near_spec.layer @ ghost = ghost_ (if y = 1 then m.mark1 else if y = 2 then m.mark2 else m.mark3)

let (stops_is @ total) (b : bytes) (m : {m : made | made_from b m}) (y : year) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | edge { b; g = m.grid } y r c = stops b m y r c && Near_spec.yes (mark_of m y) c r = stops b m y r c} = ghost_ (
  opened b m; let f = { b; g = m.grid } in taken_told b m 0 r c; state_told b m y r c; Maps_numbers.sides_told b; accepted b; yes_no_def (border b); yes_no_def (blank b);
  Maps_refusals.Fault.value_def 0 (on_new b m 0 r c); on_grid_def m r c;
  edge_def f y r c; is_edge_def (border b) (blank b) (taken f 0 r c) (state f y r c); stops_def b m y r c; mark_of_def m y;
  distances_right_def { x = { f; y = 1 }; l = m.mark1 } m.far1; distances_right_def { x = { f; y = 2 }; l = m.mark2 } m.far2; distances_right_def { x = { f; y = 3 }; l = m.mark3 } m.far3;
  mark_is f y (mark_of m y) r c)

(* The row and the column of a place of the new grid. *)
let (new_place @ total) (b : bytes) (m : {m : made | made_from b m}) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | let p = spot m.grid.d r c in 0 <= p && p < places m.grid && Walk_spec.row m.grid.d p = r && Walk_spec.col m.grid.d p = c} = ghost_ (
  opened b m; on_grid_def m r c; let f = { b; g = m.grid } in let p = spot m.grid.d r c in spot_is m.grid.d m.grid.h r c; places_def m.grid; place_is f p;
  let y = Walk_spec.row m.grid.d p in let d = Bigint.of_int m.grid.d in
  if y < r then Count.inside (Bigint.of_int y) (Bigint.of_int r) d else if r < y then Count.inside (Bigint.of_int r) (Bigint.of_int y) d else ())

let (distance_is @ total) (b : bytes) (m : {m : made | made_from b m}) (y : year) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | distance_right { b; g = m.grid } (mark_of m y) y r c (distance m y r c)} = ghost_ (
  opened b m; new_place b m r c; let f = { b; g = m.grid } in let p = spot m.grid.d r c in let l = mark_of m y in let t = far_of m y in
  mark_of_def m y; far_of_def m y; distance_def m y r c; let z = { x = { f; y }; l } in
  distances_right_def z t; Fill.every_at (is_distance z) t p 0 (places m.grid); is_distance_def z p (distance m y r c); Walk_spec.at_def t p)

module Squares = struct
  open Bigint
  let[@def] square (x : t) = x * x
  (* 625 times the square of the distance between two pixels, in square metres. *)
  let[@def] apart (r : int) (c : int) (i : int) (j : int) = 625Z * (square (of_int r - of_int i) + square (of_int c - of_int j))
  let (close @ total) (v : {v : t | 0Z <= v && v * v <= 0Z}) : {u : unit | v = 0Z} = ()
  let (root @ total) (v : {v : t | 0Z <= v}) (m : {m : t | 625Z <= m && m < (v + 1Z) * (v + 1Z)}) : {u : unit | 25Z <= v} =
    if v < 25Z then begin let _ : {u : unit | (v + 1Z) * (v + 1Z) <= 25Z * (v + 1Z) && 25Z * (v + 1Z) <= 625Z} = () in () end else ()
end
let (apart_is @ total) (m : {m : made | 1 <= m.grid.h && m.grid.h <= 16_777_216 && 1 <= m.grid.d && m.grid.d <= 16_777_216}) (r : int) (c : {c : int | on_grid m r c}) (i : int) (j : {j : int | on_grid m i j}) :
    {u : unit | Squares.apart r c i j = Bigint.( * ) 625Z (Bigint.of_int ((c - j) * (c - j) + (r - i) * (r - i))) && 0 <= (c - j) * (c - j) + (r - i) * (r - i)
      && (r - i) * (r - i) + (c - j) * (c - j) <= 562_949_953_421_312 && ((r = i && c = j) || 1 <= (c - j) * (c - j) + (r - i) * (r - i))} =
  on_grid_def m r c; on_grid_def m i j; Products.exact (c - j); Products.exact (r - i); Squares.apart_def r c i j;
  Squares.square_def (Bigint.sub (Bigint.of_int r) (Bigint.of_int i)); Squares.square_def (Bigint.sub (Bigint.of_int c) (Bigint.of_int j))

(* An edge pixel has the distance 0, and no other pixel has. *)
let (at_edge @ total) (b : bytes) (m : {m : made | made_from b m}) (y : year) (r : int) (c : {c : int | on_grid m r c}) :
    {u : unit | (distance m y r c = 0) = stops b m y r c && -1 <= distance m y r c && (distance m y r c < 1 || 25 <= distance m y r c)} = ghost_ (
  distance_is b m y r c; stops_is b m y r c; opened b m; on_grid_def m r c; let f = { b; g = m.grid } in let l = mark_of m y in let v = distance m y r c in
  distance_right_def f l y r c v; let s = Near_spec.smallest l c r m.grid.h m.grid.d in
  if stops b m y r c || state f y r c = -1 || s = Near_spec.nowhere then ()
  else begin
    let p = Near_laws.nearest l c r m.grid.h m.grid.d in let i = p.#line in let j = p.#column in on_grid_def m i j; apart_is m r c i j; stops_is b m y i j;
    Root.right_def s v; Squares.root (Bigint.of_int v) (Bigint.( * ) 625Z (Bigint.of_int s)) end)

(* Another pixel that is no forest is not known and has -1. *)
let (not_known @ total) (b : bytes) (m : {m : made | made_from b m}) (y : year) (r : int) (c : {c : int | on_grid m r c && not (stops b m y r c) && counts b m y r c <> 1}) :
    {u : unit | distance m y r c = -1 && counts b m y r c = -1} = ghost_ (
  distance_is b m y r c; stops_is b m y r c; state_told b m y r c; distance_right_def { b; g = m.grid } (mark_of m y) y r c (distance m y r c); stops_def b m y r c)

(* A forest pixel has -1 only when there is no edge pixel at all. *)
let (no_edge @ total) (b : bytes) (m : {m : made | made_from b m}) (y : year) (r : int) (c : {c : int | on_grid m r c && counts b m y r c = 1 && distance m y r c = -1}) (i : int) (j : {j : int | on_grid m i j}) :
    {u : unit | not (stops b m y i j)} = ghost_ (
  opened b m; distance_is b m y r c; stops_is b m y r c; stops_is b m y i j; state_told b m y r c; let l = mark_of m y in let v = distance m y r c in on_grid_def m r c; on_grid_def m i j;
  distance_right_def { b; g = m.grid } l y r c v; let s = Near_spec.smallest l c r m.grid.h m.grid.d in Root.right_def s v;
  if stops b m y i j then begin Near_laws.none_nearer l c r m.grid.h m.grid.d j i; apart_is m r c i j; let _n = Near_spec.nowhere in () end else ())

(* A distance above 0 is at most that to each edge pixel: its square is at most 625 times the square of the steps. *)
let (none_nearer @ total) (b : bytes) (m : {m : made | made_from b m}) (y : year) (r : int) (c : {c : int | on_grid m r c && 0 < distance m y r c}) (i : int) (j : {j : int | on_grid m i j && stops b m y i j}) :
    {u : unit | Bigint.( <= ) (Squares.square (Bigint.of_int (distance m y r c))) (Squares.apart r c i j)} = ghost_ (
  opened b m; distance_is b m y r c; stops_is b m y i j; let l = mark_of m y in let v = distance m y r c in on_grid_def m r c; on_grid_def m i j;
  distance_right_def { b; g = m.grid } l y r c v; let s = Near_spec.smallest l c r m.grid.h m.grid.d in Root.right_def s v; Squares.square_def (Bigint.of_int v);
  Near_laws.none_nearer l c r m.grid.h m.grid.d j i; apart_is m r c i j)
(* And there is an edge pixel that is nearer than one metre more. *)
type spot = { line : int; column : int }
let (one_near @ total) (b : bytes) (m : {m : made | made_from b m}) (y : year) (r : int) (c : {c : int | on_grid m r c && 0 < distance m y r c}) :
    {e : spot | on_grid m e.line e.column && stops b m y e.line e.column && Bigint.( < ) (Squares.apart r c e.line e.column) (Squares.square (Bigint.of_int (distance m y r c + 1)))} @ ghost = ghost_ (
  opened b m; distance_is b m y r c; let l = mark_of m y in let v = distance m y r c in on_grid_def m r c;
  distance_right_def { b; g = m.grid } l y r c v; let s = Near_spec.smallest l c r m.grid.h m.grid.d in Root.right_def s v;
  let p = Near_laws.nearest l c r m.grid.h m.grid.d in let e = { line = p.#line; column = p.#column } in on_grid_def m e.line e.column; stops_is b m y e.line e.column;
  apart_is m r c e.line e.column; Squares.square_def (Bigint.of_int (v + 1)); e)
