(* Section 2b of rule_7.md: each cell gets its own score, by section 2, and the answer is the mean of these. Definition, and also the code. *)
open Bigint
open Word_spec
open Asked_spec
open Rain_spec

(* {1 One cell after the other}  The days with the rain of the first cell alone, and the days with that of all others. *)

type parted = { first_cell : day_rain list; other_cells : day_rain list }
let[@def] rec parted_from (front : day_rain list) (back : day_rain list) (l : day_rain list) : parted =
  match l with
  | [] -> { first_cell = onto front []; other_cells = onto back [] }
  | d :: r ->
    (match d.rain with
      | v :: s -> parted_from ({ day = d.day; rain = [ v ] } :: front) ({ day = d.day; rain = s } :: back) r
      | [] -> parted_from ({ day = d.day; rain = [ None ] } :: front) ({ day = d.day; rain = [] } :: back) r)
(* The question of section 2 for one cell with these days, whose score is a number of 1 / [fine]. *)
let[@def] alone_with (q : cells_asked) (days : day_rain list) : rain_asked = { q.each with rain_scale = { a = q.fine; b = 1Z }; cells = [ 1Z ]; days }

(* {1 The mean}  The sum of weight and score, the weight of the cells with a score, that of the level cells, and whether a cell has none. *)

type marks = { sum_marks : t; marked : t; levels : t; lacks : bool }
let[@def] with_cell (y : marks) (weight : t) (a : told) : marks =
  let levels = if a.level then y.levels + weight else y.levels in
  match a.mark with Some v -> { sum_marks = y.sum_marks + weight * v; marked = y.marked + weight; levels; lacks = y.lacks } | None -> { sum_marks = y.sum_marks; marked = y.marked; levels; lacks = true }
let[@def] rec over_cells (q : cells_asked) (cells : t list) (days : day_rain list) (y : marks) : marks =
  match cells with [] -> y | w :: c -> let p = parted_from [] [] days in over_cells q c p.other_cells (with_cell y w (told_of (alone_with q p.first_cell)))
let[@def] cells_figures (q : cells_asked) : t option list =
  let y = over_cells q q.each.cells q.each.days { sum_marks = 0Z; marked = 0Z; levels = 0Z; lacks = false } in let behind = [ Some y.marked; Some y.levels ] in
  if y.marked = 0Z then None :: Some 1Z :: behind else if q.all_needed && y.lacks then None :: Some 2Z :: behind
  else let s = q.each.rain_scale in Some (Cell_spec.nearest (y.sum_marks * s.a) (q.fine * y.marked * s.b)) :: Some 0Z :: behind
