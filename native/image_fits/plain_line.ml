(* Section 2 of rule_6.md a second time: the line by least squares, by how far each pair lies from the means. Of the definition only the types of fractions and pairs are used.
   All x are brought to the unit 1 / [x_unit] and all y to the unit 1 / [y_unit], so the points are whole numbers. *)
open Bigint
open Frac_spec
open Line_spec

type point = { px : t; py : t }
let[@def] rec x_unit (l : pair list) : t = match l with [] -> 1Z | p :: r -> x_unit r * p.x.low
let[@def] rec y_unit (l : pair list) : t = match l with [] -> 1Z | p :: r -> y_unit r * p.y.low
let[@def] rec widened (c : t) (d : t) (l : point list) : point list = match l with [] -> [] | p :: r -> { px = c * p.px; py = d * p.py } :: widened c d r
let[@def] rec points (l : pair list) : point list = match l with [] -> [] | p :: r -> { px = p.x.top * x_unit r; py = p.y.top * y_unit r } :: widened p.x.low p.y.low (points r)
let[@def] rec how_many (l : point list) : t = match l with [] -> 0Z | _ :: r -> how_many r + 1Z
let[@def] rec total_x (l : point list) : t = match l with [] -> 0Z | p :: r -> total_x r + p.px
let[@def] rec total_y (l : point list) : t = match l with [] -> 0Z | p :: r -> total_y r + p.py
(* How far the [k] points with the totals [a] and [b] lie from the means a / k and b / k: the sums of the products, times k^2. *)
let[@def] rec spread_x (l : point list) (k : t) (a : t) : t = match l with [] -> 0Z | p :: r -> spread_x r k a + (k * p.px - a) * (k * p.px - a)
let[@def] rec spread_y (l : point list) (k : t) (b : t) : t = match l with [] -> 0Z | p :: r -> spread_y r k b + (k * p.py - b) * (k * p.py - b)
let[@def] rec spread_both (l : point list) (k : t) (a : t) (b : t) : t = match l with [] -> 0Z | p :: r -> spread_both r k a b + (k * p.px - a) * (k * p.py - b)

type fit = { k : t; xs : t; ys : t; mean_x : t; mean_y : t; wide : t; high : t; joint : t }
(* [mean_x] and [mean_y] are the totals, k times the means. *)
let[@def] fit_of (l : pair list) : fit =
  let p = points l in let k = how_many p in let a = total_x p in let b = total_y p in
  { k; xs = x_unit l; ys = y_unit l; mean_x = a; mean_y = b; wide = spread_x p k a; high = spread_y p k b; joint = spread_both p k a b }
(* The slope is joint / wide in these units. *)
let[@def] steepness (f : fit) : frac = { top = f.joint * f.xs; low = f.wide * f.ys }
(* The mean of y, and the slope times the way from the mean of x to [x]. *)
let[@def] height (f : fit) (x : frac) : frac = { top = f.mean_y * f.wide * x.low + f.joint * (f.k * f.xs * x.top - f.mean_x * x.low); low = f.k * f.ys * f.wide * x.low }
let[@def] closeness (f : fit) : frac = { top = f.joint * f.joint; low = f.wide * f.high }
(* Why there is no line: 1 with fewer than [least] pairs, 2 when no x is away from the mean. *)
let[@def] no_line (f : fit) (least : t) : t = if least <= f.k then (if f.wide = 0Z then 2Z else 0Z) else 1Z
