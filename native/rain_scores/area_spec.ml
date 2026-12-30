(* Section 5 of rule_10.md: each cell gets its own score, by section 2 of rule_7.md, and the answer is the mean of these. Definition, and also the code. *)
open Bigint
open Asked_spec
open Gamma_spec

(* The answer for one cell after the other. [Cells_spec.parted_from] takes the days of the first cell from those of the others. *)
let[@def] rec marks_of (q : cells_asked) (cells : t list) (days : day_rain list) : marked list =
  match cells with [] -> [] | _ :: c -> let p = Cells_spec.parted_from [] [] days in let m = marked_of (Cells_spec.alone_with q p.Cells_spec.first_cell) in m :: marks_of q c p.Cells_spec.other_cells

(* {1 The mean}  [points] is the sum of weight and score, and [behind] that of the weights of the cells with a score. *)

let[@def] rec points (cells : t list) (l : marked list) : t = match cells, l with w :: c, m :: r -> (match m.mark with Some v -> w * v | None -> 0Z) + points c r | _ -> 0Z
let[@def] rec behind (cells : t list) (l : marked list) : t = match cells, l with w :: c, m :: r -> (match m.mark with Some _ -> w | None -> 0Z) + behind c r | _ -> 0Z
let[@def] rec has_open (l : marked list) : bool = match l with [] -> false | m :: r -> m.why = 5Z || has_open r
let[@def] rec some_without (l : marked list) : bool = match l with [] -> false | m :: r -> m.why <> 0Z || some_without r
let[@def] rec pairs_of (l : marked list) : t option list = match l with [] -> [] | m :: r -> m.mark :: Some m.why :: pairs_of r
let[@def] area_reason (q : cells_asked) (l : marked list) (k : t) : t = if has_open l then 3Z else if k = 0Z then 1Z else if q.all_needed && some_without l then 2Z else 0Z
let[@def] area_figures (q : cells_asked) : t option list =
  let l = marks_of q q.each.cells q.each.days in let k = behind q.each.cells l in let y = area_reason q l k in let s = q.each.rain_scale in
  (if y <> 0Z then None else Some (Cell_spec.nearest (points q.each.cells l * s.a) (q.fine * k * s.b))) :: Some y :: Some k :: pairs_of l
