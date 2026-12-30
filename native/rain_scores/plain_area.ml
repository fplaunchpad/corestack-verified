(* Section 5 of rule_10.md a second time: what is right for the mean of the scores of the cells. [Plain_cells.cell_asked] is the question for the cell [i] alone,
   with the weight 1 and the scale [fine] / 1. [a] are the values of an answer: 0, the mean, the reason, the weight K, and then two for each cell, its score and its
   reason. [l] are those of the cells. *)
open Bigint
open Asked_spec
open Plain
open Plain_gamma

(* [l] has two values for each cell from number [i] on and no more, and they are right for it. *)
let[@def] rec cells_told (q : cells_asked) (days : day_rain list) (cells : t list) (i : t) (l : t option list) : bool =
  match cells, l with
  | [], [] -> true
  | _ :: c, k :: Some why :: r -> is_told (Plain_cells.cell_asked q days i) k why && cells_told q days c (i + 1Z) r
  | _ -> false
(* The sum of weight and score, and of the weights, over the cells with a score. *)
let[@def] rec weighed_scores (cells : t list) (l : t option list) : t = match cells, l with w :: c, k :: _ :: r -> weighed_scores c r + (match k with Some k -> k * w | None -> 0Z) | _ -> 0Z
let[@def] rec weight_told (cells : t list) (l : t option list) : t = match cells, l with w :: c, k :: _ :: r -> weight_told c r + (match k with Some _ -> w | None -> 0Z) | _ -> 0Z
(* Some cell has the reason 5, and some cell has no score. *)
let[@def] rec undecided_in (l : t option list) : bool = match l with _ :: Some why :: r -> undecided_in r || why = 5Z | _ -> false
let[@def] rec lacking_in (l : t option list) : bool = match l with k :: _ :: r -> lacking_in r || (match k with Some _ -> false | None -> true) | _ -> false
let[@def] says_area (q : cells_asked) (a : t option list) : bool =
  match a with
  | _ :: m :: Some why :: Some k :: l ->
    let cells = q.each.cells in let s = q.each.rain_scale in
    cells_told q q.each.days cells 0Z l && k = weight_told cells l
    && (match m with
      | Some m -> why = 0Z && not (undecided_in l) && 1Z <= k && not (q.all_needed && lacking_in l) && is_nearest (weighed_scores cells l * s.a) (k * q.fine * s.b) m
      | None -> if undecided_in l then why = 3Z else if k = 0Z then why = 1Z else q.all_needed && lacking_in l && why = 2Z)
  | _ -> false
