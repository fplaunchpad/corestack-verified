(* How the edges of an answer are written, by whole numbers alone: no number above 1 divides both numbers of a fraction, and of two neighbours the first is not after the second. *)
open Bigint
open Edge_spec
open Edge_plain

(* No whole number above 1 divides both numbers of a fraction in lowest terms. *)
let (lowest_by_factors @ total) (f : {f : Area_spec.fraction | is_lowest f}) (k : {k : t | 1Z < k}) (i : t) (j : t) : {u : unit | not (f.Area_spec.n = k * i && f.Area_spec.d = k * j)} =
  is_lowest_def f;
  if f.Area_spec.n = k * i && f.Area_spec.d = k * j then begin
    let m = if i < 0Z then 0Z - i else i in let _ : {u : unit | 0Z <= m && 0Z < j && (if f.Area_spec.n < 0Z then 0Z - f.Area_spec.n else f.Area_spec.n) = k * m} = () in
    Lowest_laws.scaled_divisor k m j; let g = Area_spec.divisor m j in let _ : {u : unit | k * g = 1Z} = () in if 1Z <= g then (let _ : {u : unit | k <= k * g} = () in ()) else (let _ : {u : unit | k * g <= 0Z} = () in ()) end else ()
(* For two neighbours of the answer: the first corners are in order by the latitude, and with one latitude by the longitude, all by whole numbers. *)
let[@def] by_place (a : point) (b : point) : bool =
  let u = a.py.Area_spec.n * b.py.Area_spec.d in let v = b.py.Area_spec.n * a.py.Area_spec.d in u < v || (u = v && a.px.Area_spec.n * b.px.Area_spec.d <= b.px.Area_spec.n * a.px.Area_spec.d)
let[@def] at_one_place (a : point) (b : point) : bool = a.py.Area_spec.n * b.py.Area_spec.d = b.py.Area_spec.n * a.py.Area_spec.d && a.px.Area_spec.n * b.px.Area_spec.d = b.px.Area_spec.n * a.px.Area_spec.d
let (in_order_by_numbers @ total) (a : arrow) (b : {b : arrow | not_after a b}) : {u : unit | by_place a.from_ b.from_ && (not (at_one_place a.from_ b.from_) || by_place a.to_ b.to_)} =
  let p = a.from_ in let q = b.from_ in let r = a.to_ in let s = b.to_ in not_after_def a b; by_place_def p q; by_place_def r s; at_one_place_def p q;
  is_less_def p.py q.py; is_less_def q.py p.py; is_less_def p.px q.px; is_less_def q.px p.px; is_less_def r.py s.py; is_less_def s.py r.py; is_less_def r.px s.px; is_less_def s.px r.px

(* {1 At a place of the answer} *)

let rec (lowest_at @ total) (l : {l : arrow list | all_lowest l}) (i : t) (a : {a : arrow | edge_at l i === Some a}) : {u : unit | is_lowest a.from_.px && is_lowest a.from_.py && is_lowest a.to_.px && is_lowest a.to_.py} =
  all_lowest_def l; edge_at_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else lowest_at rest (i - 1Z) a
let rec (none_before @ total) (l : arrow list) (i : {i : t | i < 0Z}) : {u : unit | edge_at l i === None} = edge_at_def l i; match l with [] -> () | _ :: rest -> none_before rest (i - 1Z)
let rec (neighbours_at @ total) (l : {l : arrow list | all_in_order l}) (i : t) (a : {a : arrow | edge_at l i === Some a}) (b : {b : arrow | edge_at l (i + 1Z) === Some b}) : {u : unit | not_after a b} =
  all_in_order_def l; edge_at_def l i; edge_at_def l (i + 1Z); match l with [] -> () | _ :: rest -> edge_at_def rest i; if i < 0Z then none_before l i else if i = 0Z then () else neighbours_at rest (i - 1Z) a b
