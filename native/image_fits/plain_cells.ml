(* Section 5 of rule_6.md a second time: what is right for two columns that should agree. Of the definition only the types of the question, fractions and pairs are used. *)
open Bigint
open Frac_spec
open Line_spec
open Asked_spec
open Plain
open Common_plain
open Plain_middle
open Plain_line
open Plain_series

let[@def] rec both (l : cell list) : pair list = match l with [] -> [] | c :: r -> { x = { top = c.actual; low = 1Z }; y = { top = c.predicted; low = 1Z } } :: both r
let[@def] rec apart_by (l : cell list) : frac list = match l with [] -> [] | c :: r -> { top = (if c.predicted < c.actual then c.actual - c.predicted else c.predicted - c.actual); low = 1Z } :: apart_by r
let[@def] rec actuals (l : cell list) : frac list = match l with [] -> [] | c :: r -> { top = c.actual; low = 1Z } :: actuals r
let[@def] rec predictions (l : cell list) : frac list = match l with [] -> [] | c :: r -> { top = c.predicted; low = 1Z } :: predictions r

(* {1 The slopes}  From each cell to each one of [all] with a larger x. *)

let[@def] rec from_one (c : cell) (all : cell list) (l : frac list) : frac list =
  match all with [] -> l | d :: r -> if c.actual < d.actual then { top = d.predicted - c.predicted; low = d.actual - c.actual } :: from_one c r l else from_one c r l
let[@def] rec from_each (cs : cell list) (all : cell list) : frac list = match cs with [] -> [] | c :: r -> from_one c all (from_each r all)

(* {1 The answer} *)

let[@def] says_figure (why : t) (v : t option) (reason : t option) (x : frac) (s : scale) : bool = is_ reason why && (if why = 0Z then is_near v x s else is_gone v)
let[@def] says_cells (q : cells) (a : t option list) : bool =
  let l = q.pairs in let f = fit_of (both l) in let why = no_line f q.at_least in let error = centre (apart_by l) in
  let m = centre (from_each l l) in let x = centre (actuals l) in let y = centre (predictions l) in
  match a with
  | [ _; slope; w1; offset; w2; square; w3; middle; w4; middle_offset; w5; error_; w6; percent; w7 ] ->
    says_figure why slope w1 (steepness f) q.ratio && says_figure why offset w2 (height f { top = 0Z; low = 1Z }) q.area && says_figure (if why = 0Z && f.high = 0Z then 3Z else why) square w3 (closeness f) q.ratio
    && says_figure why middle w4 m q.ratio && says_figure why middle_offset w5 { top = y.top * (m.low * x.low) - m.top * x.top * y.low; low = y.low * (m.low * x.low) } q.area
    && says_figure 0Z error_ w6 error q.area && says_figure 0Z percent w7 { top = error.top * 10_000Z; low = error.low * q.whole_cell } { a = 1Z; b = 1Z }
  | _ -> false

(* {1 Refusals} *)

let[@def] rec cell_count (l : cell list) : t = match l with [] -> 0Z | _ :: r -> cell_count r + 1Z
let[@def] rec bad_cell_value (l : cell list) : bool = match l with [] -> false | c :: r -> bad_cell_value r || too_large (Some c.actual) || too_large (Some c.predicted)
let[@def] cells_checks (q : cells) : check list =
  [ { code = 12Z; holds_ = cell_count q.pairs <= 0Z || 1_001Z <= cell_count q.pairs }; { code = 14Z; holds_ = bad_cell_value q.pairs }; { code = 21Z; holds_ = outside 1Z q.whole_cell 1_000_000_000_000_000_000Z };
    { code = 16Z; holds_ = outside 2Z q.at_least 1_000Z }; { code = 17Z; holds_ = bad_scale q.ratio || bad_scale q.area } ]
