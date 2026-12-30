(* Sections 4 and 5 of rule_9.md: from the exact values of the images to one figure for each window. Definition. A figure is rounded once, at its end:
   [Dividing.rounded] is the rounding of native/image_fits, and quicker for long numbers. *)
open Bigint
open Word_spec
open Frac_spec
open Chain_spec
open Image_spec

(* {1 The images of a window} *)

let[@def] rec within (zone : t) (w : Window_spec.window) (l : seen list) : seen list = match l with [] -> [] | s :: r -> if Window_spec.is_in zone w s.at then s :: within zone w r else within zone w r
let[@def] rec many_seen (l : seen list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_seen r
let[@def] with_known (v : frac option) (l : frac list) : frac list = match v with Some v -> v :: l | None -> l
let[@def] rec all_p (l : seen list) : frac list = match l with [] -> [] | s :: r -> with_known s.p_is (all_p r)
let[@def] rec all_q (l : seen list) : frac list = match l with [] -> [] | s :: r -> with_known s.q_is (all_q r)
let[@def] rec all_index (l : seen list) : frac list = match l with [] -> [] | s :: r -> with_known s.index_is (all_index r)

(* {1 Means} *)

let[@def] rec added (y : frac) (l : frac list) : frac = match l with [] -> y | v :: r -> added (sum_of y v) r
let[@def] mean (l : frac list) : frac = let s = added (whole 0Z) l in { top = s.top; low = s.low * many l }

(* {1 The figures of a window}  The figure, its reason and the counts, and behind them [rest]. *)

let[@def] none (why : t) (counts : t option list) : t option list = None :: Some why :: counts
let[@def] given (v : frac) (s : Asked_spec.scale) (counts : t option list) : t option list = Some (Dividing.rounded v { a = s.Asked_spec.a; b = s.Asked_spec.b }) :: Some 0Z :: counts
let[@def] of_means (c : chain) (l : seen list) (rest : t option list) : t option list =
  let u = all_p l in let v = all_q l in let k = many u in let m = many v in let n = many_seen l in let counts = Some n :: Some k :: Some m :: rest in
  if n = 0Z then none 1Z counts else if k = 0Z || m = 0Z then none 2Z counts
  else begin
    let p = mean u in let q = mean v in
    if c.strict && has_negative p q then none 3Z counts else if is_nought p q then (if c.zeroed then Some 0Z else None) :: Some 4Z :: counts else given (index_value p q) c.scale counts end
(* The sizes of the indices, without the sign. The squares are in the order of the sizes, so the two in the middle are found among these. *)
let[@def] rec sizes (l : frac list) : frac list = match l with [] -> [] | v :: r -> { top = (if v.top < 0Z then 0Z - v.top else v.top); low = v.low } :: sizes r
type two = { lower : frac; upper : frac }
(* [s] are [k] fractions in order. The one in the middle is taken twice. *)
let[@def] two_in (s : frac list) (k : t) : two = let h = k / 2Z in if k mod 2Z = 1Z then { lower = number s (h + 1Z); upper = number s (h + 1Z) } else { lower = number s h; upper = number s (h + 1Z) }
let[@def] two_middle (d : frac list) : two = let l = sizes d in two_in (in_order l) (many l)
(* Reason 5 is for a half that lies too close to be decided. *)
let[@def] of_two (v : two) (s : Asked_spec.scale) (counts : t option list) : t option list =
  let r = Pair_spec.low_pair v.lower.top v.lower.low v.upper.top v.upper.low s.Asked_spec.a s.Asked_spec.b in
  if r = Pair_spec.high_pair v.lower.top v.lower.low v.upper.top v.upper.low s.Asked_spec.a s.Asked_spec.b then Some r :: Some 0Z :: counts else none 5Z counts
let[@def] of_indices (c : chain) (l : seen list) (rest : t option list) : t option list =
  let d = all_index l in let k = many d in let n = many_seen l in let counts = Some n :: Some k :: rest in
  if n = 0Z then none 1Z counts else if k = 0Z then none 2Z counts else match c.what with Squared -> of_two (two_middle d) c.scale counts | Middle -> given (middle d) c.scale counts | _ -> given (mean d) c.scale counts
(* The windows are pairs of numbers: the first day, and the day behind the last. *)
let[@def] rec figures (c : chain) (l : seen list) (days : t option list) : t option list =
  match days with
  | Some from :: Some behind :: r ->
    let s = within c.zone { Window_spec.from; behind } l in let rest = figures c l r in (match c.what with Of_means -> of_means c s rest | _ -> of_indices c s rest)
  | _ -> []
