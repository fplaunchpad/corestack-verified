(* A value of an answer: the rounding of the definition is a nearest whole number by the second statement, and there is one alone. The two statements of a range. *)
open Bigint
open Frac_spec
open Plain
open Plain_series

let (is_there @ total) (low : t) (v : t) (high : t) : {u : unit | Fits_spec.in_ low v high === not (outside low v high)} = Fits_spec.in__def low v high; outside_def low v high
let (maybe_there @ total) (low : t) (v : t option) (high : t) : {u : unit | Fits_spec.in_or_missing low v high === not (off_or_none low v high)} =
  Fits_spec.in_or_missing_def low v high; off_or_none_def low v high; match v with None -> () | Some v -> is_there low v high
let (scale_is @ total) (s : scale) : {u : unit | Fits_spec.scale_in s === not (bad_scale s) && (bad_scale s || (0Z < s.a && 0Z < s.b))} =
  Fits_spec.scale_in_def s; bad_scale_def s; Fits_spec.in__def 1Z s.a 1_000_000_000Z; Fits_spec.in__def 1Z s.b 1_000_000_000Z
(* [v] and [x] have one value, but can have other upper and lower numbers. *)
let (near_told @ total) (v : {v : frac | 0Z < v.low}) (x : {x : frac | 0Z < x.low && v.top * x.low = x.top * v.low}) (s : {s : scale | 0Z < s.b}) : {u : unit | is_near (Some (rounded v s)) x s} =
  rounded_def v s; let r = rounded v s in let p = v.top * s.a in let q = v.low * s.b in Quotient_laws.product_up v.low s.b; Quotient_laws.product_up x.low s.b; Place_laws.nearest_is p q;
  let _ : {u : unit | v.top * s.a * (x.low * s.b) = s.a * s.b * (v.top * x.low) && x.top * s.a * (v.low * s.b) = s.a * s.b * (x.top * v.low)} = () in
  Quotient_laws.same_worth p q (x.top * s.a) (x.low * s.b) r; is_near_def (Some r) x s
let (near_one @ total) (x : {x : frac | 0Z < x.low}) (s : {s : scale | 0Z < s.b}) (v : {v : t option | is_near v x s}) (w : {w : t option | is_near w x s}) : {u : unit | v === w} =
  is_near_def v x s; is_near_def w x s; Quotient_laws.product_up x.low s.b; match v, w with Some v, Some w -> Place_laws.nearest_one (x.top * s.a) (x.low * s.b) v w | _ -> ()
let (is_that @ total) (v : t option) (w : t) : {u : unit | is_ v w === (v === Some w)} = is__def v w; match v with Some _ -> () | None -> ()
let (gone_is @ total) (v : t option) : {u : unit | is_gone v === (v === None)} = is_gone_def v; match v with Some _ -> () | None -> ()
