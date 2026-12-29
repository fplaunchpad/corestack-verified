(* Section 2 of rule_6.md: the line by least squares. Definition, and also the code. *)
open Bigint
open Frac_spec

type pair = { x : frac; y : frac }
(* The sums over [n] pairs. All x are brought to one lower number [x_low] and all y to one lower number [y_low], and these are the sums of the upper ones. *)
type sums = { n : t; x_low : t; y_low : t; sx : t; sy : t; sxx : t; sxy : t; syy : t }
let[@def] no_sums (u : unit) : sums = { n = 0Z; x_low = 1Z; y_low = 1Z; sx = 0Z; sy = 0Z; sxx = 0Z; sxy = 0Z; syy = 0Z }
let[@def] with_pair (p : pair) (s : sums) : sums =
  let c = p.x.low in let d = p.y.low in let x = p.x.top * s.x_low in let y = p.y.top * s.y_low in
  { n = 1Z + s.n; x_low = c * s.x_low; y_low = d * s.y_low; sx = x + c * s.sx; sy = y + d * s.sy; sxx = x * x + c * c * s.sxx; sxy = x * y + c * d * s.sxy; syy = y * y + d * d * s.syy }
let[@def] rec sums_of (l : pair list) : sums = match l with [] -> no_sums () | p :: r -> with_pair p (sums_of r)

(* E, C and F, times the squares of the lower numbers. *)
let[@def] e_of (s : sums) : t = s.n * s.sxx - s.sx * s.sx
let[@def] c_of (s : sums) : t = s.n * s.sxy - s.sx * s.sy
let[@def] f_of (s : sums) : t = s.n * s.syy - s.sy * s.sy
(* For E above 0: C / E, and (sum of y - slope * sum of x) / n. *)
let[@def] slope (s : sums) : frac = { top = c_of s * s.x_low; low = e_of s * s.y_low }
let[@def] offset (s : sums) : frac = { top = s.sy * e_of s - c_of s * s.sx; low = s.n * (e_of s * s.y_low) }
(* For E and F above 0. *)
let[@def] square (s : sums) : frac = { top = c_of s * c_of s; low = e_of s * f_of s }
let[@def] on_line (s : sums) (x : frac) : frac = sum_of (product_of (slope s) x) (offset s)
