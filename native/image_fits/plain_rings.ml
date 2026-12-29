(* Section 4 of rule_6.md a second time: what is right for a profile over rings. Of the definition the types of asked_spec.ml are used, and the coefficients that
   curve_spec.ml gives, of which [is_best] says all that has to be true. *)
open Bigint
open Frac_spec
open Asked_spec
open Plain
open Common_plain
open Plain_curve
open Plain_series

let[@def] rec one_missing (l : t option list) : bool = match l with [] -> false | v :: r -> one_missing r || is_gone v
let[@def] rec ring_count (l : t option list) : t = match l with [] -> 0Z | _ :: r -> ring_count r + 1Z
let[@def] rec numbers (l : t option list) : t list = match l with [] -> [] | v :: r -> (match v with None -> 0Z | Some v -> v) :: numbers r

(* {1 Pieces and scores}  [p] are the coefficients, and [n] is the number of rings. All slopes and scores are times 10 and the lower number of the polynomial. *)

(* The smallest number of pieces of three steps with which all n - 1 steps are in one. *)
let[@def] pieces (n : t) : t = 0Z - (1Z - n) / 3Z
let[@def] slope_at (p : t list) (n : t) (j : t) : t =
  let s (i : t) = poly p (3Z * j + i) 0Z in let behind = n - 3Z * j in
  if 4Z <= behind then 3Z * s 3Z + s 2Z - s 1Z - 3Z * s 0Z else if behind = 3Z then 5Z * s 2Z - 5Z * s 0Z else 10Z * s 1Z - 10Z * s 0Z
(* score(k, j), 0 for j below k. *)
let[@def] rec score_at (p : t list) (n : t) (k : t) (j : t) : t = if j < k then 0Z else score_at p n k (j - 1Z) - slope_at p n j
[@@decreases if j < k then 0Z else j - k + 1Z]
let[@def] is_start (start : start) (k : t) : bool = match start with First -> k = 0Z | Third -> k = 2Z | Best -> k = 0Z || k = 1Z || k = 2Z
(* The score [s] of the pieces [k] to [j] goes before the score [t_] of the pieces [l] to [m]. *)
let[@def] goes_before (s : t) (k : t) (j : t) (t_ : t) (l : t) (m : t) : bool = t_ < s || (s = t_ && (k < l || (k = l && m < j)))
(* Some piece from [m] on, but not the last one, has with [l] a score that reaches the bar and goes before that of [k] and [j]. *)
let[@def] rec beaten_from (p : t list) (n : t) (bar : t) (k : t) (j : t) (l : t) (m : t) : bool =
  m <= pieces n - 2Z && ((bar <= score_at p n l m && goes_before (score_at p n l m) l m (score_at p n k j) k j) || beaten_from p n bar k j l (m + 1Z))
[@@decreases if m <= pieces n then pieces n - m + 1Z else 0Z]
let[@def] beaten (p : t list) (n : t) (bar : t) (start : start) (k : t) (j : t) : bool =
  (is_start start 0Z && beaten_from p n bar k j 0Z 0Z) || (is_start start 1Z && beaten_from p n bar k j 1Z 1Z) || (is_start start 2Z && beaten_from p n bar k j 2Z 2Z)
let[@def] is_taken (p : t list) (n : t) (bar : t) (start : start) (k : t) (j : t) : bool =
  is_start start k && k <= j && j <= pieces n - 2Z && bar <= score_at p n k j && not (beaten p n bar start k j)
(* Some piece from [m] on, but not the last one, has with [l] a score that reaches the bar. *)
let[@def] rec reached (p : t list) (n : t) (bar : t) (l : t) (m : t) : bool = m <= pieces n - 2Z && (bar <= score_at p n l m || reached p n bar l (m + 1Z))
[@@decreases if m <= pieces n then pieces n - m + 1Z else 0Z]
let[@def] any_reached (p : t list) (n : t) (bar : t) (start : start) : bool =
  (is_start start 0Z && reached p n bar 0Z 0Z) || (is_start start 1Z && reached p n bar 1Z 1Z) || (is_start start 2Z && reached p n bar 2Z 2Z)
let[@def] falls_by (p : t list) (n : t) (bar : t) (k : t) (j : t) : bool = j < pieces n && bar <= score_at p n k j
let[@def] has_impact (p : t list) (n : t) (bar : t) (k : t) : bool = falls_by p n bar k (k + 2Z) || falls_by p n bar k (k + 3Z) || falls_by p n bar k (k + 4Z) || falls_by p n bar k (k + 5Z)

(* {1 The answer} *)

(* The distance and the score are those of the pieces [k] to [j]. *)
let[@def] says_taken (q : rings) (p : t list) (n : t) (low : t) (k : t) (j : t) (distance : t option) (score : t option) : bool =
  is_taken p n (q.threshold * low) q.start k j && is_ distance (q.inner + 3Z * q.width * (j + 1Z)) && is_near score { top = score_at p n k j; low } q.rings_scale
let[@def] rec says_some (q : rings) (p : t list) (n : t) (low : t) (k : t) (j : t) (distance : t option) (score : t option) : bool =
  j <= pieces n - 2Z && (says_taken q p n low k j distance score || says_some q p n low k (j + 1Z) distance score)
[@@decreases if j <= pieces n then pieces n - j + 1Z else 0Z]
let[@def] says_rings (q : rings) (a : t option list) : bool =
  match a with
  | [ _; distance; reason; flag; score ] ->
    if one_missing q.profile then is_gone distance && is_ reason 1Z && is_gone flag && is_gone score
    else
      let l = numbers q.profile in let n = ring_count q.profile in let g = if n <= q.degree then n - 1Z else q.degree in
      let c = Curve_spec.stage l n g in let p = c.Curve_spec.best in let low = 10Z * c.Curve_spec.under in let bar = q.threshold * low in
      is_best l g p c.Curve_spec.under
      && is_ flag (if has_impact p n bar 0Z || has_impact p n bar 1Z || has_impact p n bar 2Z then 1Z else 0Z)
      && (if any_reached p n bar q.start then is_ reason 0Z && (says_some q p n low 0Z 0Z distance score || says_some q p n low 1Z 1Z distance score || says_some q p n low 2Z 2Z distance score)
          else is_gone distance && is_ reason 2Z && is_gone score)
  | _ -> false

(* {1 Refusals} *)

let[@def] rec bad_ring (l : t option list) : bool = match l with [] -> false | v :: r -> bad_ring r || too_large v
let[@def] rings_checks (q : rings) : check list =
  [ { code = 12Z; holds_ = ring_count q.profile <= 3Z || 65Z <= ring_count q.profile }; { code = 14Z; holds_ = bad_ring q.profile }; { code = 18Z; holds_ = outside 1Z q.threshold 1_000_000_000_000_000Z };
    { code = 19Z; holds_ = outside 0Z q.degree 12Z }; { code = 20Z; holds_ = outside 0Z q.inner 1_000_000Z || outside 1Z q.width 1_000_000Z }; { code = 17Z; holds_ = bad_scale q.rings_scale } ]
