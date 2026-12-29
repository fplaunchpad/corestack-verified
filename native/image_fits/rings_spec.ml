(* Section 4 of rule_6.md: the slopes of the smoothed profile, the score, the flag and the distance. Definition, and also the code. The smoothed values are whole
   numbers over [under] of curve_spec.ml, and slopes and scores are whole numbers over 10 times that. *)
open Bigint
open Word_spec
open Frac_spec
open Asked_spec

let[@def] rec all_there (l : t option list) : bool = match l with [] -> true | v :: r -> (match v with Some _ -> all_there r | None -> false)
let[@def] rec ring_values (l : t option list) : t list = match l with [] -> [] | v :: r -> (match v with Some v -> v | None -> 0Z) :: ring_values r
(* The values of the polynomial [p] at the places from [i] on, [n] of them. *)
let[@def] rec smoothed (p : t list) (i : t) (n : t) : t list = if n <= 0Z then [] else Curve_spec.at p i :: smoothed p (i + 1Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* The slopes of the pieces, times 10. Two neighbours share a value. *)
let[@def] rec slopes (s : t list) : t list =
  match s with
  | [] -> []
  | a :: s1 ->
    (match s1 with
      | [] -> []
      | b :: s2 ->
        (match s2 with
          | [] -> [ 10Z * (b - a) ]
          | c :: s3 -> (match s3 with [] -> [ 5Z * (c - a) ] | d :: _ -> 3Z * d + c - b - 3Z * a :: slopes s3)))
let[@def] rec behind_ (m : t list) (k : t) : t list = if k <= 0Z then m else match m with [] -> [] | _ :: r -> behind_ r (k - 1Z)

(* {1 The distance}  [m] are the slopes from piece [j] on, and [score] is score(k, j - 1). The last piece is not looked at. *)

type taken = { score : t; from_piece : t; to_piece : t }
let[@def] rec farthest (threshold : t) (k : t) (j : t) (score : t) (m : t list) : taken option =
  match m with
  | [] -> None
  | v :: r ->
    (match r with
      | [] -> None
      | _ :: _ ->
        let s = score - v in let later = farthest threshold k (j + 1Z) s r in
        if s < threshold then later else (match later with Some x -> if s <= x.score then later else Some { score = s; from_piece = k; to_piece = j } | None -> Some { score = s; from_piece = k; to_piece = j }))
(* Of two starts the first one, unless the second has a higher score. *)
let[@def] higher (x : taken option) (y : taken option) : taken option = match x, y with None, _ -> y | _, None -> x | Some v, Some w -> if v.score < w.score then y else x
let[@def] from_start (threshold : t) (m : t list) (k : t) : taken option = farthest threshold k k 0Z (behind_ m k)
let[@def] found (start : start) (threshold : t) (m : t list) : taken option =
  match start with
  | First -> from_start threshold m 0Z
  | Third -> from_start threshold m 2Z
  | Best -> higher (from_start threshold m 0Z) (higher (from_start threshold m 1Z) (from_start threshold m 2Z))

(* {1 The flag}  Some score(k, j) with k + 2 <= j <= k + 5 reaches the threshold. [m] are the slopes of piece k and those behind it, and [i] is j - k. *)

let[@def] rec falls (threshold : t) (i : t) (score : t) (m : t list) : bool = match m with [] -> false | v :: r -> let s = score - v in (2Z <= i && i <= 5Z && threshold <= s) || falls threshold (i + 1Z) s r
let[@def] impact (threshold : t) (m : t list) : bool = falls threshold 0Z 0Z m || falls threshold 0Z 0Z (behind_ m 1Z) || falls threshold 0Z 0Z (behind_ m 2Z)

(* {1 The answer}  Distance, reason, flag and score. *)

let[@def] smaller (v : t) (w : t) : t = if v < w then v else w
let[@def] rings_figures (q : rings) : t option list =
  if not (all_there q.profile) then [ None; Some 1Z; None; None ]
  else
    let l = ring_values q.profile in let n = Curve_spec.long l in let c = Curve_spec.stage l n (smaller q.degree (n - 1Z)) in
    let m = slopes (smoothed c.Curve_spec.best 0Z n) in let low = 10Z * c.Curve_spec.under in let bar = q.threshold * low in
    let yes = Some (if impact bar m then 1Z else 0Z) in
    match found q.start bar m with
    | None -> [ None; Some 2Z; yes; None ]
    | Some x -> [ Some (q.inner + 3Z * q.width * (x.to_piece + 1Z)); Some 0Z; yes; Some (rounded { top = x.score; low } q.rings_scale) ]
