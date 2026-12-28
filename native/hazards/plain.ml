(* The rule for a pixel a second time. The types and the names of the arguments are those of spec.ml, and nothing else of it:
   limits and the missing value are written out as numbers. The laws that join the two are in agree_z.ml, agree_years.ml and agree_scores.ml. *)

(* {1 Values}  The value of year [t], and -1,000,000,000,000 for a year without one. *)

let[@def] rec value (l : int list) (t : int) = match l with [] -> -1_000_000_000_000 | v :: later -> if t <= 1 then v else value later (t - 1)

let[@def transparent] missing (v : int) = v = -1_000_000_000_000

(* {1 Steps 1 to 4}  In numbers without a bound. *)

(* The present values of the years [a] to [b], from the last to the first. *)
let[@def] rec known (l : int list) (a : int) (b : int) : int list =
  if 1 <= a && a <= b then (if missing (value l b) then known l a (b - 1) else value l b :: known l a (b - 1)) else []
[@@decreases let a : int = a in let b : int = b in if 1 <= a && a <= b then b - a + 1 else 0]

open Bigint
let[@def] rec number (l : int list) : t = match l with [] -> 0Z | _ :: later -> 1Z + number later
let[@def] rec added (l : int list) : t = match l with [] -> 0Z | x :: later -> of_int x + added later

(* The squares of the differences of each two values: n times n times the variance is their sum. *)
let[@def] rec far (x : int) (l : int list) : t = match l with [] -> 0Z | y :: later -> (of_int x - of_int y) * (of_int x - of_int y) + far x later
let[@def] rec pairs (l : int list) : t = match l with [] -> 0Z | x :: later -> far x later + pairs later

(* n times the distance to the mean of the years [start] to [stop]. *)
let[@def] apart (known : int list) (x : int) : t = number known * of_int x - added known

(* n times the standard deviation is the root of [wide] / [narrow]. *)
let[@def] wide (spread : int) (known : int list) : t = match spread with 0 -> pairs known | _ -> number known * pairs known
let[@def] narrow (spread : int) (known : int list) : t = match spread with 0 -> 1Z | _ -> number known - 1Z

type year = Nothing_known | Hit | Usual | Between

(* What a year with the value [x] is. *)
let[@def] year_is (p : Spec.pixel) (x : int) : year =
  let e = of_int p.edge in let v = of_int x in
  if missing x then Nothing_known
  else match p.way with
    | 1 -> if v <= e then Usual else Hit
    | 2 -> if v >= e then Usual else Hit
    | 3 -> if v > e then Hit else if v < e && 0Z < v + e then Usual else Between
    | _ ->
      let l = known p.index p.start p.stop in
      if pairs l = 0Z then Nothing_known
      else
        let d = apart l x in
        let sides = compare (1_000_000Z * (d * d) * narrow p.spread l) (e * e * wide p.spread l) in
        if Stdlib.( < ) sides 0 then Usual else if Stdlib.( < ) 0 sides && 0Z < d then Hit else Between

(* [u] / [v] is a fraction that is at most n times the standard deviation, or at least that. *)
let[@def] at_most_sd (p : Spec.pixel) (u : t) (v : t) = let l = known p.index p.start p.stop in 0Z <= u && 0Z < v && u * u * narrow p.spread l <= v * v * wide p.spread l
let[@def] at_least_sd (p : Spec.pixel) (u : t) (v : t) = let l = known p.index p.start p.stop in 0Z <= u && 0Z < v && v * v * wide p.spread l <= u * u * narrow p.spread l

(* [k] is 1000 times the distance [d] over the standard deviation, a half up: for every such fraction, on both sides. *)
let[@def] z_near (p : Spec.pixel) (d : t) (k : int) (u : t) (v : t) =
  let k = of_int k in
  (not (at_most_sd p u v) || ((k < 1Z || (2Z * k - 1Z) * u <= 2000Z * d * v) && (-1Z < k || (~- (2Z * k) - 1Z) * u < ~- (2000Z * d) * v)))
  && (not (at_least_sd p u v) || ((k < 0Z || 2000Z * d * v < (2Z * k + 1Z) * u) && (0Z < k || ~- (2000Z * d) * v <= (1Z - 2Z * k) * u)))

(* The z of a year in the answer. *)
let[@def] z_says (p : Spec.pixel) (x : int) (k : int) (u : t) (v : t) =
  let l = known p.index p.start p.stop in
  if Stdlib.( <> ) p.way 0 || missing x || pairs l = 0Z then missing k else not (missing k) && z_near p (apart l x) k u v
