(* The limit that depends on the relief: there is one, and code that finds it. *)
open Landforms_spec
open Ring

module Powers = struct
  open Bigint
  let (product @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | a <= b}) (c : {c : Bigint.t | 0Z <= c})
      (d : {d : Bigint.t | c <= d}) : {u : unit | 0Z <= a * c && a * c <= b * d} =
    let _ : {u : unit | 0Z <= a * c} = () in
    let _ : {u : unit | a * c <= b * c} = () in
    let _ : {u : unit | b * c <= b * d} = () in
    ()
end

let rec (base_grows @ total) (a : {a : Bigint.t | 0 <= Bigint.compare a 0Z}) (b : {b : Bigint.t | Bigint.compare a b <= 0})
    (n : {n : int | 0 <= n}) :
    {u : unit | 0 <= Bigint.compare (raised a n) 0Z && Bigint.compare (raised a n) (raised b n) <= 0} =
  raised_def a n; raised_def b n;
  if n = 0 then () else begin base_grows a b (n - 1); Powers.product (raised a (n - 1)) (raised b (n - 1)) a b end
[@@decreases let n : int = n in n]

let rec (ten_grows @ total) (m : {m : int | 0 <= m}) (n : {n : int | m <= n}) :
    {u : unit | 0 <= Bigint.compare (raised 10Z m) 0Z && Bigint.compare (raised 10Z m) (raised 10Z n) <= 0} =
  raised_def 10Z n;
  if n = m then base_grows 10Z 10Z m else ten_grows m (n - 1)
[@@decreases let n : int = n in let m : int = m in n - m]

(* A later step has no smaller power of ten. *)
let (steps_grow @ total) (d : {d : int | 0 <= d && d <= 3000}) (e : {e : int | d <= e && e <= 3000})
    (g : {g : int | is_tenth_power d g}) (h : {h : int | is_tenth_power e h}) : {u : unit | g <= h} =
  is_tenth_power_def d g; is_tenth_power_def e h; ten_grows (6000 + d) (6000 + e);
  Exact.between_def (raised (Bigint.of_int g) 1000) (raised 10Z (6000 + d)) (raised (Bigint.add (Bigint.of_int g) 1Z) 1000);
  Exact.between_def (raised (Bigint.of_int h) 1000) (raised 10Z (6000 + e)) (raised (Bigint.add (Bigint.of_int h) 1Z) 1000);
  if h < g then base_grows (Bigint.add (Bigint.of_int h) 1Z) (Bigint.of_int g) 1000 else ()

module Wider = struct
  open Bigint
  let (also @ total) (n : {n : Bigint.t | 0Z <= n}) (v : Bigint.t) (g : {g : int | Exact.deviates_at_most n v g})
      (h : {h : int | of_int g <= of_int h}) : {u : unit | Exact.deviates_at_most n v h} =
    Exact.deviates_at_most_def n v g; Exact.deviates_at_most_def n v h;
    let a : {a : Bigint.t | a = of_int g - 1_000_000Z} = of_int g - 1_000_000Z in
    let b : {b : Bigint.t | b = of_int h - 1_000_000Z} = of_int h - 1_000_000Z in
    Powers.product (100Z * n) (100Z * n) a b;
    Exact.square_def (100Z * n * a); Exact.square_def (100Z * n * b);
    Squares.grow (100Z * n * a) (100Z * n * b)
end

(* The heights have one limit. *)
let (one_limit @ total) (s : Measure.counted) (a : {l : limit | is_limit s l}) (b : {l : limit | is_limit s l}) :
    {u : unit | a.k = b.k} =
  let (not_more @ total) (a : {l : limit | is_limit s l}) (b : {l : limit | is_limit s l}) : {u : unit | b.k <= a.k} =
    is_limit_def s a; is_limit_def s b;
    if a.k < b.k then begin
      steps_grow (3000 - b.k) (2999 - a.k) b.step a.before;
      deviates_at_most_def s b.step; deviates_at_most_def s a.before;
      Wider.also s.n (spread s) b.step a.before
    end else () in
  not_more a b; not_more b a

(* {1 Finding it}  The numbers come from ordinary code and are checked here. *)

let (check_limit @ total) (s : sums) (l : limit) : {b : bool | b = is_limit s l} = is_limit s l

let tenths : (int, int) Hashtbl.t = Hashtbl.create 64

(* The power of a step is worked out once in a run. *)
let tenth (e : int) =
  match Hashtbl.find_opt tenths e with
  | Some g -> g
  | None ->
    let g = int_of_float (1e6 *. (10. ** (float_of_int e /. 1000.))) in
    let g = if is_tenth_power e g then g else if is_tenth_power e (g + 1) then g + 1 else g - 1 in
    Hashtbl.add tenths e g; g

let find (s : sums) : limit =
  (* the first step from 0 to 2700 that is enough *)
  let rec go a b = if a >= b then a else let m = (a + b) / 2 in if deviates_at_most s (tenth m) then go a m else go (m + 1) b in
  let e = go 0 2700 in
  let k = 3000 - e in
  if 300 <= k && k <= 3000 then { k; step = tenth e; before = (if e = 0 then 0 else tenth (e - 1)) } else failwith "limit"
