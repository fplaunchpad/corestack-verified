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

(* {1 Finding it} *)

type power_ = { e : int; g : int }
type power = {p : power_ | is_tenth_power p.e p.g}

let powers : (int, power) Hashtbl.t = Hashtbl.create 64

(* The power of a step, worked out once in a run. Floating point gives a number, and it is looked at whether that one or
   one of its neighbours is right. This has been so for all 2,701 steps. *)
let tenth (e : int) : {g : int | is_tenth_power e g} =
  let work (_ : unit) : {g : int | is_tenth_power e g} =
    let g = int_of_float (1e6 *. (10. ** (float_of_int e /. 1000.))) in
    if is_tenth_power e g then g else if is_tenth_power e (g + 1) then g + 1
    else if is_tenth_power e (g - 1) then g - 1 else failwith "no power of ten" in
  match Hashtbl.find_opt powers e with
  | Some p when p.e = e -> p.g
  | _ -> let g = work () in let p : power = { e; g } in Hashtbl.add powers e p; g

(* The first step from 0 to 2700 that is enough. *)
let find (s : sums) : {l : limit | is_limit s l} =
  let rec go (a : {a : int | 0 <= a && a <= 2700}) (b : {b : int | a <= b && b <= 2700})
      (before : {p : int | a = 0 || (is_tenth_power (a - 1) p && not (deviates_at_most s p))})
      (step : {p : int | is_tenth_power b p && (b = 2700 || deviates_at_most s p)}) : {l : limit | is_limit s l} =
    if a = b then begin
      let l = { k = 3000 - a; step; before } in
      ghost_ (is_limit_def s l);
      l
    end else begin
      let m = a + Int.Refined.div (b - a) 2 in
      let g = tenth m in
      if deviates_at_most s g then go a m before g else go (m + 1) b g step
    end in
  go 0 2700 0 (tenth 2700)
