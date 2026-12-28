(* Rounding and sums in numbers without a bound, and the number that means missing. *)

(* [M] of the rule. Any other number is present. *)
let[@def transparent] present (v : int) = v <> -1_000_000_000_000

(* A function from places to numbers: a series, a column of a table, or what is worked out for a place. *)
type series = int -> int

module R = struct
  open Bigint

  (* [a / b], rounded to the nearest whole number, a half up: a / b + 1/2, rounded down. *)
  let[@def] r (a : t) (b : t) : t = (of_int 2 * a + b) / (of_int 2 * b)

  (* It is the largest whole number that is at most a / b + 1/2: all numbers are taken times 2b. *)
  let (says @ total) (a : t) (b : {b : t | of_int 0 < b}) :
      {u : unit | of_int 2 * r a b * b <= of_int 2 * a + b && of_int 2 * a + b < of_int 2 * (r a b + of_int 1) * b} = r_def a b

  let (largest @ total) (a : t) (b : {b : t | of_int 0 < b}) (q : {q : t | of_int 2 * q * b <= of_int 2 * a + b}) : {u : unit | q <= r a b} =
    says a b; let p = r a b in if q <= p then () else ()

  let (only @ total) (a : t) (b : {b : t | of_int 0 < b}) (q : {q : t | of_int 2 * q * b <= of_int 2 * a + b && of_int 2 * a + b < of_int 2 * q * b + of_int 2 * b}) :
      {u : unit | q = r a b} =
    says a b; let p = r a b in if p < q then () else if q < p then () else ()

  (* A quotient between two whole numbers stays between them. *)
  let (within @ total) (low : t) (high : t) (a : t) (b : {b : t | of_int 0 < b && low * b <= a && a <= high * b}) : {u : unit | low <= r a b && r a b <= high} =
    says a b; let p = r a b in if p < low then () else if high < p then () else ()

  (* The same quotient when both numbers are taken [k] times. *)
  let (scaled @ total) (a : t) (b : {b : t | of_int 0 < b}) (k : {k : t | of_int 0 < k}) : {u : unit | r (k * a) (k * b) = r a b} =
    says a b; let q = r a b in
    let _ : {u : unit | of_int 2 * q * (k * b) = k * (of_int 2 * q * b)} = () in
    let _ : {u : unit | of_int 0 <= k * (of_int 2 * a + b - of_int 2 * q * b)} = () in
    let _ : {u : unit | of_int 0 < k * (of_int 2 * q * b + of_int 2 * b - of_int 2 * a - b)} = () in
    only (k * a) (k * b) q
end

(* The number as an [int]. Laws show for each figure that it is one, so 0 is never taken for a larger one. *)
let[@def] whole (v : Bigint.t) : int = match Bigint.to_int_opt v with Some v -> v | None -> 0

let (whole_says @ total) (v : {v : Bigint.t | Bigint.( <= ) (-4_611_686_018_427_387_904Z) v && Bigint.( <= ) v 4_611_686_018_427_387_903Z}) :
    {u : unit | Bigint.of_int (whole v) = v} = whole_def v

(* The quotient of two numbers of 63 bits. *)
let (divide @ total) (a : {a : int | -2_000_000_000_000_000_000 <= a && a <= 2_000_000_000_000_000_000}) (b : Rounding.divisor) :
    {q : int | q = whole (R.r (Bigint.of_int a) (Bigint.of_int b))} =
  let q = Rounding.divide Rounding.Nearest a b in
  ghost_ (Rounding.rounds_def Rounding.Nearest a b q; Rounding.Exact.nearest_def a b q; R.only (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int q); whole_def (Bigint.of_int q));
  q

(* {1 plus}  Over the places from [i] up to, and without, [n]. *)

let[@def] rec gaps (f : series @ total stateless) (i : int) (n : int) =
  if i < n then gaps f i (n - 1) + (if present (f (n - 1)) then 0 else 1) else 0
[@@decreases let n : int = n in let i : int = i in if i < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int i) else 0Z]

let[@def] rec sum (f : series @ total stateless) (i : int) (n : int) : Bigint.t =
  if i < n then Bigint.add (sum f i (n - 1)) (Bigint.of_int (f (n - 1))) else 0Z
[@@decreases let n : int = n in let i : int = i in if i < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int i) else 0Z]

let[@def] plus (f : series @ total stateless) (i : int) (n : int) = if gaps f i n = 0 then whole (sum f i n) else -1_000_000_000_000

(* {2 Laws} *)

type wide = {n : int | -1_000_000_000_000 <= n && n <= 1_000_000_000_000}

let rec (gaps_range @ total) (f : series @ total stateless) (i : wide) (n : {n : wide | i <= n}) : {u : unit | 0 <= gaps f i n && gaps f i n <= n - i} =
  gaps_def f i n; if i = n then () else gaps_range f i (n - 1)
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (gap_stays @ total) (f : series @ total stateless) (i : wide) (k : {k : wide | i <= k && 0 < gaps f i k}) (n : {n : wide | k <= n}) : {u : unit | 0 < gaps f i n} =
  gaps_def f i n; gaps_range f i n; if k = n then () else begin gap_stays f i k (n - 1); gaps_range f i (n - 1) end
[@@decreases let n : int = n in let k : int = k in n - k]

(* No gap, no missing value. *)
let rec (all_there @ total) (f : series @ total stateless) (i : wide) (n : {n : wide | gaps f i n = 0}) (k : {k : int | i <= k && k < n}) : {u : unit | present (f k)} =
  gaps_def f i n; gaps_range f i (n - 1); if k = n - 1 then () else all_there f i (n - 1) k
[@@decreases let n : int = n in let k : int = k in n - k]

(* A gap is a missing value. *)
let rec (gap @ total) (f : series @ total stateless) (i : wide) (n : {n : wide | gaps f i n <> 0}) : {k : int | i <= k && k < n && not (present (f k))} =
  gaps_def f i n; if present (f (n - 1)) then gap f i (n - 1) else n - 1
[@@decreases let n : int = n in let i : int = i in if i < n then n - i else 0]

(* Values from [low] to [high] add up to between so many times each. *)
let rec (sum_within @ total) (f : series @ total stateless) (low : int) (high : int) (i : wide) (n : {n : wide | i <= n})
    (each : ((k : {k : int | i <= k && k < n}) -> {u : unit | low <= f k && f k <= high}) @ total) :
    {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.of_int low) (Bigint.of_int (n - i))) (sum f i n) && Bigint.( <= ) (sum f i n) (Bigint.mul (Bigint.of_int high) (Bigint.of_int (n - i)))} =
  sum_def f i n; if i = n then () else begin each (n - 1); sum_within f low high i (n - 1) (fun k -> each k) end
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (same_plus @ total) (f : series @ total stateless) (g : series @ total stateless) (i : int) (n : int)
    (same : ((k : {k : int | i <= k && k < n}) -> {u : unit | f k = g k}) @ total) : {u : unit | gaps f i n = gaps g i n && sum f i n = sum g i n && plus f i n = plus g i n} =
  gaps_def f i n; gaps_def g i n; sum_def f i n; sum_def g i n; plus_def f i n; plus_def g i n;
  if i < n then begin same (n - 1); same_plus f g i (n - 1) (fun k -> same k) end else ()
[@@decreases let n : int = n in let i : int = i in if i < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int i) else 0Z]

(* {2 Code} *)

let rec (add_up @ total) (f : series @ total stateless) (g : ((i : int) -> {v : int | v = f i}) @ total) (i : wide) (n : {n : wide | i <= n}) (k : {k : wide | i <= k && k <= n})
    (s : {s : Bigint.t | s = sum f i k && gaps f i k = 0}) : {t : int | t = plus f i n} =
  if k = n then begin ghost_ (plus_def f i n); whole s end
  else begin
    let v = g k in
    ghost_ (gaps_def f i (k + 1); sum_def f i (k + 1));
    if v = -1_000_000_000_000 then begin ghost_ (gap_stays f i (k + 1) n; plus_def f i n); -1_000_000_000_000 end
    else add_up f g i n (k + 1) (Bigint.add s (Bigint.of_int v))
  end
[@@decreases let k : int = k in let n : int = n in n - k]

let (plus_of @ total) (f : series @ total stateless) (g : ((i : int) -> {v : int | v = f i}) @ total) (i : wide) (n : {n : wide | i <= n}) : {t : int | t = plus f i n} =
  ghost_ (sum_def f i i; gaps_def f i i);
  add_up f g i n i 0Z
