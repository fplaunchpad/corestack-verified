(* Products of numbers with 16 decimal places, in machine numbers. The code of [Air.saturation]. *)
open Product

(* {1 Laws of products} *)

module Order = struct
  open Bigint
  type whole = {x : t | 0Z <= x}
  let (larger @ total) (x : whole) (a : t) (b : {b : t | a <= b}) : {u : unit | x * a <= x * b} = ()
  let (within @ total) (x : whole) (y : whole) (a : {a : t | x <= a}) (b : {b : t | y <= b}) : {u : unit | 0Z <= x * y && x * y <= a * b} =
    larger x y b; larger b x a

  (* The product of numbers in two parts. *)
  let (parts @ total) (a : t) (b : t) (c : t) (d : t) (m : t) :
      {u : unit | (a * m + b) * (c * m + d) = a * c * (m * m) + (a * d + b * c) * m + b * d} =
    ghost_ (
      let x = a * m in let y = c * m in
      let _ : {u : unit | (x + b) * (y + d) = x * y + x * d + b * y + b * d} = () in
      let _ : {u : unit | x * y = a * c * (m * m)} = () in
      let _ : {u : unit | x * d = a * d * m} = () in
      let _ : {u : unit | b * y = b * c * m} = () in
      ())

  (* A quotient is found by its remainder. *)
  let (only @ total) (n : t) (d : {d : t | 0Z < d}) (q : {q : t | d * q <= n && n < d * q + d}) : {u : unit | n / d = q} =
    let p = n / d in
    let _ : {u : unit | d * p <= n && n < d * p + d} = () in
    if p < q then larger d (p + 1Z) q else if q < p then larger d (q + 1Z) p else ()

  (* Dividing by [m] and then by [k] is dividing by [k m]. *)
  let (twice @ total) (n : t) (m : {m : t | 0Z < m}) (k : {k : t | 0Z < k}) (p : {p : t | p = n / m}) (q : {q : t | k * q <= p && p < k * q + k}) : {u : unit | n / (k * m) = q} =
    let _ : {u : unit | p * m <= n && n < p * m + m} = () in
    larger m (k * q) p; larger m (p + 1Z) (k * q + k);
    let _ : {u : unit | m * (k * q) = k * m * q && m * (k * q + k) = k * m * q + k * m && 0Z < k * m} = () in
    only n (k * m) q

  (* The quotient of [n k k] by [d], one half of its places after the other. *)
  let (long @ total) (n : t) (k : whole) (d : {d : t | 0Z < d}) (q : t) (r : {r : t | n * k = d * q + r}) (p : t) (s : {s : t | r * k = d * p + s && 0Z <= s && s < d}) :
      {u : unit | n * k * k / d = q * k + p} =
    let _ : {u : unit | n * k * k = d * q * k + r * k} = () in
    let _ : {u : unit | d * (q * k + p) = d * q * k + d * p} = () in
    only (n * k * k) d (q * k + p)
end

type factor = {a : int | 0 <= a && a <= 100_000_000_000_000_000}

let[@def] product (a : int) (b : int) : Bigint.t = Bigint.mul (Bigint.of_int a) (Bigint.of_int b)

(* {1 Code} *)

let (mul @ total) (a : factor) (b : factor) :
    {p : int | 0 <= p && Bigint.of_int p = Bigint.div (product a b) 10_000_000_000_000_000Z} =
  let a1 = Int.Refined.div a 100_000_000 in let a0 = Int.Refined.rem a 100_000_000 in
  let b1 = Int.Refined.div b 100_000_000 in let b0 = Int.Refined.rem b 100_000_000 in
  ghost_ (
    let small (x : {x : int | 0 <= x && x <= 1_000_000_000}) (y : {y : int | 0 <= y && y <= 1_000_000_000}) :
        {u : unit | fits x y && Bigint.( <= ) 0Z (product x y) && Bigint.( <= ) (product x y) 1_000_000_000_000_000_000Z} =
      fits_def x y; product_def x y; Order.within (Bigint.of_int x) (Bigint.of_int y) 1_000_000_000Z 1_000_000_000Z in
    small a1 b1; small a1 b0; small a0 b1; small a0 b0;
    product_def a1 b1; product_def a1 b0; product_def a0 b1; product_def a0 b0;
    Order.larger (Bigint.of_int a1) (Bigint.of_int b0) 100_000_000Z; Order.larger (Bigint.of_int b1) (Bigint.of_int a0) 100_000_000Z;
    Order.within (Bigint.of_int a0) (Bigint.of_int b0) 100_000_000Z 100_000_000Z);
  let high = times a1 b1 in
  let low = times a0 b0 in
  let middle = times a1 b0 + times a0 b1 + Int.Refined.div low 100_000_000 in
  let p = high + Int.Refined.div middle 100_000_000 in
  ghost_ (product_def a b; Order.parts (Bigint.of_int a1) (Bigint.of_int a0) (Bigint.of_int b1) (Bigint.of_int b0) 100_000_000Z;
    let n = product a b in
    let r = Bigint.sub n (Bigint.mul (Bigint.of_int p) 10_000_000_000_000_000Z) in
    let _ : {u : unit | Bigint.( <= ) 0Z r && Bigint.( < ) r 10_000_000_000_000_000Z} = () in
    ());
  p

(* A product with a factor of at most [m] is at most the part [m] of the other factor. *)
let (mul_most @ total) (a : factor) (b : factor) (m : {m : factor | b <= m}) (p : {p : int | Bigint.of_int p = Bigint.div (product a b) 10_000_000_000_000_000Z}) :
    {u : unit | Bigint.( <= ) (Bigint.mul 10_000_000_000_000_000Z (Bigint.of_int p)) (Bigint.mul (Bigint.of_int a) (Bigint.of_int m))} =
  product_def a b; Order.larger (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int m)

(* [n] times [k] twice, over [d], where [n k k] would be no machine number. *)
let (long @ total) (n : natural) (k : {k : natural | fits n k}) (d : {d : int | 0 < d && fits d k})
    (most : {m : natural | m <= 4_600_000_000_000_000_000 && Bigint.( <= ) (Bigint.mul (product n k) (Bigint.of_int k)) (product d m)} @ ghost) :
    {q : int | 0 <= q && q <= most && Bigint.of_int q = Bigint.div (Bigint.mul (product n k) (Bigint.of_int k)) (Bigint.of_int d)} =
  let a = times n k in
  let q = Int.Refined.div a d in let r = Int.Refined.rem a d in
  ghost_ (fits_def d k; fits_def r k; product_def n k; product_def d most; product_def r k;
    Order.within (Bigint.of_int r) (Bigint.of_int k) (Bigint.of_int d) (Bigint.of_int k));
  let b = times r k in
  let p = Int.Refined.div b d in
  ghost_ (
    let s = Int.Refined.rem b d in
    let bn = Bigint.of_int n in let bk = Bigint.of_int k in let bd = Bigint.of_int d in
    let bq = Bigint.of_int q in let bp = Bigint.of_int p in
    let _ : {u : unit | Bigint.of_int a = Bigint.add (Bigint.mul bd bq) (Bigint.of_int r)} = () in
    let _ : {u : unit | Bigint.of_int b = Bigint.add (Bigint.mul bd bp) (Bigint.of_int s)} = () in
    Order.long bn bk bd bq (Bigint.of_int r) bp (Bigint.of_int s);
    let all = Bigint.add (Bigint.mul bq bk) bp in
    let bm = Bigint.of_int most in
    let _ : {u : unit | Bigint.( <= ) (Bigint.mul bd all) (Bigint.mul bd bm)} = () in
    if Bigint.( < ) bm all then Order.larger bd (Bigint.add bm 1Z) all;
    fits_def q k);
  times q k + p
