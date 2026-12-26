(* Products and quotients of numbers that are not negative.

   Vox knows nothing about the product of two variables. Here it is defined by
   repeated addition, and the quotient by repeated subtraction. The code that
   ships doubles and halves, and is proved to give the same numbers. *)

(* {1 Specification} *)

let[@def] rec times (x : int) (y : int) =
  if 0 < y then times x (y - 1) + x else 0
[@@decreases let y : int = y in if 0 < y then y else 0]

(* [n / m], rounded down. *)
let[@def] rec over (n : int) (m : int) =
  if 0 < m && m <= n then 1 + over (n - m) m else 0
[@@decreases let n : int = n in let m : int = m in if 0 < m && m <= n then n else 0]

(* {1 Bounds} In both ranges a product stays below 2^62. *)

(* Factors for rain and retention. *)
type short = {x : int | 0 <= x && x <= 250_000_000}

(* Depths of water, and areas. *)
type depth = {p : int | 0 <= p && p <= 2_000_000}

type size = {y : int | 0 <= y && y <= 2_000_000_000_000}

let rec (small @ total) (x : short) (y : {y : int | 0 <= y && y <= 10_000_000}) :
    {u : unit | 0 <= times x y && times x y <= 250_000_000 * y} =
  times_def x y;
  if y = 0 then () else small x (y - 1)
[@@decreases let y : int = y in y]

let rec (large @ total) (x : depth) (y : size) :
    {u : unit | 0 <= times x y && times x y <= 2_000_000 * y} =
  times_def x y;
  if y = 0 then () else large x (y - 1)
[@@decreases let y : int = y in y]

(* {1 Laws}  Those that hold for wrapped numbers too have no bounds. *)

let rec (split @ total) (x : int) (y : size) (z : size) :
    {u : unit | times x (y + z) = times x y + times x z} =
  times_def x (y + z); times_def x z;
  if z = 0 then () else split x y (z - 1)
[@@decreases let z : int = z in z]

let rec (left @ total) (x : int) (w : int) (y : size) :
    {u : unit | times (x + w) y = times x y + times w y} =
  times_def (x + w) y; times_def x y; times_def w y;
  if y = 0 then () else left x w (y - 1)
[@@decreases let y : int = y in y]

let rec (zero_left @ total) (y : size) : {u : unit | times 0 y = 0} =
  times_def 0 y;
  if y = 0 then () else zero_left (y - 1)
[@@decreases let y : int = y in y]

let rec (one_left @ total) (y : size) : {u : unit | times 1 y = y} =
  times_def 1 y;
  if y = 0 then () else one_left (y - 1)
[@@decreases let y : int = y in y]

let rec (swap @ total) (x : size) (y : size) : {u : unit | times x y = times y x} =
  times_def x y;
  if y = 0 then zero_left x
  else begin
    swap x (y - 1);
    left (y - 1) 1 x;
    one_left x
  end
[@@decreases let y : int = y in y]

let (more_short @ total) (x : short) (w : {w : short | x <= w})
    (y : {y : int | 0 <= y && y <= 10_000_000}) : {u : unit | times x y <= times w y} =
  left x (w - x) y; small x y; small (w - x) y

let rec (more_depth @ total) (x : depth) (w : {w : depth | x <= w}) (y : size) :
    {u : unit | times x y <= times w y} =
  times_def x y; times_def w y;
  if y = 0 then () else begin
    more_depth x w (y - 1); large x (y - 1); large w (y - 1)
  end
[@@decreases let y : int = y in y]

let (longer @ total) (x : short) (y : {y : int | 0 <= y && y <= 10_000_000})
    (z : {z : int | y <= z && z <= 10_000_000}) : {u : unit | times x y <= times x z} =
  split x y (z - y); small x y; small x (z - y)

(* A quotient is at most [p] when the number is at most [p] times the divisor. *)
let rec (over_most @ total) (n : {n : int | 0 <= n && n <= 4_000_000_000_000_000_000})
    (m : {m : size | 0 < m}) (p : {p : depth | n <= times p m}) :
    {u : unit | 0 <= over n m && over n m <= p} =
  over_def n m;
  if n < m then ()
  else if p = 0 then zero_left m
  else begin
    left (p - 1) 1 m; one_left m;
    over_most (n - m) m (p - 1)
  end
[@@decreases let p : int = p in p]

(* Taking [k] times the divisor off the number takes [k] off the quotient. *)
let rec (over_add @ total) (n : {n : int | 0 <= n && n <= 4_000_000_000_000_000_000})
    (m : {m : size | 0 < m}) (k : {k : depth | times k m <= n}) :
    {u : unit | over n m = k + over (n - times k m) m} =
  if k = 0 then zero_left m
  else begin
    left (k - 1) 1 m; one_left m; large (k - 1) m;
    over_def n m;
    over_add (n - m) m (k - 1)
  end
[@@decreases let k : int = k in k]

(* {1 Code} *)

(* Multiplies by halving [y]. *)
let rec (mul @ total) (x : short) (y : {y : int | 0 <= y && y <= 10_000_000}) :
    {t : int | t = times x y} =
  ghost_ (times_def x y);
  if y = 0 then 0
  else begin
    let h = Int.Refined.div y 2 in
    let t = mul x h in
    ghost_ (split x h h; split x (h + h) 1; times_def x 1; times_def x 0);
    if y = h + h then t + t else t + t + x
  end
[@@decreases let y : int = y in y]

let rec (mul_area @ total) (x : size) (y : depth) : {t : int | t = times x y} =
  ghost_ (times_def x y);
  if y = 0 then 0
  else begin
    let h = Int.Refined.div y 2 in
    let t = mul_area x h in
    ghost_ (split x h h; split x (h + h) 1; times_def x 1; times_def x 0);
    if y = h + h then t + t else t + t + x
  end
[@@decreases let y : int = y in y]

type division = #{ q : int; r : int }

(* Divides by halving [n]. [p] bounds the quotient. *)
let rec (divide @ total) (n : {n : int | 0 <= n && n <= 4_000_000_000_000_000_000})
    (m : {m : size | 0 < m}) (p : {p : depth | n <= times p m}) :
    {d : division | d.#q = over n m && d.#r = n - times (over n m) m
      && 0 <= d.#q && d.#q <= p && 0 <= d.#r && d.#r < m} =
  ghost_ (over_most n m p; over_def n m; zero_left m);
  if n < m then #{ q = 0; r = n }
  else begin
    let h = Int.Refined.div n 2 in
    let #{ q; r } = divide h m p in
    let l = n - (h + h) + r + r in
    ghost_ (large q m; over_add n m q; over_add (n - times q m) m q;
            left q q m; left (q + q) 1 m; one_left m;
            over_def l m; over_def (l - m) m);
    if l < m then #{ q = q + q; r = l } else #{ q = q + q + 1; r = l - m }
  end
[@@decreases let n : int = n in n]
