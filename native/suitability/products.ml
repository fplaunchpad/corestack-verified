(* Facts about products of two variables.

   Vox reads the product of two variables exactly only in a question about bits, or as
   unbounded numbers. [_bits] makes the question one about bits. *)

(* A column, a row, or a difference of two. *)
type place = {x : int | 0 <= x && x <= 1_000_000}
type step = {d : int | -1_000_000 <= d && d <= 1_000_000}

let (next @ total) (d : int) :
    {u : unit | (d + 1) * (d + 1) = d * d + d + d + 1 && 0 * d = 0 && (0 - d) * (0 - d) = d * d} =
  let _bits : {t : int | t = d land 0} = d land 0 in ()

let (small @ total) (d : place) : {u : unit | 0 <= d * d && d * d <= 1_000_000_000_000} =
  let _bits : {t : int | t = d land 0} = d land 0 in ()

let rec (exact_up @ total) (d : place) :
    {u : unit | Bigint.equal (Bigint.of_int (d * d)) (Bigint.mul (Bigint.of_int d) (Bigint.of_int d))} =
  next d; small d;
  if d = 0 then next 0 else begin exact_up (d - 1); next (d - 1); small (d - 1) end
[@@decreases let d : int = d in d]

(* The square of a difference is the number that it should be. *)
let (exact @ total) (d : step) :
    {u : unit | Bigint.equal (Bigint.of_int (d * d)) (Bigint.mul (Bigint.of_int d) (Bigint.of_int d))
      && 0 <= d * d && d * d <= 1_000_000_000_000} =
  if 0 <= d then begin exact_up d; small d end
  else begin next d; exact_up (0 - d); small (0 - d) end

(* A longer step has a larger square. *)
let (grows @ total) (a : place) (b : {b : place | a <= b}) : {u : unit | a * a <= b * b} =
  exact a; exact b

(* Going from [x] to the right, column [c] gains on every column to its left. *)
let (right @ total) (x : place) (z : {z : place | x <= z}) (i : place) (c : {c : place | i <= c}) :
    {u : unit | (z - c) * (z - c) - (z - i) * (z - i) <= (x - c) * (x - c) - (x - i) * (x - i)} =
  exact (z - c); exact (z - i); exact (x - c); exact (x - i)

(* Going to the left, on every column to its right. *)
let (left @ total) (x : place) (z : {z : place | z <= x}) (i : place) (c : {c : place | c <= i}) :
    {u : unit | (z - c) * (z - c) - (z - i) * (z - i) <= (x - c) * (x - c) - (x - i) * (x - i)} =
  exact (z - c); exact (z - i); exact (x - c); exact (x - i)

(* A weight times a label or a score. *)
let (weighted @ total) (w : {w : int | 0 <= w && w <= 100}) (s : {s : int | 0 <= s && s <= 1_000_000}) :
    {u : unit | 0 <= w * s && w * s <= 100_000_000} =
  let _bits : {t : int | t = w land 0} = w land 0 in ()

(* Taking a product apart. *)
let (one_more @ total) (w : int) (s : int) : {u : unit | w * s = (w - 1) * s + s && 0 * s = 0} =
  let _bits : {t : int | t = w land 0} = w land 0 in ()

let (together @ total) (a : int) (b : int) (s : int) : {u : unit | a * s + b * s = (a + b) * s} =
  let _bits : {t : int | t = a land 0} = a land 0 in ()

type score = {s : int | 0 <= s && s <= 1_000_000}

(* The larger score has the larger product. *)
let rec (larger_score @ total) (w : {w : int | 0 <= w && w <= 100}) (s : score) (t : {t : score | s <= t}) :
    {u : unit | w * s <= w * t} =
  one_more w s; one_more w t; weighted w s; weighted w t;
  if w = 0 then () else begin weighted (w - 1) s; weighted (w - 1) t; larger_score (w - 1) s t end
[@@decreases let w : int = w in w]

(* Weights that add up to 100. *)
let (hundred @ total) (w : int) (s : int) : {u : unit | w <> 100 || w * s = 100 * s} =
  let _bits : {t : int | t = w land 0} = w land 0 in ()
