(* The z-score of a value, compared with whole numbers and rounded, without a root.

   z is a sqrt(top) / sqrt(bottom) with a = n x - s. Both sides of a comparison are squared, and keep their sign. *)
open Bigint

type scale = { n : t; s : t; top : t; bottom : t }

let[@def] is_scale (z : scale) = 0Z < z.top && 0Z < z.bottom

let[@def] away (z : scale) (x : int) = z.n * of_int x - z.s

(* The square of [v] with the sign of [v]. It grows with [v]. *)
let[@def] signed (v : t) = if v < 0Z then ~- (v * v) else v * v

(* 1000 z > edge, for an edge above 0 *)
let[@def] above (z : scale) (x : int) (edge : int) = of_int edge * of_int edge * z.bottom < signed (1000Z * away z x) * z.top

(* - edge < 1000 z < edge *)
let[@def] between (z : scale) (x : int) (edge : int) =
  let limit = of_int edge * of_int edge * z.bottom in let v = signed (1000Z * away z x) * z.top in ~- limit < v && v < limit

(* k - 1/2 <= 1000 z < k + 1/2, with all sides doubled *)
let[@def] rounds_to (z : scale) (x : int) (k : int) =
  let v = signed (2000Z * away z x) * z.top in
  signed (2Z * of_int k - 1Z) * z.bottom <= v && v < signed (2Z * of_int k + 1Z) * z.bottom

(* {1 Laws of products} *)

type whole = {x : t | 0Z <= x}
let (larger @ total) (x : whole) (a : t) (b : {b : t | a <= b}) : {u : unit | x * a <= x * b} = ()
let (strictly @ total) (x : {x : t | 0Z < x}) (a : t) (b : {b : t | a < b}) : {u : unit | x * a < x * b} = larger x (a + 1Z) b

let (squares @ total) (a : whole) (b : {b : t | a <= b}) : {u : unit | a * a <= b * b} = larger a a b; larger b a b
let (squares_grow @ total) (a : whole) (b : {b : t | a < b}) : {u : unit | a * a < b * b} = squares (a + 1Z) b; larger a a (a + 1Z)

let (not_negative @ total) (a : t) : {u : unit | 0Z <= a * a} = if a < 0Z then larger (~- a) 0Z (~- a) else larger a 0Z a

(* {1 Roots}  The largest whole number whose square is at most [n]. *)

let[@def] is_root (n : t) (r : t) = 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z)

let rec (root_between @ total) (n : t) (low : {l : t | 0Z <= l && l * l <= n}) (high : {h : t | low < h && n < h * h}) : {r : t | is_root n r} =
  if high - low = 1Z then begin ghost_ (is_root_def n low); low end
  else
    let m = (low + high) / 2Z in
    if m * m <= n then root_between n m high else root_between n low m
[@@decreases high - low]

(* The same in machine numbers. *)
module Small = struct
  open! Stdlib
  let[@def] sq (a : int) = Bigint.mul (Bigint.of_int a) (Bigint.of_int a)

  type part = {a : int | 0 <= a && a <= 2_100_000_000}
  let[@inline] (square @ total) (a : part) : {s : int | Bigint.of_int s = sq a && 0 <= s} =
    ghost_ (sq_def a; not_negative (Bigint.of_int a); squares (Bigint.of_int a) 2_100_000_000Z; Product.fits_def a a); Product.times a a

  let rec (between @ total) (n : int) (low : {l : part | Bigint.( <= ) (sq l) (Bigint.of_int n)}) (high : {h : part | low < h && Bigint.( < ) (Bigint.of_int n) (sq h)}) :
      {r : int | is_root (Bigint.of_int n) (Bigint.of_int r)} =
    if high - low = 1 then begin ghost_ (sq_def low; sq_def high; is_root_def (Bigint.of_int n) (Bigint.of_int low)); low end
    else
      let m = low + Int.Refined.div (high - low) 2 in
      if square m <= n then between n m high else between n low m
  [@@decreases let l : int = low in let h : int = high in h - l]
end

let (root @ total) (n : whole) : {r : t | is_root n r} =
  let big () : {r : t | is_root n r} = ghost_ (larger (n + 1Z) 1Z (n + 1Z)); root_between n 0Z (n + 1Z) in
  match to_int_opt n with
  | Some small when Stdlib.( <= ) small 1_000_000_000_000 -> ghost_ (Small.sq_def 0; Small.sq_def 1_000_001); of_int (Small.between small 0 1_000_001)
  | Some small when Stdlib.( <= ) small 4_000_000_000_000_000_000 -> ghost_ (Small.sq_def 0; Small.sq_def 2_000_000_001); of_int (Small.between small 0 2_000_000_001)
  | _ -> big ()

(* {1 The rounding} *)

(* A scale of a spread that is not 0, and a value for which the answer fits in the numbers of the machine. *)
let[@def] sane (z : scale) (x : int) =
  is_scale z && z.top <= z.bottom && -1_000_000_000_000Z <= away z x && away z x <= 1_000_000_000_000Z

let (root_small @ total) (b : whole) (n : {n : t | n <= b * b}) (r : {r : t | is_root n r}) : {u : unit | r <= b} =
  is_root_def n r; if b < r then squares_grow b r else ()

(* The whole part of 4,000,000 a a top / bottom is not above that without the quotient. *)
let (no_larger @ total) (b : whole) (top : {v : t | 0Z < v}) (bottom : {d : t | top <= d}) : {u : unit | b * b * top / bottom <= b * b} =
  not_negative b; larger (b * b) top bottom;
  let n = b * b * top / bottom in
  let _ : {u : unit | n * bottom <= b * b * top} = () in
  if b * b < n then strictly bottom (b * b) n else ()

(* The z of a value, in thousandths. *)
let (thousandths @ total) (z : scale) (x : int) : {k : int | if sane z x then rounds_to z x k else of_int k = 0Z} =
  ghost_ (sane_def z x);
  if sane z x then begin
    let a = away z x in
    let b = if a < 0Z then ~- (2000Z * a) else 2000Z * a in
    ghost_ (is_scale_def z; not_negative b; larger z.top 0Z (b * b));
    let q = b * b * z.top in
    let n = q / z.bottom in
    let r = root n in
    let c = if a < 0Z && not (r * r = n && n * z.bottom = q) then r + 1Z else r in
    let k = if a < 0Z then ~- (c / 2Z) else (r + 1Z) / 2Z in
    ghost_ (no_larger b z.top z.bottom; root_small b n r; is_root_def n r);
    match to_int_opt k with
    | None -> 0
    | Some i ->
      ghost_ (rounds_to_def z x i; signed_def (2000Z * a); signed_def (2Z * k - 1Z); signed_def (2Z * k + 1Z);
        let _ : {u : unit | b * b = 2000Z * a * (2000Z * a)} = () in
        let _ : {u : unit | n * z.bottom <= q && q < n * z.bottom + z.bottom} = () in
        let low = 2Z * k - 1Z in let high = 2Z * k + 1Z in
        if 0Z <= a then begin
          squares (r + 1Z) high; larger z.bottom (n + 1Z) (high * high);
          if low < 0Z then begin not_negative low; larger z.bottom 0Z (low * low) end else begin squares low r; larger z.bottom (low * low) n end
        end
        else begin
          let j = c / 2Z in let far = 2Z * j + 1Z in let close = 2Z * j - 1Z in
          let _ : {u : unit | low = ~- far && high = ~- close && low * low = far * far && high * high = close * close} = () in
          squares c far;
          (if c = r then larger z.bottom n (far * far) else larger z.bottom (n + 1Z) (far * far));
          if close < 0Z then begin not_negative close; larger z.bottom 0Z (close * close) end
          else if c = r then begin squares_grow close r; strictly z.bottom (close * close) n end
          else begin
            squares close r; larger z.bottom (close * close) (r * r);
            if r * r < n then strictly z.bottom (r * r) n else ()
          end
        end);
      i
  end else 0
