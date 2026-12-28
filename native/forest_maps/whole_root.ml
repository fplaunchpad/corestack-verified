(* The largest whole number whose square is at most 625 m, found bit by bit from the highest, with sums and halves only. *)
module B = struct
  open Bigint
  (* 2 to the power [k]. *)
  let[@def] rec two (k : int) : Bigint.t = if Stdlib.( < ) 0 k then 2Z * two (Stdlib.( - ) k 1) else 1Z
  [@@decreases let k : int = k in if Stdlib.( < ) 0 k then k else 0]
  let[@def] square (x : t) = x * x
  (* What the program keeps for the root [d] so far, when bit [b] is the next one. *)
  let[@def] kept (x : t) (d : t) (b : t) (left : int) (twice : int) (bit : int) =
    0Z <= d && 0Z <= b && of_int bit = square b && of_int twice = 2Z * (d * b) && of_int left = x - square d && x < square (d + 2Z * b)
  let (halved @ total) (x : t) (d : t) (c : t) (left : int) (twice : int) (bit : int) (_k : {u : unit | kept x d (2Z * c) left twice bit}) :
      {u : unit | of_int bit = 4Z * square c && of_int twice = 2Z * (2Z * (d * c)) && square (d + 2Z * c) = square d + of_int twice + of_int bit && square d + of_int left = x} =
    kept_def x d (2Z * c) left twice bit; square_def (2Z * c); square_def c; square_def d; square_def (d + 2Z * c)
  let (after @ total) (d : t) (c : t) : {u : unit | 2Z * ((d + 2Z * c) * c) = 2Z * (d * c) + 4Z * square c && square (d + 2Z * c + 2Z * c) = square (d + 2Z * (2Z * c)) && 0Z <= square c} =
    square_def c; square_def (d + 2Z * c + 2Z * c); square_def (d + 2Z * (2Z * c))
  let (last @ total) (x : t) (d : t) (left : int) (twice : int) (bit : int) (_k : {u : unit | kept x d 1Z left twice bit}) :
      {u : unit | of_int bit = 1Z && of_int twice = 2Z * d && square (d + 1Z) = square d + of_int twice + of_int bit && square d + of_int left = x && x < square (d + 2Z)} =
    kept_def x d 1Z left twice bit; square_def 1Z; square_def d; square_def (d + 1Z)
end
open B

let rec (bits @ total) (x : Bigint.t @ ghost) (k : {k : int | 0 <= k && k <= 29}) (d : Bigint.t @ ghost) (left : {l : int | 0 <= l}) (twice : {t : int | 0 <= t && t <= 1_152_921_504_606_846_976})
    (bit : {b : int | 1 <= b && b <= 288_230_376_151_711_744 && kept x d (two k) left twice b}) :
    {v : int | 0 <= v && Bigint.( <= ) (square (Bigint.of_int v)) x && Bigint.( < ) x (square (Bigint.of_int (v + 1)))} =
  ghost_ (two_def k);
  let t = twice + bit in
  if k = 0 then begin
    ghost_ (last x d left twice bit ());
    if t <= left then Int.Refined.div twice 2 + 1 else Int.Refined.div twice 2 end
  else begin
    let c = ghost_ (two (k - 1)) in
    ghost_ (halved x d c left twice bit (); after d c);
    let half = Int.Refined.div twice 2 in let next = Int.Refined.div bit 4 in
    if t <= left then begin
      let e = ghost_ (Bigint.( + ) d (Bigint.( * ) 2Z c)) in
      ghost_ (kept_def x e c (left - t) (half + bit) next; kept_def x d (two k) left twice bit);
      bits x (k - 1) e (left - t) (half + bit) next end
    else begin ghost_ (kept_def x d c left half next; kept_def x d (two k) left twice bit); bits x (k - 1) d left half next end end
[@@decreases let k : int = k in k]

(* [m] is a sum of two squares of numbers up to 16,777,216. *)
let (of_square @ total) (m : {m : int | 0 <= m && m <= 562_949_953_421_312}) : {v : int | Maps_spec.Root.right m v} =
  let x = 625 * m in
  ghost_ (two_def 29; two_def 28; two_def 27; two_def 26; two_def 25; two_def 24; two_def 23; two_def 22; two_def 21; two_def 20; two_def 19; two_def 18; two_def 17; two_def 16; two_def 15;
    two_def 14; two_def 13; two_def 12; two_def 11; two_def 10; two_def 9; two_def 8; two_def 7; two_def 6; two_def 5; two_def 4; two_def 3; two_def 2; two_def 1; two_def 0;
    kept_def (Bigint.of_int x) 0Z (two 29) x 0 288_230_376_151_711_744; square_def (two 29); square_def 0Z; square_def (Bigint.add 0Z (Bigint.mul 2Z (two 29))));
  let v = bits (ghost_ (Bigint.of_int x)) 29 (ghost_ 0Z) x 0 288_230_376_151_711_744 in
  ghost_ (Maps_spec.Root.right_def m v; square_def (Bigint.of_int v); square_def (Bigint.of_int (v + 1))); v
