(* The bounds of pi, and what the number of section 3 is with them, in whole numbers without a bound. Definition.

   native/zones/lean/translate.py writes this file in Lean, and lean/Results.lean proves what lean/Asked.lean says of it over the real numbers. *)
open Bigint

(* Pi lies between these two numbers over 10^85. *)
let[@def] pi_low (u : unit) = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z
let[@def] pi_high (u : unit) = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_281Z
let[@def] pi_unit (u : unit) = 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
(* The largest whole number k from 1 on with (2 k - 1)^2 pi A 10^6 at most 100 P^2, or 0 when there is none: k is sure to fit, with the larger number for pi,
   and k + 1 is sure not to, with the smaller one. P is in thousandths of a mm and A in square centimetres. *)
let[@def] is_round (p : t) (a : t) (k : t) =
  0Z <= k && (k = 0Z || (2Z * k - 1Z) * (2Z * k - 1Z) * a * 1_000_000Z * pi_high () <= 100Z * p * p * pi_unit ()) && 100Z * p * p * pi_unit () < (2Z * k + 1Z) * (2Z * k + 1Z) * a * 1_000_000Z * pi_low ()
