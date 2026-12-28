(* The growth of a month in exact whole numbers. Definition only.

   [saturation] is a whole number near the pressure of saturated vapour, in units of 10^-9 Pa. Vox has no
   real numbers. lean/Air.lean proves with the exponential of Mathlib that it is within 2 of
   10^9 * 611.2 * exp (17.67 c / (c + 243.5)), and that [close] says |g - G| <= 1 for the G of the rule.

   lean/translate.py writes this file in Lean from the syntax tree of the compiler. *)
open Bigint

(* {1 Saturated vapour}  Fractions have 16 places. *)

(* One step of the series: 1 + y r / k, or 1 - y r / k. *)
let[@def] step (up : bool) (y : t) (k : t) (r : t) : t =
  (if up then 10_000_000_000_000_000Z + y * r / (k * 10_000_000_000_000_000Z)
   else (10_000_000_000_000_000Z - y * r / (k * 10_000_000_000_000_000Z)))

(* 1 + y / 1 (1 + y / 2 (1 + ... y / 13)), the exponential of y or of -y. It is in two parts, because the
   compiler prints the tree of an expression only so deep in a way that translate.py can read. *)
let[@def] later_steps (up : bool) (y : t) : t =
  step up y 8Z (step up y 9Z (step up y 10Z (step up y 11Z (step up y 12Z (step up y 13Z 10_000_000_000_000_000Z)))))

let[@def] series (up : bool) (y : t) : t =
  step up y 1Z (step up y 2Z (step up y 3Z (step up y 4Z (step up y 5Z (step up y 6Z (step up y 7Z (later_steps up y)))))))

let[@def] squared (r : t) : t = r * r / 10_000_000_000_000_000Z

(* The size of [warm] - 273.15 K. *)
let[@def] away (warm : t) : t = (if warm < 273_150Z then 273_150Z - warm else (warm - 273_150Z))

(* The 32nd part of 17.67 c / (c + 243.5), without its sign. *)
let[@def] part (warm : t) : t = 1767Z * away warm * 10_000_000_000_000_000Z / (3200Z * (warm - 29_650Z))

(* The series is that of the 32nd part, so it is squared five times. *)
let[@def] power (warm : t) : t = squared (squared (squared (squared (squared (series (273_150Z <= warm) (part warm))))))

let[@def] saturation (warm : t) : t = 6112Z * power warm / 100_000_000Z

(* {1 The factors}  Each is a fraction: the numbers below are above the line. *)

let[@def] clamp (x : t) (top : t) : t = (if x < 0Z then 0Z else (if top < x then top else (x)))

(* 1000 (0.622 + 0.378 q) 10^8 *)
let[@def] moist (damp : t) : t = 62_200_000_000Z + 378Z * damp

(* Vhigh - V, over 10^9 [moist damp], between 0 and Vhigh - Vlow. [es] is in units of 10^-9 Pa. *)
let[@def] damp_air (es : t) (damp : t) (press : t) (vlow : t) (vhigh : t) : t =
  let lack : t = es * moist damp - 1_000_000_000_000Z * press * damp in
  clamp (vhigh * 1_000_000_000Z * moist damp - (if lack < 0Z then 0Z else (lack))) ((vhigh - vlow) * 1_000_000_000Z * moist damp)

(* light and e, over 100_000 *)
let[@def] light (sun : t) (e : t) : t = 3888Z * (if sun < 0Z then 0Z else (sun)) * e

(* leaf, over 25_000_000 *)
let[@def] leaf (ndvi : t) : t = clamp (31Z * ndvi - 4_200_000Z) 25_000_000Z

(* fT, over 10 (Thigh - Tlow) *)
let[@def] mild (cold : t) (tlow : t) (thigh : t) : t = clamp (cold - 273_150Z - 10Z * tlow) (10Z * (thigh - tlow))

let[@def] above (es : t) (sun : t) (ndvi : t) (cold : t) (damp : t) (press : t) (e : t) (tlow : t) (thigh : t) (vlow : t) (vhigh : t) : t =
  light sun e * leaf ndvi * mild cold tlow thigh * damp_air es damp press vlow vhigh

let[@def] below (damp : t) (tlow : t) (thigh : t) (vlow : t) (vhigh : t) : t =
  100_000Z * 25_000_000Z * (10Z * (thigh - tlow)) * ((vhigh - vlow) * 1_000_000_000Z * moist damp)

(* {1 The growth}  More vapour that the air could hold gives less growth. So G lies between the fractions
   for 2 more and for 2 less than [saturation]. *)
let[@def] close (sun : t) (ndvi : t) (warm : t) (cold : t) (damp : t) (press : t) (e : t) (tlow : t) (thigh : t) (vlow : t) (vhigh : t) (g : t) : bool =
  (0Z <= g && g <= 99_610_560Z)
  && above (saturation warm - 2Z) sun ndvi cold damp press e tlow thigh vlow vhigh <= (g + 1Z) * below damp tlow thigh vlow vhigh
  && (g - 1Z) * below damp tlow thigh vlow vhigh <= above (saturation warm + 2Z) sun ndvi cold damp press e tlow thigh vlow vhigh
  && (0Z < above (saturation warm + 2Z) sun ndvi cold damp press e tlow thigh vlow vhigh || g = 0Z)
