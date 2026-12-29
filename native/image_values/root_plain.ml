(* When a figure of [modified] is right, in whole numbers. Second statement. That it is the figure of the real root is proved in lean/, about these texts.
   With 2 p + 1 = d / g and S = u / g^2 the value is (d / g - sqrt S) / 2, and the scale is a / b. *)
open Bigint

(* T = 2 p + 1 - (2 k - 1) b / a, times a g. *)
let[@def] turn (a : t) (b : t) (d : t) (g : t) (k : t) : t = a * d - (2Z * k - 1Z) * (b * g)
(* The root of S is at most T, by squares: T >= 0 and S <= T^2. *)
let[@def] up_to (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) : bool = 0Z <= turn a b d g k && a * a * u <= turn a b d g k * turn a b d g k
(* The largest k for which it is. *)
let[@def] is_largest (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) : bool = up_to a b d g u k && not (up_to a b d g u (k + 1Z))
