(* When a figure of [modified] is right, in whole numbers. Second statement. That it is the figure of the real root is proved in lean/, about these texts.
   With 2 p + 1 = d / g and S = u / g^2 the value is (d / g - sqrt S) / 2, and the scale is a / b. *)
open Bigint

(* T = 2 p + 1 - (2 k - 1) b / a, times a g. *)
let[@def] turn (a : t) (b : t) (d : t) (g : t) (k : t) : t = a * d - (2Z * k - 1Z) * (b * g)
(* The root of S is at most T, by squares: T >= 0 and S <= T^2. *)
let[@def] up_to (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) : bool = 0Z <= turn a b d g k && a * a * u <= turn a b d g k * turn a b d g k
(* The largest k for which it is. *)
let[@def] is_largest (a : t) (b : t) (d : t) (g : t) (u : t) (k : t) : bool = up_to a b d g u k && not (up_to a b d g u (k + 1Z))

(* {1 Two bands}  Their values are p / s and q / r. What each number stands for is proved in lean/ too. *)

(* (p / s - q / r) / (p / s + q / r) is [top_less] / [top_plus]. *)
let[@def] top_less (p : t) (s : t) (q : t) (r : t) : t = p * r - q * s
let[@def] top_plus (p : t) (s : t) (q : t) (r : t) : t = p * r + q * s
(* 2 p / s + 1 is [top_wide] / [low_both], and the number under the root is [top_square] / [low_both]^2. *)
let[@def] top_wide (p : t) (s : t) (r : t) : t = (2Z * p + s) * r
let[@def] low_both (s : t) (r : t) : t = s * r
let[@def] top_square (p : t) (s : t) (q : t) (r : t) : t = top_wide p s r * top_wide p s r - 8Z * (top_less p s q r * low_both s r)
