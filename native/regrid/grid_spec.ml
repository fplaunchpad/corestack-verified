(* Which source pixel holds the centre of a target pixel. Specification.

   The two grids are parallel, so rows and columns are separate questions, each on a line.
   Places are whole numbers without a bound, in one unit for both grids. A binary floating
   point number is a whole number of 2^-k for some k, so nothing is rounded: see rule.md. *)

type place = Bigint.t

(* One direction of a grid: [size] pixels of the width [step], and the first begins at
   [origin]. Places grow with the number of the pixel. From north to south a place is
   the latitude with the other sign. *)
type axis = { origin : place; step : place; size : int }

(* A centre on the line between two pixels: [First] gives it to the pixel that begins there,
   the eastern or southern one, and [Last] to the pixel that ends there. *)
type edge = First | Last

let[@def] good (a : axis) = 0Z < a.step && 0 <= a.size

(* Twice the place, so that a centre is a whole number too. *)
module Twice = struct
  open Bigint
  (* Where pixel [j] begins, and pixel [j - 1] ends. *)
  let[@def] start (a : axis) (j : int) = 2Z * a.origin + 2Z * of_int j * a.step
  let[@def] centre (a : axis) (i : int) = 2Z * a.origin + (2Z * of_int i + 1Z) * a.step
end

(* The point [p] is not before pixel [j]. *)
let[@def] reached (e : edge) (a : axis) (j : int) (p : place) =
  match e with First -> Twice.start a j <= p | Last -> Twice.start a j < p

let[@def] inside (e : edge) (a : axis) (j : int) (p : place) = reached e a j p && not (reached e a (j + 1) p)

(* The point is in no pixel of the grid. *)
let[@def] outside (e : edge) (a : axis) (p : place) = not (reached e a 0 p) || reached e a a.size p

(* [j] is the pixel of [s] that holds the centre of pixel [i] of [t], or -1 when none does. *)
let[@def] under (e : edge) (s : axis) (t : axis) (i : int) (j : int) =
  if j = -1 then outside e s (Twice.centre t i)
  else 0 <= j && j < s.size && inside e s j (Twice.centre t i)

(* {1 The other way}  Pixels of [s] whose centres a pixel of [t] holds. *)

(* The first [k] pixels of [s], and no others, have their centres before pixel [j] of [t]. *)
let[@def] cut (e : edge) (s : axis) (t : axis) (j : int) (k : int) =
  0 <= k && k <= s.size
  && (k = 0 || not (reached e t j (Twice.centre s (k - 1))))
  && (k = s.size || reached e t j (Twice.centre s k))

(* {1 Lists for all pixels of a target} *)

let[@def] rec all_under (e : edge) (s : axis) (t : axis) (p : int iarray) (n : int) =
  if 0 < n then under e s t (n - 1) (Values.item p (n - 1)) && all_under e s t p (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [p] has the source pixel of each target pixel. *)
let[@def] placed (e : edge) (s : axis) (t : axis) (p : int iarray) =
  Iarray.length p = t.size && all_under e s t p t.size

let[@def] rec all_cut (e : edge) (s : axis) (t : axis) (c : int iarray) (n : int) =
  if 0 < n then cut e s t (n - 1) (Values.item c (n - 1)) && all_cut e s t c (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Target pixel [j] holds the source pixels from [item c j] to before [item c (j + 1)]. *)
let[@def] divided (e : edge) (s : axis) (t : axis) (c : int iarray) =
  t.size < 1_000_000_000_000 && Iarray.length c = t.size + 1 && all_cut e s t c (t.size + 1)
