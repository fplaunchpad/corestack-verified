(* What other programs call. Every value is checked when the program runs. *)
open Crops_spec

type answer = { accepted : bool; rows : figures list }

let refused = { accepted = false; rows = [] }

(* The year [y] if its areas fit, as a list of one. *)
let (check @ total) (y : year) : good list =
  ghost_ (fits_def y);
  if 0 <= y.kharif && y.kharif <= 100_000_000_000_000
    && 0 <= y.other && y.other <= 100_000_000_000_000
    && 0 <= y.double && y.double <= 100_000_000_000_000
    && 0 <= y.triple && y.triple <= 100_000_000_000_000
    && 0 <= y.gap && y.gap <= 100_000_000_000_000
    && y.zone <= 100_000_000_000_000
    && y.kharif + y.other + y.double + y.triple + y.gap <= y.zone
  then [y] else []

type years = { fine : bool; years : good list }

let[@inline] (value @ total) (a : int iarray) (i : int) : int =
  if 0 <= i && i < Iarray.length a then Iarray.Refined.get a i else -1

(* The years from [i] to [n - 1]. *)
let rec (read @ total) (kharif : int iarray) (other : int iarray) (double : int iarray)
    (triple : int iarray) (gap : int iarray) (zone : int iarray) (n : int) (i : {i : int | 0 <= i}) : years =
  if i < n then
    match check { kharif = value kharif i; other = value other i; double = value double i;
                  triple = value triple i; gap = value gap i; zone = value zone i } with
    | [] -> { fine = false; years = [] }
    | y :: _ ->
      let rest = read kharif other double triple gap zone n (i + 1) in
      { fine = rest.fine; years = y :: rest.years }
  else { fine = true; years = [] }
[@@decreases let i : int = i in let n : int = n in if i < n then n - i else 0]

(* One value a year in each array. [allowed] is the largest area without data with
   which a year still counts. At most 1,000 years. *)
let run (allowed : int) (kharif : int iarray) (other : int iarray) (double : int iarray)
    (triple : int iarray) (gap : int iarray) (zone : int iarray) : answer =
  let n = Iarray.length zone in
  if n <= 1_000 && n = Iarray.length kharif && n = Iarray.length other
    && n = Iarray.length double && n = Iarray.length triple && n = Iarray.length gap
  then
    let r = read kharif other double triple gap zone n 0 in
    if r.fine then { accepted = true; rows = Crops_kernel.run allowed r.years } else refused
  else refused
