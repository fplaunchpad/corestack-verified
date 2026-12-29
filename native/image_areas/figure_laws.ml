(* Rounding, limits and single figures: both statements agree, and the second one allows one figure. *)
open File_spec
open Plain

let (nearest_told @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) : {u : unit | is_nearest a d (Pixel_spec.nearest a d)} =
  let v = Pixel_spec.nearest a d in Pixel_spec.nearest_def a d; is_nearest_def a d v; let e = Bigint.mul 2Z d in let c = Bigint.add (Bigint.mul 2Z a) d in
  let _ : {u : unit | c = Bigint.add (Bigint.mul e v) (Bigint.modulo c e) && Bigint.( <= ) 0Z (Bigint.modulo c e) && Bigint.( < ) (Bigint.modulo c e) e} = () in
  let _ : {u : unit | Bigint.mul e v = Bigint.mul 2Z (Bigint.mul d v)} = () in ()
let (nearest_one @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) (v : {v : Bigint.t | is_nearest a d v}) (w : {w : Bigint.t | is_nearest a d w}) : {u : unit | v = w} =
  is_nearest_def a d v; is_nearest_def a d w;
  if Bigint.( < ) v w then begin let _ : {u : unit | Bigint.( <= ) (Bigint.add (Bigint.mul d v) d) (Bigint.mul d w)} = () in () end
  else if Bigint.( < ) w v then begin let _ : {u : unit | Bigint.( <= ) (Bigint.add (Bigint.mul d w) d) (Bigint.mul d v)} = () in () end else ()
let (rounded_told @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) : {u : unit | rounded (Pixel_spec.Number (Pixel_spec.nearest a d)) a d} =
  nearest_told a d; rounded_def (Pixel_spec.Number (Pixel_spec.nearest a d)) a d
let (one_rounded @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) (f : {f : Pixel_spec.field | rounded f a d}) : {u : unit | f === Pixel_spec.Number (Pixel_spec.nearest a d)} =
  nearest_told a d; rounded_def f a d; match f with Pixel_spec.Number v -> nearest_one a d v (Pixel_spec.nearest a d) | _ -> ()
let (one_nothing @ total) (f : {f : Pixel_spec.field | is_nothing f}) : {u : unit | f === Pixel_spec.Nothing} = is_nothing_def f
let (one_number @ total) (v : Bigint.t) (f : {f : Pixel_spec.field | is_number f v}) : {u : unit | f === Pixel_spec.Number v} = is_number_def f v

(* {1 Limits} *)

let[@def] near (v : int) : bool = -1_000_000_000_000_000_000 <= v && v <= 1_000_000_000_000_000_000
(* A number of the file is outside of two limits in both statements or in none. *)
let (outside_told @ total) (b : file) (k : {k : int | 0 <= k && k < count b}) (low : {low : int | near low}) (high : {high : int | near high}) :
    {u : unit | let n = number b k in let v = whole b k in outside (Bigint.of_int low) v (Bigint.of_int high) = not (low <= n && n <= high) && is_gone v = (n = Pixel_spec.missing)
      && (not (low <= n && n <= high) || (v = Bigint.of_int n && as_int v = n)) && (n <> Pixel_spec.missing || v = Bigint.of_int n)} =
  near_def low; near_def high; File_laws.number_is b k; outside_def (Bigint.of_int low) (whole b k) (Bigint.of_int high); is_gone_def (whole b k); no_value_def (); Tally_code.missing_is ()
let rec (some_told @ total) (b : file) (at : {at : int | 0 <= at}) (n : {n : int | n <= 0 || (n <= 4_000_000_000 && at <= count b - n)}) (low : {low : int | near low}) (high : {high : int | near high}) :
    {u : unit | some_outside b at n (Bigint.of_int low) (Bigint.of_int high) = not (Asked_spec.all_fit b at n low high false) && some_strange b at n (Bigint.of_int low) (Bigint.of_int high) = not (Asked_spec.all_fit b at n low high true)} =
  File_laws.count_told b; let l = Bigint.of_int low in let h = Bigint.of_int high in some_outside_def b at n l h; some_strange_def b at n l h; Asked_spec.all_fit_def b at n low high false; Asked_spec.all_fit_def b at n low high true;
  if 0 < n then begin let k = at + n - 1 in outside_told b k low high; Asked_spec.fits_def (number b k) low high false; Asked_spec.fits_def (number b k) low high true; some_told b at (n - 1) low high end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
