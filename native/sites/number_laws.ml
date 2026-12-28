(* The number at a place of the file is the same in both statements, or the end of [int] on its side. *)
open Number_spec
open Plain

let (byte_in @ total) (b : bytes) (i : {i : int | 0 <= i && i < Iarray.length b}) : {u : unit | 0 <= at b i && at b i <= 255} = at_def b i; Vox_iarray.at_get b i

(* [v] when it is an [int], and else the end of [int] on its side. *)
let[@def] held (v : Bigint.t) : Bigint.t =
  if Bigint.( < ) v (-4_611_686_018_427_387_904Z) then -4_611_686_018_427_387_904Z else if Bigint.( < ) 4_611_686_018_427_387_903Z v then 4_611_686_018_427_387_903Z else v

(* One more byte below the number [h]. *)
let (step @ total) (h : {h : int | -18_014_398_509_481_984 <= h && h <= 18_014_398_509_481_983}) (c : {c : int | 0 <= c && c <= 255}) :
    {n : int | n = 256 * h + c && Bigint.of_int n = longer (Bigint.of_int h) c} = longer_def (Bigint.of_int h) c; 256 * h + c
let (far @ total) (h : {h : int | -36_028_797_018_963_968 <= h && h <= 36_028_797_018_963_967}) (c : {c : int | 0 <= c && c <= 255}) :
    {u : unit | Bigint.( <= ) (Bigint.( * ) 256Z (Bigint.of_int h)) (longer (Bigint.of_int h) c) && Bigint.( < ) (longer (Bigint.of_int h) c) (Bigint.( + ) (Bigint.( * ) 256Z (Bigint.of_int h)) 256Z)} =
  longer_def (Bigint.of_int h) c
let (number_told @ total) (b : bytes) (k : {k : int | 0 <= k && k < count b}) : {u : unit | Bigint.of_int (number b k) = held (whole b k)} =
  number_def b k; count_def b; let i = 8 * k in
  let _ : {u : unit | 0 <= i && i + 7 < Iarray.length b} = () in
  eight_def b i; whole_def b k; held_def (whole b k); let top = at b (i + 7) in
  byte_in b i; byte_in b (i + 1); byte_in b (i + 2); byte_in b (i + 3); byte_in b (i + 4); byte_in b (i + 5); byte_in b (i + 6); byte_in b (i + 7);
  let t = if top <= 127 then top else top - 256 in
  let h6 = step t (at b (i + 6)) in let h5 = step h6 (at b (i + 5)) in let h4 = step h5 (at b (i + 4)) in let h3 = step h4 (at b (i + 3)) in let h2 = step h3 (at b (i + 2)) in let h1 = step h2 (at b (i + 1)) in
  far h1 (at b i); if -64 <= t && t <= 63 then begin let _h0 = step h1 (at b i) in () end
  else begin
    let _far : {u : unit | if 0 < t then 18_014_398_509_481_984 <= h1 else h1 < -18_014_398_509_481_984} = () in
    let _end : {u : unit | eight b i = (if 0 < t then largest else lowest)} = () in () end
(* When one of the two is below the ends of [int], both are the same number. *)
let (number_is @ total) (b : bytes) (k : {k : int | 0 <= k && k < count b}) :
    {u : unit | let n = number b k in let v = whole b k in
      (not (-4_000_000_000_000_000_000 <= n && n <= 4_000_000_000_000_000_000) || v = Bigint.of_int n)
      && (not (Bigint.( <= ) (-4_000_000_000_000_000_000Z) v && Bigint.( <= ) v 4_000_000_000_000_000_000Z) || (v = Bigint.of_int n && as_int v = n))
      && (4_000_000_000_000_000_000 < n) = Bigint.( < ) 4_000_000_000_000_000_000Z v && (n < -4_000_000_000_000_000_000) = Bigint.( < ) v (-4_000_000_000_000_000_000Z)} =
  number_told b k; held_def (whole b k); as_int_def (whole b k)
