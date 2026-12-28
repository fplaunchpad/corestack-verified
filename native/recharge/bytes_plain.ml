(* The numbers in the bytes of a file a second time, with exact numbers. *)
open Bigint

type file = char iarray

(* The byte at place [i]. Outside the file it is 0. *)
let[@def] byte_at (b : file) (i : t) : int =
  match to_int_opt i with
  | None -> 0
  | Some i -> (match Vox_iarray.at b i with None -> 0 | Some c -> let v = Maps_spec.code_of c in if Stdlib.( < ) v 0 || Stdlib.( > ) v 255 then 0 else v)
(* What [n] bytes from place [i] on are worth: each 256 times as much as the one before it. *)
let[@def] rec worth (b : file) (i : t) (n : t) : t = if n <= 0Z then 0Z else of_int (byte_at b i) + 256Z * worth b (i + 1Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* Eight bytes with a sign: from half the range on it is a number below 0. *)
let[@def] signed (b : file) (i : t) : t = let v = worth b i 8Z in if v <= 9_223_372_036_854_775_807Z then v else v - 18_446_744_073_709_551_616Z
let[@def] short_signed (b : file) (i : t) : t = let v = worth b i 4Z in if v <= 2_147_483_647Z then v else v - 4_294_967_296Z
let[@def] length (b : file) : t = of_int (Iarray.length b)
let[@def transparent] outside (low : t) (v : t) (high : t) : bool = v < low || high < v
let[@def transparent] gone (v : t) : bool = v + 1_000_000_000_000_000_000Z = 0Z
