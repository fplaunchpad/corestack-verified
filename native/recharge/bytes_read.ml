(* Reading numbers from the bytes of a file, in numbers of the machine where they fit. *)
open Text_spec
open Bytes_spec
module View = Vox_string_view

let[@inline] (byte @ total) (s : string) (i : {i : int | 0 <= i && i < Iarray.length (View.contents s)}) : {c : int | c = octet (View.contents s) i && 0 <= c && c <= 255} =
  ghost_ (at_def (View.contents s) i; octet_def (View.contents s) i); let c = Maps_spec.code_of (View.get s i) in if 0 <= c && c <= 255 then c else 0
let[@inline] (four_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s) - 4}) : {v : int | v = four (View.contents s) i && 0 <= v && v <= 4_294_967_295} =
  ghost_ (four_def (View.contents s) i); byte s i + 256 * byte s (i + 1) + 65_536 * byte s (i + 2) + 16_777_216 * byte s (i + 3)
let[@inline] (upper_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s) - 4}) : {v : int | v = upper (View.contents s) i && -2_147_483_648 <= v && v <= 2_147_483_647} =
  ghost_ (upper_def (View.contents s) i); let v = four_of s i in if v < 2_147_483_648 then v else v - 4_294_967_296
let (word_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s) - 8}) : {v : Bigint.t | v = word (View.contents s) i} =
  ghost_ (word_def (View.contents s) i); Bigint.add (Bigint.of_int (four_of s i)) (Bigint.mul 4_294_967_296Z (Bigint.of_int (upper_of s (i + 4))))
(* Two parts of 62 bits and less, which are numbers of the machine: most numbers of 16 bytes are small. *)
let[@inline] (half_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s) - 8}) : {v : Bigint.t | v = half (View.contents s) i} =
  ghost_ (half_def (View.contents s) i); let low = four_of s i in let high = four_of s (i + 4) in
  if high < 1_000_000_000 then Bigint.of_int (low + 4_294_967_296 * high) else Bigint.add (Bigint.of_int low) (Bigint.mul 4_294_967_296Z (Bigint.of_int high))
let[@inline] (wide_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s) - 16}) : {v : Bigint.t | v = wide (View.contents s) i} =
  ghost_ (wide_def (View.contents s) i); let low = half_of s i in let high = half_of s (i + 8) in
  if Bigint.equal high 0Z then low else Bigint.add low (Bigint.mul 18_446_744_073_709_551_616Z high)
