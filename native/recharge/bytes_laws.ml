(* The numbers of bytes_spec.ml are those of bytes_plain.ml. *)
open Bigint
open Text_spec
open Bytes_spec
module P = Bytes_plain

let[@def transparent] is_byte (c : int) = Stdlib.( <= ) 0 c && Stdlib.( <= ) c 255
let (byte_is @ total) (b : characters) (i : int) : {u : unit | octet b i === P.byte_at b (of_int i) && is_byte (octet b i)} = octet_def b i; at_def b i; P.byte_at_def b (of_int i)
type place = {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 4_000_000_000_000_000_000}
type start = {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 3_000_000_000_000_000_000}
let (four_is @ total) (b : characters) (i : place) (n : {n : t | 4Z <= n}) : {u : unit | P.worth b (of_int i) n = of_int (four b i) + 4_294_967_296Z * P.worth b (of_int i + 4Z) (n - 4Z) && Stdlib.( <= ) 0 (four b i) && Stdlib.( <= ) (four b i) 4_294_967_295} =
  let j = of_int i in four_def b i; byte_is b i; byte_is b (Stdlib.( + ) i 1); byte_is b (Stdlib.( + ) i 2); byte_is b (Stdlib.( + ) i 3);
  P.worth_def b j n; P.worth_def b (j + 1Z) (n - 1Z); P.worth_def b (j + 2Z) (n - 2Z); P.worth_def b (j + 3Z) (n - 3Z)
let (word_is @ total) (b : characters) (i : start) : {u : unit | word b i = P.signed b (of_int i) && -9_223_372_036_854_775_808Z <= word b i && word b i <= 9_223_372_036_854_775_807Z} =
  let k = Stdlib.( + ) i 4 in word_def b i; upper_def b k; four_is b i 8Z; four_is b k 4Z; P.worth_def b (of_int i + 8Z) 0Z; P.signed_def b (of_int i)
let (upper_is @ total) (b : characters) (i : start) : {u : unit | of_int (upper b i) = P.short_signed b (of_int i) && Stdlib.( <= ) (-2_147_483_648) (upper b i) && Stdlib.( <= ) (upper b i) 2_147_483_647} =
  upper_def b i; four_is b i 4Z; P.worth_def b (of_int i + 4Z) 0Z; P.short_signed_def b (of_int i)
let (wide_is @ total) (b : characters) (i : start) : {u : unit | wide b i = P.worth b (of_int i) 16Z && 0Z <= wide b i} =
  let j = Stdlib.( + ) i 4 in let k = Stdlib.( + ) i 8 in let l = Stdlib.( + ) i 12 in
  wide_def b i; half_def b i; half_def b k; four_is b i 16Z; four_is b j 12Z; four_is b k 8Z; four_is b l 4Z; P.worth_def b (of_int i + 16Z) 0Z
