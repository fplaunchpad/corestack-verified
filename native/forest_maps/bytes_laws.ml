(* The numbers of a file a second time, from the last byte to the first, with the sign in the last one and without a bound. The laws in the
   other files speak of [Says]. *)
open Bytes_spec

module Says = struct
  (* The value of the last byte, which has the sign. *)
  let[@def] top (v : int) = if v <= 127 then v else v - 256
  let[@def] word (b : bytes) (i : int) =
    ((top (Map_spec.byte b (i + 3)) * 256 + Map_spec.byte b (i + 2)) * 256 + Map_spec.byte b (i + 1)) * 256 + Map_spec.byte b i
  let[@def] longer (v : Bigint.t) (low : int) = Bigint.( + ) (Bigint.( * ) 256Z v) (Bigint.of_int low)
  let[@def] long (b : bytes) (i : int) : Bigint.t =
    longer (longer (longer (longer (longer (longer (longer (Bigint.of_int (top (Map_spec.byte b (i + 7)))) (Map_spec.byte b (i + 6))) (Map_spec.byte b (i + 5))) (Map_spec.byte b (i + 4)))
      (Map_spec.byte b (i + 3))) (Map_spec.byte b (i + 2))) (Map_spec.byte b (i + 1))) (Map_spec.byte b i)
  (* The number at place [k] of the numbers with eight bytes that begin a file. *)
  let[@def] first (b : bytes) (k : int) : Bigint.t = long b (8 * k)
end

let (byte_in @ total) (b : bytes) (i : {i : int | 0 <= i && i < Iarray.length b}) :
    {u : unit | Map_spec.byte b i = Map_spec.code (Iarray.Refined.get b i) && 0 <= Map_spec.byte b i && Map_spec.byte b i <= 255} =
  Map_spec.byte_def b i; Vox_iarray.at_get b i; let _c = Map_spec.code (Iarray.Refined.get b i) in ()

let (word_is @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b - 4}) :
    {u : unit | small b i = Says.word b i && -2_147_483_648 <= small b i && small b i <= 2_147_483_647} =
  small_def b i; Says.word_def b i; Says.top_def (Map_spec.byte b (i + 3)); byte_in b i; byte_in b (i + 1); byte_in b (i + 2); byte_in b (i + 3)

(* [v] when it is an [int], and else the end of [int] on its side. *)
let[@def] held (v : Bigint.t) : Bigint.t =
  if Bigint.( < ) v (-4_611_686_018_427_387_904Z) then -4_611_686_018_427_387_904Z else if Bigint.( < ) 4_611_686_018_427_387_903Z v then 4_611_686_018_427_387_903Z else v

(* One more byte below the number [h]. *)
let (step @ total) (h : {h : int | -18_014_398_509_481_984 <= h && h <= 18_014_398_509_481_983}) (c : {c : int | 0 <= c && c <= 255}) :
    {n : int | n = 256 * h + c && Bigint.of_int n = Says.longer (Bigint.of_int h) c} = Says.longer_def (Bigint.of_int h) c; 256 * h + c
let (far @ total) (h : {h : int | -36_028_797_018_963_968 <= h && h <= 36_028_797_018_963_967}) (c : {c : int | 0 <= c && c <= 255}) :
    {u : unit | Bigint.( <= ) (Bigint.( * ) 256Z (Bigint.of_int h)) (Says.longer (Bigint.of_int h) c) && Bigint.( < ) (Says.longer (Bigint.of_int h) c) (Bigint.( + ) (Bigint.( * ) 256Z (Bigint.of_int h)) 256Z)} =
  Says.longer_def (Bigint.of_int h) c
let (long_is @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b - 8}) : {u : unit | Bigint.of_int (large b i) = held (Says.long b i)} =
  large_def b i; Says.long_def b i; Says.top_def (Map_spec.byte b (i + 7)); held_def (Says.long b i);
  byte_in b i; byte_in b (i + 1); byte_in b (i + 2); byte_in b (i + 3); byte_in b (i + 4); byte_in b (i + 5); byte_in b (i + 6); byte_in b (i + 7);
  let t = Says.top (Map_spec.byte b (i + 7)) in
  let h6 = step t (Map_spec.byte b (i + 6)) in let h5 = step h6 (Map_spec.byte b (i + 5)) in let h4 = step h5 (Map_spec.byte b (i + 4)) in
  let h3 = step h4 (Map_spec.byte b (i + 3)) in let h2 = step h3 (Map_spec.byte b (i + 2)) in let h1 = step h2 (Map_spec.byte b (i + 1)) in
  far h1 (Map_spec.byte b i); if -64 <= t && t <= 63 then begin let _h0 = step h1 (Map_spec.byte b i) in () end
  else begin
    let _far : {u : unit | if 0 < t then 18_014_398_509_481_984 <= h1 else h1 < -18_014_398_509_481_984} = () in
    let _end : {u : unit | large b i = (if 0 < t then largest else smallest_int)} = () in () end

let (first_is @ total) (b : bytes) (k : {k : int | 0 <= k && k <= 1_000_000 && 8 * k + 8 <= Iarray.length b}) :
    {u : unit | Bigint.of_int (large b (8 * k)) = held (Says.first b k)} = Says.first_def b k; long_is b (8 * k)

(* {1 What is written, read back} *)

let[@def] is_byte (v : int) = 0 <= v && v <= 255
let (four_told @ total) (v : {v : int | -2_147_483_648 <= v && v <= 2_147_483_647}) (after : int list) :
    {u : unit | match four v after with
      | a :: b :: c :: d :: later -> later === after && ((Says.top d * 256 + c) * 256 + b) * 256 + a = v && is_byte a && is_byte b && is_byte c && is_byte d
      | _ -> false} =
  let u = if v < 0 then v + 4_294_967_296 else v in
  four_def v after; let r1 = rest u in let r2 = rest r1 in let r3 = rest r2 in rest_def u; rest_def r1; rest_def r2;
  low_def u; low_def r1; low_def r2; low_def r3; Says.top_def (low r3); is_byte_def (low u); is_byte_def (low r1); is_byte_def (low r2); is_byte_def (low r3)
let (one_told @ total) (v : {v : int | -128 <= v && v <= 127}) (after : int list) :
    {u : unit | match one v after with a :: later -> later === after && Says.top a = v && is_byte a | _ -> false} =
  one_def v after; Says.top_def (if v < 0 then v + 256 else v); is_byte_def (if v < 0 then v + 256 else v)
