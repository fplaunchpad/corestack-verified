(* The numbers of a file a second time: from the last byte to the first, with the sign in the last one, and without a bound. *)
open Numbers

module Says = struct
  let[@def] signed (v : int) = if v <= 127 then v else v - 256
  let[@def] longer (v : Bigint.t) (low : int) = Bigint.( + ) (Bigint.( * ) 256Z v) (Bigint.of_int low)
  (* The whole number in the eight bytes from [i] on. *)
  let[@def] eight (b : bytes) (i : int) : Bigint.t =
    longer (longer (longer (longer (longer (longer (longer (Bigint.of_int (signed (Map_spec.byte b (i + 7)))) (Map_spec.byte b (i + 6))) (Map_spec.byte b (i + 5))) (Map_spec.byte b (i + 4)))
      (Map_spec.byte b (i + 3))) (Map_spec.byte b (i + 2))) (Map_spec.byte b (i + 1))) (Map_spec.byte b i)
end

let (byte_in @ total) (b : bytes) (i : {i : int | 0 <= i && i < Iarray.length b}) : {u : unit | Map_spec.byte b i = Map_spec.code (Iarray.Refined.get b i) && 0 <= Map_spec.byte b i && Map_spec.byte b i <= 255} =
  Map_spec.byte_def b i; Vox_iarray.at_get b i; let _c = Map_spec.code (Iarray.Refined.get b i) in ()

let (count_told @ total) (b : bytes) : {u : unit | 8 * count b <= Iarray.length b && Iarray.length b < 8 * count b + 8 && 0 <= count b && count b <= 576_460_752_303_423_487} = count_def b

(* Number [i] is what its eight bytes say, from -2^62 to 2^62 - 1. Any other number, and one that is not in the file, counts as -2^62. *)
let (number_told @ total) (b : bytes) (i : int) :
    {u : unit | if i < 0 || count b <= i then num b i = -4_611_686_018_427_387_904
      else let v = Says.eight b (8 * i) in
        Bigint.of_int (num b i) = (if Bigint.( <= ) (-4_611_686_018_427_387_904Z) v && Bigint.( < ) v 4_611_686_018_427_387_904Z then v else -4_611_686_018_427_387_904Z)} =
  num_def b i; far_def (); count_told b;
  if i < 0 || count b <= i then () else begin
    let k = 8 * i in
    low_def b k; Says.eight_def b k; Says.signed_def (Map_spec.byte b (k + 7));
    byte_in b k; byte_in b (k + 1); byte_in b (k + 2); byte_in b (k + 3); byte_in b (k + 4); byte_in b (k + 5); byte_in b (k + 6); byte_in b (k + 7);
    let v7 = Bigint.of_int (Says.signed (Map_spec.byte b (k + 7))) in let v6 = Says.longer v7 (Map_spec.byte b (k + 6)) in let v5 = Says.longer v6 (Map_spec.byte b (k + 5)) in
    let v4 = Says.longer v5 (Map_spec.byte b (k + 4)) in let v3 = Says.longer v4 (Map_spec.byte b (k + 3)) in let v2 = Says.longer v3 (Map_spec.byte b (k + 2)) in let v1 = Says.longer v2 (Map_spec.byte b (k + 1)) in
    Says.longer_def v7 (Map_spec.byte b (k + 6)); Says.longer_def v6 (Map_spec.byte b (k + 5)); Says.longer_def v5 (Map_spec.byte b (k + 4)); Says.longer_def v4 (Map_spec.byte b (k + 3));
    Says.longer_def v3 (Map_spec.byte b (k + 2)); Says.longer_def v2 (Map_spec.byte b (k + 1)); Says.longer_def v1 (Map_spec.byte b k)
  end
