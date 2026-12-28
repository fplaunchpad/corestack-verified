(* The product of two variables in the 63-bit numbers of the machine, equal to the exact one.

   Vox reads [x * y] of two variables as an unknown number, except in a query with an operation on bits:
   there every number is a row of 63 bits and the product is exact. One such step is enough for an
   induction. *)

let (step @ total) (x : int) (y : int) : {u : unit | x * y = x * (y - 1) + x && x * 0 = 0} =
  let z = x land 1 in
  if z = 2 then () else ()

type natural = {n : int | 0 <= n}

let[@def] fits (x : int) (y : int) = Bigint.( <= ) (Bigint.mul (Bigint.of_int x) (Bigint.of_int y)) 4_600_000_000_000_000_000Z

let rec (exact @ total) (x : natural) (y : {y : natural | fits x y}) :
    {u : unit | Bigint.of_int (x * y) = Bigint.mul (Bigint.of_int x) (Bigint.of_int y)} =
  step x y; fits_def x y;
  if y = 0 then () else begin
    let z = y - 1 in
    let _ : {u : unit | Bigint.mul (Bigint.of_int x) (Bigint.of_int y)
        = Bigint.add (Bigint.mul (Bigint.of_int x) (Bigint.of_int z)) (Bigint.of_int x)} = () in
    fits_def x z; exact x z
  end
[@@decreases let y : int = y in y]

let[@inline] (times @ total) (x : natural) (y : {y : natural | fits x y}) :
    {p : natural | Bigint.of_int p = Bigint.mul (Bigint.of_int x) (Bigint.of_int y)} =
  ghost_ (exact x y; fits_def x y);
  let p = x * y in
  p
