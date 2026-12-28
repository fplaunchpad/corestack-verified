(* Rows and columns of a part of a grid, and places in it: cell [c] of row [r] has place r * across + c. Products of two variables are only
   known to Vox as whole numbers without a bound, so the laws go through these. *)

type side = {n : int | 1 <= n && n <= 1_000}

let (exact @ total) (x : {x : int | 0 <= x && x <= 1_000_000}) (y : {y : int | 0 <= y && y <= 1_000_000}) :
    {u : unit | Bigint.of_int (x * y) = Bigint.mul (Bigint.of_int x) (Bigint.of_int y) && 0 <= x * y} =
  let a = Bigint.of_int x in let b = Bigint.of_int y in
  let grows (a : {a : Bigint.t | Bigint.( <= ) 0Z a && Bigint.( <= ) a 1_000_000Z}) (b : {b : Bigint.t | Bigint.( <= ) 0Z b && Bigint.( <= ) b 1_000_000Z}) :
      {u : unit | Bigint.( <= ) 0Z (Bigint.mul a b) && Bigint.( <= ) (Bigint.mul a b) 1_000_000_000_000Z} = () in
  grows a b; Product.fits_def x y; Product.exact x y

(* The place is on the part. *)
let (inside @ total) (r : {r : int | 0 <= r}) (c : {c : int | 0 <= c}) (down : {n : side | r < n}) (across : {n : side | c < n}) :
    {u : unit | 0 <= r * across + c && r * across + c < down * across && down * across <= 1_000_000} =
  exact r across; exact down across;
  let a = Bigint.of_int r in let w = Bigint.of_int across in let h = Bigint.of_int down in
  let below (a : Bigint.t) (h : {h : Bigint.t | Bigint.( <= ) (Bigint.add a 1Z) h && Bigint.( <= ) h 1_000Z}) (w : {w : Bigint.t | Bigint.( <= ) 1Z w && Bigint.( <= ) w 1_000Z}) :
      {u : unit | Bigint.( <= ) (Bigint.add (Bigint.mul a w) w) (Bigint.mul h w) && Bigint.( <= ) (Bigint.mul h w) 1_000_000Z} = () in
  below a h w
