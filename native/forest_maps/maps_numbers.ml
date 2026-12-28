(* Program A: the numbers of its file a second time, in the words of [Bytes_laws.Says], and by row and column. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps

(* {1 The first 21 numbers} *)

type headed = {b : bytes | 168 <= Iarray.length b}
(* Number [k] of the file as the program has it. *)
let (head_is @ total) (b : headed) (k : {k : int | 0 <= k && k <= 20}) :
    {u : unit | Bigint.of_int (number b k) = held (Says.first b k)
      && (k <> 0 || number b k = kind b) && (k <> 1 || number b k = rows b) && (k <> 2 || number b k = cols b) && (k <> 3 || number b k = west b) && (k <> 4 || number b k = north b)
      && (k <> 5 || number b k = wide b) && (k <> 6 || number b k = tall b) && (k <> 7 || number b k = regrown b) && (k <> 8 || number b k = border b) && (k <> 9 || number b k = blank b)
      && (k <> 10 || number b k = share b)} =
  number_def b k; first_is b k; kind_def b; rows_def b; cols_def b; west_def b; north_def b; wide_def b; tall_def b; regrown_def b; border_def b; blank_def b; share_def b
let (size_is @ total) (b : headed) (m : {m : int | 0 <= m && m <= 4}) :
    {u : unit | Bigint.of_int (map_rows b m) = held (Says.first b (11 + 2 * m)) && Bigint.of_int (map_cols b m) = held (Says.first b (12 + 2 * m))} =
  map_rows_def b m; map_cols_def b m; head_is b (11 + 2 * m); head_is b (12 + 2 * m)

(* In an accepted file all of these are the numbers themselves. *)
let (sides_told @ total) (b : accepted) :
    {u : unit | Bigint.of_int (rows b) = Says.first b 1 && Bigint.of_int (cols b) = Says.first b 2 && Bigint.of_int (regrown b) = Says.first b 7 && Bigint.of_int (border b) = Says.first b 8
      && Bigint.of_int (blank b) = Says.first b 9 && Bigint.of_int (share b) = Says.first b 10 && Bigint.of_int (kind b) = Says.first b 0} =
  accepted b; yes_no_def (regrown b); yes_no_def (border b); yes_no_def (blank b);
  head_is b 0; head_is b 1; head_is b 2; head_is b 7; head_is b 8; head_is b 9; head_is b 10;
  held_def (Says.first b 0); held_def (Says.first b 1); held_def (Says.first b 2); held_def (Says.first b 7); held_def (Says.first b 8); held_def (Says.first b 9); held_def (Says.first b 10)

(* {1 The pixels} *)

module Place = struct
  open Bigint
  (* The byte where the pixel in row [r] and column [c] of map [m] begins: after 21 numbers, the maps before it, the rows before it and the
     pixels before it. *)
  let[@def] of_pixel (b : bytes) (m : int) (r : int) (c : int) =
    8Z * 21Z + 4Z * ((of_int m * Says.first b 1 + of_int r) * Says.first b 2 + of_int c)
  let (sum @ total) (m : {m : t | m = 0Z || m = 1Z || m = 2Z || m = 3Z || m = 4Z}) (h : t) (r : t) (d : t) (c : t) : {u : unit | (m * h + r) * d + c = m * (h * d) + (r * d + c)} = ()
end
(* The number of the source in map [m], row [r] and column [c]. *)
let[@def] pixel (b : bytes) (m : int) (r : int) (c : int) = match Bigint.to_int_opt (Place.of_pixel b m r c) with Some i -> Says.word b i | None -> 0

(* A file with sides in their ranges and the length for them. *)
let[@def] laid (b : bytes) = 168 <= Iarray.length b && 1 <= rows b && rows b <= 1_000_000 && 1 <= cols b && cols b <= 1_000_000 && length_right b
type laid = {b : bytes | laid b}
let (pixels_are @ total) (b : laid) : {u : unit | 1 <= pixels b && pixels b <= 1_000_000_000_000 && Bigint.of_int (pixels b) = Bigint.( * ) (Bigint.of_int (rows b)) (Bigint.of_int (cols b))
      && Bigint.of_int (rows b) = Says.first b 1 && Bigint.of_int (cols b) = Says.first b 2} =
  laid_def b; pixels_def b; spot_is (cols b) (rows b) 0 0; head_is b 1; head_is b 2; held_def (Says.first b 1); held_def (Says.first b 2);
  let h = ghost_ (Bigint.of_int (rows b)) in let d = ghost_ (Bigint.of_int (cols b)) in
  let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.( * ) (Bigint.sub 1_000_000Z h) d) && Bigint.( <= ) 0Z (Bigint.( * ) (Bigint.sub h 1Z) d)} = () in
  let _ : {u : unit | Bigint.( * ) (Bigint.sub 1_000_000Z h) d = Bigint.sub (Bigint.( * ) 1_000_000Z d) (Bigint.( * ) h d) && Bigint.( * ) (Bigint.sub h 1Z) d = Bigint.sub (Bigint.( * ) h d) d} = () in ()
let (pixel_laid @ total) (b : laid) (m : {m : int | 0 <= m && m <= 4}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let p = spot (cols b) r c in cell b m p = pixel b m r c && 0 <= p && p < pixels b && -2_147_483_648 <= cell b m p && cell b m p <= 2_147_483_647} =
  laid_def b; pixels_are b; pixels_def b; length_right_def b; before_def 5 (pixels b); before_def m (pixels b); spot_is (cols b) (rows b) r c;
  let p = spot (cols b) r c in
  Place.of_pixel_def b m r c; pixel_def b m r c; cell_def b m p;
  Place.sum (Bigint.of_int m) (Bigint.of_int (rows b)) (Bigint.of_int r) (Bigint.of_int (cols b)) (Bigint.of_int c);
  word_is b (168 + 4 * (before m (pixels b) + p))
let (is_laid @ total) (b : accepted) : {u : unit | laid b} = accepted b; laid_def b
