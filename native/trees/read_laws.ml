(* The numbers of a file a second time. [Says] has them in other words than file_spec.ml: from the last byte to the first, with the sign in
   the last one. The entries and the places of the maps are written out. The laws that follow it in the other files speak of these. *)
open File_spec
type bytes = Map_spec.bytes

module Says = struct
  let[@def] top (v : int) = if v <= 127 then v else v - 256
  (* The whole number with a sign in the four bytes from [i] on. *)
  let[@def] word (b : bytes) (i : int) =
    ((top (Map_spec.byte b (i + 3)) * 256 + Map_spec.byte b (i + 2)) * 256 + Map_spec.byte b (i + 1)) * 256 + Map_spec.byte b i
  (* The same for eight bytes. It may be longer than an [int]. *)
  let[@def] longer (v : Bigint.t) (low : int) = Bigint.( + ) (Bigint.( * ) 256Z v) (Bigint.of_int low)
  let[@def] long (b : bytes) (i : int) : Bigint.t =
    longer (longer (longer (longer (longer (longer (longer (Bigint.of_int (top (Map_spec.byte b (i + 7)))) (Map_spec.byte b (i + 6))) (Map_spec.byte b (i + 5))) (Map_spec.byte b (i + 4)))
      (Map_spec.byte b (i + 3))) (Map_spec.byte b (i + 2))) (Map_spec.byte b (i + 1))) (Map_spec.byte b i)
  (* The number at place [k] of the first eight. *)
  let[@def] first (b : bytes) (k : int) : Bigint.t = long b (8 * k)
  (* The numbers 0, 1 and 2 of row [r]: width, height and area. *)
  let[@def] row (b : bytes) (r : int) (k : int) : Bigint.t = long b (64 + 24 * r + 8 * k)
end

(* A byte is the code of its character, from 0 to 255. *)
let (byte_in @ total) (b : bytes) (i : {i : int | 0 <= i && i < Iarray.length b}) : {u : unit | Map_spec.byte b i = Map_spec.code (Iarray.Refined.get b i) && 0 <= Map_spec.byte b i && Map_spec.byte b i <= 255} =
  Map_spec.byte_def b i; Vox_iarray.at_get b i; let _c = Map_spec.code (Iarray.Refined.get b i) in ()

let (word_is @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b - 4}) : {u : unit | small b i = Says.word b i && -2_147_483_648 <= small b i && small b i <= 2_147_483_647} =
  small_def b i; Says.word_def b i; Says.top_def (Map_spec.byte b (i + 3)); byte_in b i; byte_in b (i + 1); byte_in b (i + 2); byte_in b (i + 3)

(* A number of eight bytes is read as itself from 0 to 2^56 - 1, and as -1 otherwise. *)
let (long_is @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b - 8}) :
    {u : unit | let v = Says.long b i in Bigint.of_int (large b i) = (if Bigint.( <= ) 0Z v && Bigint.( < ) v 72_057_594_037_927_936Z then v else -1Z)} =
  large_def b i; Says.long_def b i; Says.top_def (Map_spec.byte b (i + 7));
  byte_in b i; byte_in b (i + 1); byte_in b (i + 2); byte_in b (i + 3); byte_in b (i + 4); byte_in b (i + 5); byte_in b (i + 6); byte_in b (i + 7);
  let v7 = Bigint.of_int (Says.top (Map_spec.byte b (i + 7))) in let v6 = Says.longer v7 (Map_spec.byte b (i + 6)) in let v5 = Says.longer v6 (Map_spec.byte b (i + 5)) in
  let v4 = Says.longer v5 (Map_spec.byte b (i + 4)) in let v3 = Says.longer v4 (Map_spec.byte b (i + 3)) in let v2 = Says.longer v3 (Map_spec.byte b (i + 2)) in let v1 = Says.longer v2 (Map_spec.byte b (i + 1)) in
  Says.longer_def v7 (Map_spec.byte b (i + 6)); Says.longer_def v6 (Map_spec.byte b (i + 5)); Says.longer_def v5 (Map_spec.byte b (i + 4)); Says.longer_def v4 (Map_spec.byte b (i + 3));
  Says.longer_def v3 (Map_spec.byte b (i + 2)); Says.longer_def v2 (Map_spec.byte b (i + 1)); Says.longer_def v1 (Map_spec.byte b i)

(* {1 The pixels} *)

module Place = struct
  open Bigint
  (* Where the four bytes of the pixel in row [r] and column [c] of map [m] begin: after 64 bytes, for some entries 24 for each row, the maps
     before it, the rows before it and the pixels before it. *)
  let[@def] of_pixel (b : bytes) (m : int) (r : int) (c : int) =
    let h = Says.first b 1 in let d = Says.first b 2 in let e = Says.first b 0 in
    64Z + (if e = 207Z || e = 209Z || e = 217Z then 24Z * h else 0Z) + 4Z * ((of_int m * h + of_int r) * d + of_int c)
end
(* The number of a pixel of the input. *)
let[@def] pixel (b : bytes) (m : int) (r : int) (c : int) = match Bigint.to_int_opt (Place.of_pixel b m r c) with Some i -> Says.word b i | None -> 0

type accepted = {b : bytes | refused b === None}

(* The first eight numbers are the numbers of the program. *)
let (heads @ total) (b : {b : bytes | 64 <= Iarray.length b}) (k : {k : int | 0 <= k && k <= 7}) :
    {u : unit | let v = Says.first b k in Bigint.of_int (large b (8 * k)) = (if Bigint.( <= ) 0Z v && Bigint.( < ) v 72_057_594_037_927_936Z then v else -1Z)
      && (k <> 0 || large b (8 * k) = entry b) && (k <> 1 || large b (8 * k) = rows b) && (k <> 2 || large b (8 * k) = cols b) && (k < 3 || large b (8 * k) = arg b (k - 2))} =
  Says.first_def b k; long_is b (8 * k); entry_def b; rows_def b; cols_def b; arg_def b (k - 2)

module Offsets = struct
  open Bigint
  let (sum @ total) (m : {m : t | m = 0Z || m = 1Z || m = 2Z}) (h : t) (r : t) (d : t) (c : t) : {u : unit | (m * h + r) * d + c = m * (h * d) + (r * d + c)} = ()
end
(* A file of the right length for its entry and its grid. *)
type laid = {b : bytes | 64 <= Iarray.length b && maps (entry b) <> 0 && Size.grid_right b && Size.has_length b}
let (laid_is @ total) (b : laid) :
    {u : unit | 0 < rows b && rows b <= 1_000_000_000 && 0 < cols b && cols b <= 1_000_000_000 && 0 < pixels b && pixels b <= 1_000_000_000 && Bigint.equal (Bigint.of_int (pixels b)) (Size.places b)} =
  Size.grid_right_def b; pixels_def b; Window_spec.whole_def (Size.places b); Size.places_def b;
  let h = Bigint.of_int (rows b) in let d = Bigint.of_int (cols b) in Window.Grid.inside 0Z h d; Window.Grid.inside 0Z d h
let (pixel_laid @ total) (b : laid) (m : {m : int | 0 <= m && m < maps (entry b)}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let p = Window_spec.spot (cols b) r c in cell b m p = pixel b m r c && 0 <= p && p < pixels b && -2_147_483_648 <= cell b m p && cell b m p <= 2_147_483_647
      && Walk_spec.row (cols b) p = r && Walk_spec.col (cols b) p = c} =
  laid_is b; let d = cols b in let h = rows b in let p = Window_spec.spot d r c in
  maps_def (entry b); on_ground_def (entry b); Size.has_length_def b; Size.wanted_def b; Size.rows_bytes_def b; Size.places_def b;
  Window.spot_steps d r c; Window.Grid.inside (Bigint.of_int r) (Bigint.of_int h) (Bigint.of_int d);
  heads b 0; heads b 1; heads b 2; Place.of_pixel_def b m r c; pixel_def b m r c; cell_def b m p;
  Offsets.sum (Bigint.of_int m) (Bigint.of_int h) (Bigint.of_int r) (Bigint.of_int d) (Bigint.of_int c);
  let first = if on_ground (entry b) then 64 + 24 * h else 64 in
  word_is b (first + 4 * ((if m = 0 then 0 else if m = 1 then pixels b else 2 * pixels b) + p));
  Forest.B.placed_def d r c p; Forest.place_of d p r c
let (pixel_is @ total) (b : accepted) (m : {m : int | 0 <= m && m < maps (entry b)}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let p = Window_spec.spot (cols b) r c in cell b m p = pixel b m r c && 0 <= p && p < pixels b && -2_147_483_648 <= cell b m p && cell b m p <= 2_147_483_647
      && Walk_spec.row (cols b) p = r && Walk_spec.col (cols b) p = c} =
  Program.accepted b; refused_def b; pixel_laid b m r c

(* A pixel of the map of the result. *)
let[@def] out (m : Answer_spec.made) (r : int) (c : int) = Walk_spec.at m.out (Window_spec.spot m.d r c)

(* The width, the height and the area of the pixels of a row. *)
let (row_laid @ total) (b : {b : laid | on_ground (entry b)}) (r : {r : int | 0 <= r && r < rows b}) (k : {k : int | 0 <= k && k <= 2}) :
    {u : unit | let v = Says.row b r k in Bigint.of_int (if k = 0 then width b r else if k = 1 then height b r else area b r) = (if Bigint.( <= ) 0Z v && Bigint.( < ) v 72_057_594_037_927_936Z then v else -1Z)} =
  laid_is b; width_def b r; height_def b r; area_def b r; Says.row_def b r k; Size.has_length_def b; Size.wanted_def b; Size.rows_bytes_def b; maps_def (entry b); long_is b (64 + 24 * r + 8 * k)
let (ground_is @ total) (b : {b : accepted | on_ground (entry b)}) (r : {r : int | 0 <= r && r < rows b}) :
    {u : unit | Bigint.of_int (width b r) = Says.row b r 0 && Bigint.of_int (height b r) = Says.row b r 1 && Bigint.of_int (area b r) = Says.row b r 2
      && 1_000 <= width b r && width b r <= 1_000_000 && 1_000 <= height b r && height b r <= 1_000_000 && 1 <= area b r && area b r <= 100_000_000_000} =
  Program.accepted b; refused_def b; Patch.area_above b (rows b) r; row_laid b r 0; row_laid b r 1; row_laid b r 2
