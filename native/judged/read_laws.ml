(* The numbers of the file a second time. [Says] has them in other words than input_spec.ml: from the last byte to the first, with the sign in the last
   one, and a pixel by its map, row and column. The laws in the other files speak of these. *)
type bytes = Map_spec.bytes

module Says = struct
  let[@def] top (v : int) = if v <= 127 then v else v - 256
  (* The whole number with a sign in the four bytes from [i] on, and in eight. *)
  let[@def] word (b : bytes) (i : int) =
    ((top (Map_spec.byte b (i + 3)) * 256 + Map_spec.byte b (i + 2)) * 256 + Map_spec.byte b (i + 1)) * 256 + Map_spec.byte b i
  let[@def] longer (v : Bigint.t) (low : int) = Bigint.add (Bigint.mul 256Z v) (Bigint.of_int low)
  let[@def] long (b : bytes) (i : int) : Bigint.t =
    longer (longer (longer (longer (longer (longer (longer (Bigint.of_int (top (Map_spec.byte b (i + 7)))) (Map_spec.byte b (i + 6))) (Map_spec.byte b (i + 5))) (Map_spec.byte b (i + 4)))
      (Map_spec.byte b (i + 3))) (Map_spec.byte b (i + 2))) (Map_spec.byte b (i + 1))) (Map_spec.byte b i)
  (* The first numbers of the file by name. *)
  let[@def] rows (b : bytes) = long b 0
  let[@def] columns (b : bytes) = long b 8
  let[@def] period (b : bytes) = long b 16
  let[@def] hectares (b : bytes) = long b 24
  let[@def] whole (b : bytes) = long b 32
  let[@def] rows_of (b : bytes) (m : int) = long b (40 + 16 * m)
  let[@def] columns_of (b : bytes) (m : int) = long b (48 + 16 * m)
  (* Where the four bytes of a pixel begin: after 17 numbers, the maps before it, the rows before it and the pixels before it. *)
  let[@def] begins (b : bytes) (m : int) (r : int) (c : int) : Bigint.t =
    Bigint.add 136Z (Bigint.mul 4Z (Bigint.add (Bigint.mul (Bigint.add (Bigint.mul (Bigint.of_int m) (rows b)) (Bigint.of_int r)) (columns b)) (Bigint.of_int c)))
  let[@def] pixel (b : bytes) (m : int) (r : int) (c : int) = match Bigint.to_int_opt (begins b m r c) with Some i -> word b i | None -> 0
  let[@def] on_grid (b : bytes) (r : int) (c : int) = 0 <= r && Bigint.( < ) (Bigint.of_int r) (rows b) && 0 <= c && Bigint.( < ) (Bigint.of_int c) (columns b)
end
open Place
open Input_spec
open Input

let (byte_in @ total) (b : bytes) (i : {i : int | 0 <= i && i < Iarray.length b}) : {u : unit | Map_spec.byte b i = Map_spec.code (Iarray.Refined.get b i) && 0 <= Map_spec.byte b i && Map_spec.byte b i <= 255} =
  Map_spec.byte_def b i; Vox_iarray.at_get b i; let _c = Map_spec.code (Iarray.Refined.get b i) in ()

let (word_is @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b - 4}) : {u : unit | small b i = Says.word b i && -2_147_483_648 <= small b i && small b i <= 2_147_483_647} =
  small_def b i; four_bytes_def b i; Says.word_def b i; Says.top_def (Map_spec.byte b (i + 3)); byte_in b i; byte_in b (i + 1); byte_in b (i + 2); byte_in b (i + 3)
let (long_is @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b - 8}) : {u : unit | long b i = Says.long b i} =
  long_def b i; four_bytes_def b i; four_bytes_def b (i + 4); Says.long_def b i; Says.top_def (Map_spec.byte b (i + 7));
  byte_in b i; byte_in b (i + 1); byte_in b (i + 2); byte_in b (i + 3); byte_in b (i + 4); byte_in b (i + 5); byte_in b (i + 6); byte_in b (i + 7);
  let v7 = Bigint.of_int (Says.top (Map_spec.byte b (i + 7))) in let v6 = Says.longer v7 (Map_spec.byte b (i + 6)) in let v5 = Says.longer v6 (Map_spec.byte b (i + 5)) in
  let v4 = Says.longer v5 (Map_spec.byte b (i + 4)) in let v3 = Says.longer v4 (Map_spec.byte b (i + 3)) in let v2 = Says.longer v3 (Map_spec.byte b (i + 2)) in let v1 = Says.longer v2 (Map_spec.byte b (i + 1)) in
  Says.longer_def v7 (Map_spec.byte b (i + 6)); Says.longer_def v6 (Map_spec.byte b (i + 5)); Says.longer_def v5 (Map_spec.byte b (i + 4)); Says.longer_def v4 (Map_spec.byte b (i + 3));
  Says.longer_def v3 (Map_spec.byte b (i + 2)); Says.longer_def v2 (Map_spec.byte b (i + 1)); Says.longer_def v1 (Map_spec.byte b i)

type long_enough = {b : bytes | 136 <= Iarray.length b}
let (heads @ total) (b : long_enough) : {u : unit | head b 0 = Says.rows b && head b 1 = Says.columns b && head b 2 = Says.period b && head b 3 = Says.hectares b && head b 4 = Says.whole b} =
  head_def b 0; head_def b 1; head_def b 2; head_def b 3; head_def b 4; Says.rows_def b; Says.columns_def b; Says.period_def b; Says.hectares_def b; Says.whole_def b;
  long_is b 0; long_is b 8; long_is b 16; long_is b 24; long_is b 32
let (heads_of @ total) (b : long_enough) (m : {m : int | 0 <= m && m < 6}) : {u : unit | head b (5 + 2 * m) = Says.rows_of b m && head b (6 + 2 * m) = Says.columns_of b m} =
  head_def b (5 + 2 * m); head_def b (6 + 2 * m); Says.rows_of_def b m; Says.columns_of_def b m; long_is b (40 + 16 * m); long_is b (48 + 16 * m)

(* {1 Pixels} *)

(* A file with a grid that is allowed, and one that also has the right length. *)
type gridded = {b : long_enough | Bigint.( <= ) 1Z (head b 0) && Bigint.( <= ) 1Z (head b 1) && Bigint.( <= ) (places b) 16_777_216Z}
let (grid_is @ total) (b : gridded) :
    {u : unit | 0 < rows b && rows b <= 16_777_216 && 0 < cols b && cols b <= 16_777_216 && 0 < pixels b && pixels b <= 16_777_216 && Bigint.equal (Bigint.of_int (pixels b)) (Bigint.mul (Bigint.of_int (rows b)) (Bigint.of_int (cols b)))
      && Bigint.of_int (rows b) = Says.rows b && Bigint.of_int (cols b) = Says.columns b} =
  heads b; let h = head b 0 in let w = head b 1 in places_def b; rows_def b; cols_def b; pixels_def b;
  Exact.inside (Bigint.sub h 1Z) h w; Exact.inside (Bigint.sub w 1Z) w h; Exact.inside 0Z h w; whole_def h; whole_def w; whole_def (places b)
type laid = {b : gridded | Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.add 136Z (Bigint.mul 24Z (places b)))}

let (on_grid_is @ total) (b : gridded) (r : int) (c : int) : {u : unit | Says.on_grid b r c = (0 <= r && r < rows b && 0 <= c && c < cols b)} = grid_is b; Says.on_grid_def b r c

module Sums_of = struct
  open Bigint
  let (three @ total) (m : {m : t | m = 0Z || m = 1Z || m = 2Z || m = 3Z || m = 4Z || m = 5Z}) (h : t) (r : t) (w : t) (c : t) : {u : unit | (m * h + r) * w + c = m * (h * w) + (r * w + c)} = ()
end
(* The number of the pixel in row [r] and column [c] of map [m]. *)
let (pixel_is @ total) (b : laid) (m : {m : int | 0 <= m && m < 6}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let p = spot (cols b) r c in value b m p = Says.pixel b m r c && 0 <= p && p < pixels b && row (cols b) p = r && col (cols b) p = c} =
  grid_is b; places_def b; heads b; let h = rows b in let w = cols b in let n = pixels b in let p = spot w r c in
  spot_on h w n r c; spot_is w r c; value_def b m p; before_def n m; Says.pixel_def b m r c; Says.begins_def b m r c;
  Sums_of.three (Bigint.of_int m) (Bigint.of_int h) (Bigint.of_int r) (Bigint.of_int w) (Bigint.of_int c); word_is b (136 + 4 * (before n m + p))

let (accepted_laid @ total) (b : accepted) : {u : unit | 136 <= Iarray.length b && Bigint.( <= ) 1Z (head b 0) && Bigint.( <= ) 1Z (head b 1) && Bigint.( <= ) (places b) 16_777_216Z
    && Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.add 136Z (Bigint.mul 24Z (places b)))} = refused_def b
let (told_pixel @ total) (b : accepted) (m : {m : int | 0 <= m && m < 6}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let p = spot (cols b) r c in value b m p = Says.pixel b m r c && 0 <= p && p < pixels b && row (cols b) p = r && col (cols b) p = c && Says.on_grid b r c} =
  accepted_laid b; pixel_is b m r c; on_grid_is b r c
