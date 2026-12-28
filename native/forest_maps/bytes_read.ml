(* The code that reads the numbers of an input file. The file is a string, and nothing of it is copied. *)
open Bytes_spec
module View = Vox_string_view

let[@inline] (byte_of @ total) (s : string) (i : int) : {v : int | v = Map_spec.byte (View.contents s) i} =
  ghost_ (Map_spec.byte_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then Map_spec.code (View.get s i) else -1

let[@inline] (small_of @ total) (s : string) (i : int) : {v : int | v = small (View.contents s) i} =
  ghost_ (small_def (View.contents s) i);
  let v = byte_of s i + 256 * byte_of s (i + 1) + 65_536 * byte_of s (i + 2) + 16_777_216 * byte_of s (i + 3) in
  if v < 2_147_483_648 then v else v - 4_294_967_296

let (large_of @ total) (s : string) (i : int) : {v : int | v = large (View.contents s) i} =
  ghost_ (large_def (View.contents s) i);
  let top = byte_of s (i + 7) in
  if 64 <= top && top < 128 then largest
  else if 128 <= top && top < 192 then smallest_int
  else byte_of s i + 256 * byte_of s (i + 1) + 65_536 * byte_of s (i + 2) + 16_777_216 * byte_of s (i + 3)
    + 4_294_967_296 * byte_of s (i + 4) + 1_099_511_627_776 * byte_of s (i + 5) + 281_474_976_710_656 * byte_of s (i + 6)
    + 72_057_594_037_927_936 * (if top < 128 then top else top - 256)
