(* The areas of the patches as they are added up. One pass over the pixels adds each area at the first pixel of its patch. A sum stops at
   10^17, which is above every limit. The place has the sum, and -1 less the sum when a pixel so far has a doubtful neighbour. *)
open Walk_spec
open Window_spec
open File_spec
open Answer_spec

let[@def] capped (area : Bigint.t) = if Bigint.( <= ) 100_000_000_000_000_000Z area then 100_000_000_000_000_000 else whole area
let[@def] coded (area : Bigint.t) (doubt : bool) = let s = capped area in if doubt then -1 - s else s
(* After [n] pixels. *)
type part = { file : bytes; field : field; join : join; begin_ : int iarray; n : int }
let[@def] is_sum (k : part) (q : int) (v : int) = v = coded (patch_area k.file k.begin_ q k.n) (patch_open k.field k.join k.begin_ q k.n)
let[@def] summed_up (k : part) (a : int iarray) = Iarray.length a = pixels k.file && Fill.every (is_sum k) a 0 (pixels k.file)

(* The code of a place after one more pixel. *)
let[@def] added (v : int) (more : int) (doubt : bool) =
  let s = if v < 0 then -1 - v else v in
  let s = if 100_000_000_000_000_000 <= s + more then 100_000_000_000_000_000 else s + more in
  if doubt || v < 0 then -1 - s else s
