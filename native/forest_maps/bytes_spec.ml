(* Numbers as bytes, in the input and in the output files. Definition.

   The lowest byte is the first one. A number of eight bytes and one of four have a sign. *)
type bytes = Map_spec.bytes

(* The number of the four bytes from [i] on. *)
let[@def] small (b : bytes) (i : int) =
  let v = Map_spec.byte b i + 256 * Map_spec.byte b (i + 1) + 65_536 * Map_spec.byte b (i + 2) + 16_777_216 * Map_spec.byte b (i + 3) in
  if v < 2_147_483_648 then v else v - 4_294_967_296

let largest : {v : int | v = 4_611_686_018_427_387_903} = 4_611_686_018_427_387_903
let smallest_int : {v : int | v = -4_611_686_018_427_387_904} = -4_611_686_018_427_387_904

(* The number of the eight bytes from [i] on. One that is no [int] of 63 bits is read as the largest or the smallest [int]. No range that is
   asked for anywhere reaches these two. *)
let[@def] large (b : bytes) (i : int) =
  let top = Map_spec.byte b (i + 7) in
  if 64 <= top && top < 128 then largest
  else if 128 <= top && top < 192 then smallest_int
  else Map_spec.byte b i + 256 * Map_spec.byte b (i + 1) + 65_536 * Map_spec.byte b (i + 2) + 16_777_216 * Map_spec.byte b (i + 3)
    + 4_294_967_296 * Map_spec.byte b (i + 4) + 1_099_511_627_776 * Map_spec.byte b (i + 5) + 281_474_976_710_656 * Map_spec.byte b (i + 6)
    + 72_057_594_037_927_936 * (if top < 128 then top else top - 256)

(* {1 What is written} *)

let[@def] low (v : int) = Int.Refined.rem v 256
let[@def] rest (v : int) = Int.Refined.div v 256
(* The four bytes of a number, and the one byte of a number from -128 to 127, before what comes after them. *)
let[@def] four (v : int) (after : int list) : int list =
  let v = if v < 0 then v + 4_294_967_296 else v in
  low v :: low (rest v) :: low (rest (rest v)) :: low (rest (rest (rest v))) :: after
let[@def] one (v : int) (after : int list) : int list = (if v < 0 then v + 256 else v) :: after
