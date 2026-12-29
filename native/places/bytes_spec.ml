(* The numbers of a file. Definition.

   The whole file is a row of numbers of eight bytes each, the lowest byte first and the sign in the last. Number 0 is the first. *)

type bytes = char iarray

(* The number of byte [i], from 0 to 255, and -1 where there is none. *)
let[@def] at (b : bytes) (i : int) : int = match Vox_iarray.at b i with Some c -> let v : int = Maps_spec.code_of c in if 0 <= v && v < 256 then v else 0 | None -> -1

(* How many numbers the file has. Bytes behind the last whole one are not counted. *)
let[@def] count (b : bytes) : int = Int.Refined.div (Iarray.length b) 8

let largest : {v : int | v = 4_611_686_018_427_387_903} = 4_611_686_018_427_387_903
let lowest : {v : int | v = -4_611_686_018_427_387_904} = -4_611_686_018_427_387_904

(* The number of the eight bytes from [i] on. One that is no [int] of 63 bits is read as the largest or the smallest [int], which are out of
   every range of the rule. *)
let[@def] eight (b : bytes) (i : int) : int =
  let top = at b (i + 7) in
  if 64 <= top && top < 128 then largest
  else if 128 <= top && top < 192 then lowest
  else at b i + 256 * at b (i + 1) + 65_536 * at b (i + 2) + 16_777_216 * at b (i + 3)
    + 4_294_967_296 * at b (i + 4) + 1_099_511_627_776 * at b (i + 5) + 281_474_976_710_656 * at b (i + 6)
    + 72_057_594_037_927_936 * (if top < 128 then top else top - 256)

(* Number [k], and 0 where there is none. *)
let[@def] number (b : bytes) (k : int) : int = if 0 <= k && k < count b then eight b (8 * k) else 0
(* All numbers from [k] on. *)
let[@def] rec numbers (b : bytes) (k : int) : int list = if 0 <= k && k < count b then number b k :: numbers b (k + 1) else []
[@@decreases let k : int = k in if 0 <= k && k < count b then count b - k else 0]
