(* One map from the maps of several zones: section 2 of the rule. Definition, from the bytes of a file to those that are given out.

   A file is a row of numbers of 8 bytes with a sign, the lowest byte first. Number 0 is [low], 1 is [by], then the number of maps, of bands
   and of pixels. Then come two numbers for each map, its bands and its pixels, and then the values: map after map, in it band after band,
   and in this pixel after pixel. *)
open Text_spec

(* {1 The numbers of a file} *)

(* Byte [i], and 0 outside the file. A character is one of 0 to 255; this says it once more, as Vox does not know it. *)
let[@def] octet (b : characters) (i : int) : int = let c = at b i in if 0 <= c && c <= 255 then c else 0
let[@def] four (b : characters) (i : int) : int = octet b i + 256 * octet b (i + 1) + 65_536 * octet b (i + 2) + 16_777_216 * octet b (i + 3)
(* The upper four bytes with their sign. *)
let[@def] upper (b : characters) (i : int) : int = let v = four b i in if v < 2_147_483_648 then v else v - 4_294_967_296
(* Number [n] of the file, from 0 on. *)
let[@def] word (b : characters) (n : int) : Bigint.t = Bigint.add (Bigint.of_int (four b (8 * n))) (Bigint.mul 4_294_967_296Z (Bigint.of_int (upper b (8 * n + 4))))
(* As a number of the machine, and -1 when it does not fit there. *)
let[@def] whole (v : Bigint.t) : int = match Bigint.to_int_opt v with Some v -> v | None -> -1

let[@def] maps (b : characters) : int = whole (word b 2)
let[@def] bands (b : characters) : int = whole (word b 3)
let[@def] pixels (b : characters) : int = whole (word b 4)
(* How many values a map has. *)
let[@def] size (b : characters) : int = whole (Bigint.mul (Bigint.of_int (bands b)) (Bigint.of_int (pixels b)))
(* The place of the first value of map [k], counted from 0; for the number of maps it is the end of the file. *)
let[@def] rec start (b : characters) (k : int) : int = if 0 < k then start b (k - 1) + size b else 5 + 2 * maps b
[@@decreases let k : int = k in if 0 < k then k else 0]
(* Value [j] of map [k]. *)
let[@def] value (b : characters) (k : int) (j : int) : Bigint.t = word b (start b k + j)

(* {1 Refusals}  1: no such file. 21, 22 and 23 are [size], [map] and [value]. 0: none. *)

let[@def] between (low : int) (v : Bigint.t) (high : int) : bool = Bigint.( <= ) (Bigint.of_int low) v && Bigint.( <= ) v (Bigint.of_int high)
(* The maps from [k] on have the bands and the pixels that are asked for. *)
let[@def] rec maps_fit (b : characters) (k : int) : bool =
  k < 0 || maps b <= k || (Bigint.equal (word b (5 + 2 * k)) (word b 3) && Bigint.equal (word b (6 + 2 * k)) (word b 4) && maps_fit b (k + 1))
[@@decreases let k : int = k in if 0 <= k && k < maps b then maps b - k else 0]
let[@def] is_missing (v : Bigint.t) : bool = Bigint.equal v (-1_000_000_000_000_000_000Z)
let[@def] is_allowed (v : Bigint.t) : bool = is_missing v || between (-1_000_000_000_000) v 1_000_000_000_000
(* The numbers of the file from [n] up to and without [stop]. *)
let[@def] rec all_allowed (b : characters) (n : int) (stop : int) : bool = n < 0 || stop <= n || (is_allowed (word b n) && all_allowed b (n + 1) stop)
[@@decreases let n : int = n in let stop : int = stop in if 0 <= n && n < stop then stop - n else 0]

let[@def] refusal (b : characters) : int =
  if Iarray.length b < 40 || not (between 0 (word b 0) 1) || not (between 0 (word b 1) 1) then 1
  else if not (between 1 (word b 2) 100) || not (between 1 (word b 3) 100) || not (between 1 (word b 4) 100_000_000) then 21
  else if Iarray.length b <> 8 * start b (maps b) || not (maps_fit b 0) then 22
  else if not (all_allowed b (start b 0) (start b (maps b))) then 23
  else 0

(* {1 The value of a pixel} *)

(* [low] is 0 for [mark] and 1 for [zero]. *)
let[@def] is_there (b : characters) (v : Bigint.t) : bool =
  not (is_missing v) && (if Bigint.equal (word b 0) 0Z then Bigint.( < ) (-9_999_000_000Z) v else Bigint.( <= ) 0Z v)

(* [by] is 0 for [band]: the first map from [k] on in which value [j] is there, counted from 1, and 0 when there is none. *)
let[@def] rec first_there (b : characters) (k : int) (j : int) : int =
  if 0 <= k && k < maps b then (if is_there b (value b k j) then k + 1 else first_there b (k + 1) j) else 0
[@@decreases let k : int = k in if 0 <= k && k < maps b then maps b - k else 0]
(* [by] is 1 for [pixel]: some of the values [j], [j] + P and so on is there; these are one pixel in one band after the other. *)
let[@def] rec some_band (b : characters) (k : int) (j : int) : bool = 0 <= j && j < size b && 0 < pixels b && (is_there b (value b k j) || some_band b k (j + pixels b))
[@@decreases let j : int = j in if 0 <= j && j < size b then size b - j else 0]
let[@def] rec first_with (b : characters) (k : int) (p : int) : int =
  if 0 <= k && k < maps b then (if some_band b k p then k + 1 else first_with b (k + 1) p) else 0
[@@decreases let k : int = k in if 0 <= k && k < maps b then maps b - k else 0]
(* The map for value [j], which is one of pixel [p]. *)
let[@def] taken_from (b : characters) (p : int) (j : int) : int =
  if Bigint.equal (word b 1) 0Z then first_there b 0 j
  else let k = first_with b 0 p in if 0 < k && is_there b (value b (k - 1) j) then k else 0

(* {1 What is given out}  For each value 9 bytes: the value as a number of 8 bytes, and the place of its map. *)

let[@def] low_byte (v : Bigint.t) : int = match Bigint.to_int_opt (Bigint.modulo v 256Z) with Some d -> d | None -> 0
(* The [n] lowest bytes of [v], and then [k]. *)
let[@def] rec lowest (n : int) (v : Bigint.t) (k : int) : text = if 0 < n then low_byte v :: lowest (n - 1) (Bigint.div v 256Z) k else [ k ]
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] record (b : characters) (p : int) (j : int) : text =
  let k = taken_from b p j in lowest 8 (if 0 < k then value b (k - 1) j else -1_000_000_000_000_000_000Z) k
(* From value [j] on, which is one of pixel [p]. *)
let[@def] rec records (b : characters) (p : int) (j : int) : text list =
  if 0 <= j && j < size b then record b p j :: records b (if p + 1 < pixels b then p + 1 else 0) (j + 1) else []
[@@decreases let j : int = j in if 0 <= j && j < size b then size b - j else 0]

type result = Refused of int | Given of text list
let[@def] result (b : characters) : result = let why = refusal b in if why <> 0 then Refused why else Given (records b 0 0)
