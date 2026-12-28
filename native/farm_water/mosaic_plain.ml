(* Section 2 of the rule a second time, about the bytes of the file and the bytes that are given out. Nothing of the definition is used here:
   which byte is what is said by its place alone, with exact numbers. Maps are counted from 1 to K, bands and pixels from 0. *)
open Bigint

type file = char iarray
type bytes = int list

(* {1 Numbers} *)

(* The byte at place [i]. Outside the file it is 0. *)
let[@def] byte_at (b : file) (i : t) : int =
  match to_int_opt i with
  | None -> 0
  | Some i -> (match Vox_iarray.at b i with None -> 0 | Some c -> let v = Maps_spec.code_of c in if Stdlib.( < ) v 0 || Stdlib.( > ) v 255 then 0 else v)
(* Eight bytes, the lowest first. The highest one counts less by 256 from 128 on. *)
let[@def] eight (b0 : int) (b1 : int) (b2 : int) (b3 : int) (b4 : int) (b5 : int) (b6 : int) (b7 : int) : t =
  let top = if Stdlib.( <= ) b7 127 then of_int b7 else of_int b7 - 256Z in
  ((((((top * 256Z + of_int b6) * 256Z + of_int b5) * 256Z + of_int b4) * 256Z + of_int b3) * 256Z + of_int b2) * 256Z + of_int b1) * 256Z + of_int b0
let[@def] number (b : file) (n : t) : t =
  let c (h : t) = byte_at b (8Z * n + h) in eight (c 0Z) (c 1Z) (c 2Z) (c 3Z) (c 4Z) (c 5Z) (c 6Z) (c 7Z)
let[@def] length (b : file) : t = of_int (Iarray.length b)

(* Numbers 2, 3 and 4 of the file: K, B and P. *)
let[@def] maps (b : file) : t = number b 2Z
let[@def] bands (b : file) : t = number b 3Z
let[@def] pixels (b : file) : t = number b 4Z
(* The values begin behind two numbers for each map: B P of them for each map, and P for each band. *)
let[@def] value (b : file) (k : t) (band : t) (p : t) : t = number b (5Z + 2Z * maps b + pixels b * bands b * (k - 1Z) + pixels b * band + p)

(* {1 Why a file is refused}  Each reason alone. *)

let[@def transparent] outside (low : t) (v : t) (high : t) = v < low || high < v
let[@def transparent] gone (v : t) = v + 1_000_000_000_000_000_000Z = 0Z
(* Bands or pixels of a map from 1 to [k] are not B or P. *)
let[@def] rec some_unlike (b : file) (k : t) : bool = 1Z <= k && (number b (3Z + 2Z * k) <> bands b || number b (4Z + 2Z * k) <> pixels b || some_unlike b (k - 1Z))
[@@decreases if 1Z <= k then k else 0Z]
(* Some number from place [n] up to and without [stop] is no value. *)
let[@def] rec some_odd (b : file) (n : t) (stop : t) : bool = n < stop && ((not (gone (number b n)) && outside (-1_000_000_000_000Z) (number b n) 1_000_000_000_000Z) || some_odd b (n + 1Z) stop)
[@@decreases if n < stop then stop - n else 0Z]
let[@def] values_end (b : file) : t = 5Z + 2Z * maps b + pixels b * bands b * maps b
let[@def] wrong (b : file) (why : t) : bool =
  if why = 1Z then length b <= 39Z || outside 0Z (number b 0Z) 1Z || outside 0Z (number b 1Z) 1Z
  else if why = 21Z then outside 1Z (maps b) 100Z || outside 1Z (bands b) 100Z || outside 1Z (pixels b) 100_000_000Z
  else if why = 22Z then length b <> 8Z * values_end b || some_unlike b (maps b)
  else if why = 23Z then some_odd b (5Z + 2Z * maps b) (values_end b)
  else false
let[@def] is_refused (b : file) (why : t) : bool =
  wrong b why && (why = 1Z || (not (wrong b 1Z) && (why = 21Z || (not (wrong b 21Z) && (why = 22Z || not (wrong b 22Z))))))
let[@def] is_accepted (b : file) : bool = not (wrong b 1Z) && not (wrong b 21Z) && not (wrong b 22Z) && not (wrong b 23Z)

(* {1 The value of a pixel} *)

(* In whole numbers above -9,999,000,000 is from -9,998,999,999 on. *)
let[@def] is_good (b : file) (v : t) : bool = not (gone v) && (if number b 0Z = 0Z then -9_998_999_999Z <= v else -1Z < v)
(* Map [k] has a good value for pixel [p] in band [band] or a later one. *)
let[@def] rec good_from (b : file) (k : t) (band : t) (p : t) : bool = band < bands b && (is_good b (value b k band p) || good_from b k (band + 1Z) p)
[@@decreases if band < bands b then bands b - band else 0Z]
(* Map [k] settles the pixel: a map behind it is not looked at. *)
let[@def] settles (b : file) (k : t) (band : t) (p : t) : bool = if number b 1Z = 0Z then is_good b (value b k band p) else good_from b k 0Z p
let[@def] rec none_settles (b : file) (k : t) (band : t) (p : t) : bool = k <= 0Z || (not (settles b k band p) && none_settles b (k - 1Z) band p)
[@@decreases if 0Z < k then k else 0Z]
(* Each map from 1 to [k] with a good value here has a map in front of it that settles the pixel. *)
let[@def] rec all_hidden (b : file) (k : t) (band : t) (p : t) : bool =
  k <= 0Z || ((not (is_good b (value b k band p)) || not (none_settles b (k - 1Z) band p)) && all_hidden b (k - 1Z) band p)
[@@decreases if 0Z < k then k else 0Z]

(* {1 What is given out}  Nine bytes for each pixel of each band: the value, and the place of its map. *)

let[@def transparent] is_byte (c : int) = Stdlib.( <= ) 0 c && Stdlib.( <= ) c 255
let[@def] nine_right (b : file) (band : t) (p : t) (r : bytes) : bool =
  match r with
  | [ b0; b1; b2; b3; b4; b5; b6; b7; k ] ->
    is_byte b0 && is_byte b1 && is_byte b2 && is_byte b3 && is_byte b4 && is_byte b5 && is_byte b6 && is_byte b7
    && (let v = eight b0 b1 b2 b3 b4 b5 b6 b7 in let k = of_int k in
        if k = 0Z then gone v && all_hidden b (maps b) band p
        else 1Z <= k && k <= maps b && v = value b k band p && is_good b v && none_settles b (k - 1Z) band p)
  | _ -> false
(* [out] has the records from pixel [p] of band [band] on, and no other: pixel after pixel, and then the next band. *)
let[@def] rec all_right (b : file) (out : bytes list) (band : t) (p : t) : bool =
  match out with
  | [] -> band = bands b && p = 0Z
  | r :: later -> band < bands b && nine_right b band p r && (if p + 1Z = pixels b then all_right b later (band + 1Z) 0Z else all_right b later band (p + 1Z))

(* A file is refused for one reason, or all its pixels are given out. *)
type told = No of int | Yes of bytes list
let[@def] right (b : file) (r : told) : bool = match r with No why -> is_refused b (of_int why) | Yes out -> is_accepted b && all_right b out 0Z 0Z
