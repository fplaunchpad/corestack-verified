(* Questions 3 and 4, which are answered by question 1 about rows that are put together from the numbers of the file, and all four questions together.
   Definition. *)
open File_spec
open Pixel_spec
open Group_spec
open Asked_spec

(* {1 A series with class maps}  The numbers of the file: 3, C, a', b'; then the numbers of question 1, with C class maps in the place of the one; then for
   each image the number of its class map, from 1 to C. *)

let[@def] maps (b : file) : int = number b 1
let[@def] inner (b : file) : file = Cut (b, 4, count b - 4)
(* Where the class maps begin in [inner b]. *)
let[@def] maps_start (b : file) : int = let q = inner b in weights_start q + pixels q
let[@def] names_start (b : file) : int = let q = inner b in maps_start b + times (maps b) (pixels q) + times (images q) (pixels q)
(* Question 1 with class map [c], counted from 0, and all images. *)
let[@def] with_map (b : file) (c : int) : file =
  let q = inner b in let n = pixels q in let s = maps_start b in
  Joined (Cut (q, 0, s), Joined (Cut (q, s + times c n, n), Cut (q, s + times (maps b) n, times (images q) n)))
(* The class map of image [t], counted from 0. *)
let[@def] map_of (b : file) (t : int) : int = number (inner b) (names_start b + t) - 1

(* 11 to 17 are the reasons of question 1, where the classes of all maps count. 18: an image names a class map that is not there. 19: a' or b'. *)
let[@def] series_refusal (b : file) : int =
  let q = inner b in let n = pixels q in let c = maps b in
  if not (counts_right q && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (big c) (big n)) 1_000_000_000Z) then 11
  else if count q < 9 + groups q then 2
  else if not (lengths_right q (groups q)) then 11
  else if extent b <> 8 * (4 + names_start b + images q) then 2
  else begin
    let why = groups_refusal (with_map b 0) in
    if why = 12 then 12
    else if not (all_fit q (maps_start b) (times c n) 0 255 true) then 13
    else if why <> 0 then why
    else if not (all_fit q (names_start b) (images q) 1 c false) then 18
    else if not (fits (number b 2) 1 1_000_000_000 false && fits (number b 3) 1 1_000_000_000_000 false) then 19
    else 0 end

(* The sum of the weights in another unit, rounded once. *)
let[@def] in_unit (b : file) (s : Bigint.t) : Bigint.t = nearest (Bigint.mul s (big (number b 2))) (big (number b 3))
(* The groups from [j] on with the classes of the row [p] of question 1: the figures of question 1 and S in the other unit. *)
let[@def] rec map_groups (b : file) (p : file) (j : int) (rest : field list) : field list =
  if 0 <= j && j < groups p then begin
    let l = pixels_from p (-1) 0 in let t = tally_of (group_of p j) l in
    group_fields (big (pixels p)) (weights l) t (Number (in_unit b t.s) :: map_groups b p (j + 1) rest) end
  else rest
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]
(* The class maps from [c] on: the weight of the pixels without a class, and the groups. *)
let[@def] rec all_maps (b : file) (c : int) (rest : field list) : field list =
  if 0 <= c && c < maps b then begin
    let p = with_map b c in Number (weights (without_class (pixels_from p (-1) 0))) :: map_groups b p 0 (all_maps b (c + 1) rest) end
  else rest
[@@decreases let c : int = c in let n : int = maps b in if 0 <= c && c < n then n - c else 0]
(* The groups from [j] on in image [t] of the row [p] of question 1. *)
let[@def] rec image_groups (p : file) (t : int) (j : int) (rest : field list) : field list =
  if 0 <= j && j < groups p then
    image_fields (big (number p 6)) (big (number p 7)) (big (number p 8)) (big (pixels p)) (tally_of (group_of p j) (pixels_from p t 0)) (image_groups p t (j + 1) rest)
  else rest
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]
(* The images from [t] on, each with the classes of its own map. *)
let[@def] rec series (b : file) (t : int) : field list =
  if 0 <= t && t < images (inner b) then image_groups (with_map b (map_of b t)) t 0 (series b (t + 1)) else []
[@@decreases let t : int = t in let n : int = images (inner b) in if 0 <= t && t < n then n - t else 0]
let[@def] series_fields (b : file) : field list =
  let l = pixels_from (with_map b 0) (-1) 0 in Number (size l) :: Number (weights l) :: all_maps b 0 (series b 0)

(* {1 Rings with their groups}  The numbers of the file: 4; then the numbers of question 2; then those of question 1 without its classes, for the same
   pixels. *)

let[@def] ring_long (a : file) : int = if 0 <= pixels a && pixels a <= 10_000_000 && 1 <= asked_for a && asked_for a <= 256 then spots_start a + 4 * pixels a else 11
let[@def] ring_row (b : file) : file = Cut (b, 1, ring_long (Cut (b, 1, count b - 1)))
let[@def] behind_rings (b : file) : file = let m = 1 + count (ring_row b) in Cut (b, m, count b - m)
(* A code as a class of question 1. *)
let[@def] as_class (f : field) : int = match f with Number v -> (match Bigint.to_int_opt v with Some c -> c | None -> missing) | _ -> missing
let[@def] rec as_classes (l : field list) : int list = match l with [] -> [] | f :: later -> as_class f :: as_classes later
(* Question 1 with the answer of question 2 in the place of the classes. *)
let[@def] with_codes (b : file) : file =
  let q = behind_rings b in let s = weights_start q + pixels q in
  Joined (Cut (q, 0, s), Joined (Given (as_classes (codes_from (ring_row b) 0)), Cut (q, s, times (images q) (pixels q))))

(* The reasons of question 2, and then those of question 1. *)
let[@def] both_refusal (b : file) : int =
  let r = ring_row b in let q = behind_rings b in let why = rings_refusal r in
  if why = 21 then 21
  else if count b < 1 + count r + 9 || number q 0 <> 1 then 2
  else if why <> 0 then why
  else if not (counts_right q) then 11
  else if count q < 9 + groups q then 2
  else if not (lengths_right q (groups q)) then 11
  else if pixels q <> pixels r || extent b <> 8 * (1 + count r + weights_start q + pixels q + times (images q) (pixels q)) then 2
  else groups_refusal (with_codes b)

(* {1 A file}  1: it is no question. *)

let[@def] asks (b : file) (kind : int) (least : int) : bool = number b 0 = kind && least <= count b
let[@def] refusal (b : file) : int =
  if asks b 1 9 then groups_refusal b
  else if asks b 2 11 then rings_refusal b
  else if asks b 3 13 && number b 4 = 1 then series_refusal b
  else if asks b 4 12 && number b 1 = 2 then both_refusal b
  else 1
let[@def] fields (b : file) : field list =
  let why = refusal b in
  if why <> 0 then [ Number (Bigint.of_int why) ]
  else Number 0Z :: (if number b 0 = 1 then groups_fields b else if number b 0 = 2 then codes_from b 0 else if number b 0 = 3 then series_fields b else groups_fields (with_codes b))
