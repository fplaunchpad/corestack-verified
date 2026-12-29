(* The two questions: how a file is laid out, why one is refused, and the lines of its answer. Definition. [b] is the file, and README.md has the same as
   tables. A number of the file that is [missing] stands for M. *)
open Number_spec
open Pixel_spec
open Group_spec
open Ring_spec

let[@def] there (v : int) : int option = if v = missing then None else Some v
let[@def] big (v : int) : Bigint.t = Bigint.of_int v
let[@def] big_there (v : int) : Bigint.t option = if v = missing then None else Some (Bigint.of_int v)
(* The product of two numbers, and 0 when it is no [int]. *)
let[@def] times (v : int) (w : int) : int = match Bigint.to_int_opt (Bigint.mul (Bigint.of_int v) (Bigint.of_int w)) with Some u -> u | None -> 0
(* The [n] numbers from place [at] on. *)
let[@def] rec run (b : bytes) (at : int) (n : int) : int list = if 0 < n then number b at :: run b (at + 1) (n - 1) else []
[@@decreases let n : int = n in if 0 < n then n else 0]
(* Each of the [n] numbers from [at] on is from [low] to [high], or missing where that is allowed. *)
let[@def] fits (v : int) (low : int) (high : int) (gaps : bool) : bool = (low <= v && v <= high) || (gaps && v = missing)
let[@def] rec all_fit (b : bytes) (at : int) (n : int) (low : int) (high : int) (gaps : bool) : bool =
  if 0 < n then fits (number b (at + n - 1)) low high gaps && all_fit b at (n - 1) low high gaps else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Groups}  The numbers of the file: 1, n, G, T, lo, hi, least, a, b; the length of each list, or -1 for the word all; the lists; the weights; the
   classes; the images, one behind the other. *)

let[@def] pixels (b : bytes) : int = number b 1
let[@def] groups (b : bytes) : int = number b 2
let[@def] images (b : bytes) : int = number b 3
let[@def] list_length (b : bytes) (j : int) : int = number b (9 + j)
(* Where list [j] begins, and behind the last list where the weights begin. *)
let[@def] rec list_start (b : bytes) (j : int) : int =
  if 0 < j then list_start b (j - 1) + (if list_length b (j - 1) < 0 then 0 else list_length b (j - 1)) else 9 + groups b
[@@decreases let j : int = j in if 0 < j then j else 0]
let[@def] weights_start (b : bytes) : int = list_start b (groups b)
let[@def] classes_start (b : bytes) : int = weights_start b + pixels b
let[@def] image_start (b : bytes) (t : int) : int = weights_start b + 2 * pixels b + times t (pixels b)

let[@def] group_of (b : bytes) (j : int) : group = if list_length b j = -1 then All else Listed (run b (list_start b j) (list_length b j))
(* Pixel [i] with its value in image [t]. Without an image, for [t] = -1, it has no value. *)
let[@def] pixel_at (b : bytes) (t : int) (i : int) : pixel =
  { weight = big (number b (weights_start b + i)); kind = there (number b (classes_start b + i));
    value = (if t < 0 then None else kept (number b 4) (number b (image_start b t + i)) (number b 5)) }
(* The pixels from [i] on. *)
let[@def] rec pixels_from (b : bytes) (t : int) (i : int) : pixel list = if 0 <= i && i < pixels b then pixel_at b t i :: pixels_from b t (i + 1) else []
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]

(* {2 Refusals}  In the order of the rule. 2 is no reason of the rule: the file is longer or shorter than its lists and images. *)

let[@def] rec lengths_right (b : bytes) (j : int) : bool =
  if 0 < j then (list_length b (j - 1) = -1 || (1 <= list_length b (j - 1) && list_length b (j - 1) <= 256)) && lengths_right b (j - 1) else true
[@@decreases let j : int = j in if 0 < j then j else 0]
let[@def] counts_right (b : bytes) : bool =
  0 <= pixels b && pixels b <= 10_000_000 && 1 <= groups b && groups b <= 300 && 0 <= images b && images b <= 1_000 && Bigint.( <= ) (Bigint.mul (big (images b)) (big (pixels b))) 1_000_000_000Z
let[@def] limits_right (b : bytes) : bool = fits (number b 4) (-10_000_000_000_000) 10_000_000_000_000 false && fits (number b 5) (-10_000_000_000_000) 10_000_000_000_000 false && number b 4 <= number b 5
let[@def] groups_refusal (b : bytes) : int =
  if not (counts_right b) then 11
  else if count b < 9 + groups b then 2
  else if not (lengths_right b (groups b)) then 11
  else if Iarray.length b <> 8 * image_start b (images b) then 2
  else if not (all_fit b (weights_start b) (pixels b) 1 1_000_000_000_000 false) then 12
  else if not (all_fit b (classes_start b) (pixels b) 0 255 true && all_fit b (9 + groups b) (weights_start b - (9 + groups b)) 0 255 false) then 13
  else if not (limits_right b) then 14
  else if not (all_fit b (image_start b 0) (times (images b) (pixels b)) (-10_000_000_000_000) 10_000_000_000_000 true) then 15
  else if not (fits (number b 6) 0 1_000_000 false) then 16
  else if not (fits (number b 7) 1 1_000_000_000 false && fits (number b 8) 1 1_000_000_000_000 false) then 17
  else 0

(* {2 The answer} *)

(* Group [j] in the images from [t] on. *)
let[@def] rec images_answer (b : bytes) (j : int) (t : int) (rest : field list) : field list =
  if 0 <= t && t < images b then
    image_fields (big (number b 6)) (big (number b 7)) (big (number b 8)) (big (pixels b)) (tally_of (group_of b j) (pixels_from b t 0)) (images_answer b j (t + 1) rest)
  else rest
[@@decreases let t : int = t in let n : int = images b in if 0 <= t && t < n then n - t else 0]
(* The groups from [j] on, each with m, S and its share, and then all images of the groups from [j] on. *)
let[@def] rec groups_answer (b : bytes) (whole : Bigint.t) (j : int) (rest : field list) : field list =
  if 0 <= j && j < groups b then group_fields (big (pixels b)) whole (tally_of (group_of b j) (pixels_from b (-1) 0)) (groups_answer b whole (j + 1) rest) else rest
[@@decreases let j : int = j in let n : int = groups b in if 0 <= j && j < n then n - j else 0]
let[@def] rec all_images (b : bytes) (j : int) : field list = if 0 <= j && j < groups b then images_answer b j 0 (all_images b (j + 1)) else []
[@@decreases let j : int = j in let n : int = groups b in if 0 <= j && j < n then n - j else 0]
let[@def] groups_fields (b : bytes) : field list =
  let l = pixels_from b (-1) 0 in area_fields l (groups_answer b (weights l) 0 (all_images b 0))

(* {1 Rings}  The numbers of the file: 2, n, R, how many classes are wanted, px, py, h, kx, ky, inner, step; the wanted classes; x of each pixel; y of each
   pixel; the classes; the heights. *)

let[@def] asked_for (b : bytes) : int = number b 3
let[@def] spots_start (b : bytes) : int = 11 + asked_for b
let[@def] point_of (b : bytes) : point =
  { px = big (number b 4); py = big (number b 5); h = big_there (number b 6); kx = big (number b 7); ky = big (number b 8); inner = big (number b 9); step = big (number b 10);
    rings = number b 2; wanted = run b 11 (asked_for b) }
let[@def] spot_at (b : bytes) (i : int) : spot =
  let s = spots_start b in let n = pixels b in
  { x = big (number b (s + i)); y = big (number b (s + n + i)); class_ = there (number b (s + 2 * n + i)); height = big_there (number b (s + 3 * n + i)) }
let[@def] rec codes_from (b : bytes) (i : int) : field list = if 0 <= i && i < pixels b then code (point_of b) (spot_at b i) :: codes_from b (i + 1) else []
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]

let[@def] is_east (v : int) : bool = fits v (-180_000_000_000) 180_000_000_000 false
let[@def] rings_refusal (b : bytes) : int =
  let s = spots_start b in let n = pixels b in
  if not (0 <= n && n <= 10_000_000 && 1 <= number b 2 && number b 2 <= 255 && 1 <= asked_for b && asked_for b <= 256) then 21
  else if Iarray.length b <> 8 * (s + 4 * n) then 2
  else if not (is_east (number b 4) && fits (number b 5) (-60_000_000_000) 60_000_000_000 false) then 22
  else if not (fits (number b 7) 1 112_000_000 false && fits (number b 8) 1 112_000_000 false) then 23
  else if not (fits (number b 9) 0 10_000_000 false && fits (number b 10) 1 10_000_000 false) then 24
  else if not (all_fit b s n (-180_000_000_000) 180_000_000_000 false && all_fit b (s + n) n (-60_000_000_000) 60_000_000_000 false) then 25
  else if not (all_fit b (s + 2 * n) n 0 255 true && all_fit b 11 (asked_for b) 0 255 false) then 26
  else if not (fits (number b 6) (-100_000) 1_000_000 true && all_fit b (s + 3 * n) n (-100_000) 1_000_000 true) then 27
  else 0

(* {1 A file}  1: it is no question. *)

let[@def] refusal (b : bytes) : int =
  if number b 0 = 1 && 9 <= count b then groups_refusal b else if number b 0 = 2 && 11 <= count b then rings_refusal b else 1
let[@def] fields (b : bytes) : field list =
  let why = refusal b in
  if why <> 0 then [ Number (Bigint.of_int why) ] else Number 0Z :: (if number b 0 = 1 then groups_fields b else codes_from b 0)
