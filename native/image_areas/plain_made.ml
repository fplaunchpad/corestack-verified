(* Questions 3 and 4 a second time. Both put rows together for question 1, with places that are counted from the end of the file, and the second statement of
   question 1 says what the figures about such a row are. *)
open File_spec
open Plain
open Plain_groups

(* {1 A series with class maps}  1 to 3 are C, a' and b'. The numbers of question 1 begin at 4. At the end of the file each image names its class map, before that
   stand the images, and before these the class maps. *)

let[@def] kinds (b : file) : int = as_int (whole b 1)
let[@def] core (b : file) : file = Cut (b, 4, count b - 4)
(* The first of the names, of the images and of the class maps, in [core b]. *)
let[@def] first_name (b : file) : int = count b - 4 - dates (core b)
let[@def] first_image (b : file) : int = first_name b - stretch (dates (core b)) (many (core b))
let[@def] first_map (b : file) : int = first_image b - stretch (kinds b) (many (core b))
let[@def] year (b : file) (c : int) : file =
  let q = core b in let n = many q in
  Joined (Cut (q, 0, first_map b), Joined (Cut (q, first_map b + stretch c n, n), Cut (q, first_image b, first_name b - first_image b)))
let[@def] named (b : file) (t : int) : int = as_int (whole (core b) (first_name b + t)) - 1

(* What is left of [a] behind the figures of the groups from [j] on, and [None] when one of them is wrong. *)
let[@def] rec year_says (b : file) (p : file) (j : int) (a : Pixel_spec.field list) : Pixel_spec.field list option =
  if 0 <= j && j < sorts p then
    (match a with
     | m :: s :: share :: other :: rest -> if group_says p j m s share && rounded other (Bigint.mul (whole b 2) (closed p j 0 Load)) (whole b 3) then year_says b p (j + 1) rest else None
     | _ -> None)
  else Some a
[@@decreases let j : int = j in let n : int = sorts p in if 0 <= j && j < n then n - j else 0]
let[@def] rec years_say (b : file) (c : int) (a : Pixel_spec.field list) : Pixel_spec.field list option =
  if 0 <= c && c < kinds b then
    (match a with
     | open_ :: rest -> let p = year b c in if is_number open_ (area_of p true (many p)) then (match year_says b p 0 rest with None -> None | Some more -> years_say b (c + 1) more) else None
     | _ -> None)
  else Some a
[@@decreases let c : int = c in let n : int = kinds b in if 0 <= c && c < n then n - c else 0]
let[@def] rec date_says (p : file) (t : int) (j : int) (a : Pixel_spec.field list) : Pixel_spec.field list option =
  if 0 <= j && j < sorts p then
    (match a with mean :: why :: k :: ks :: share :: rest -> if image_says p j t mean why k ks share then date_says p t (j + 1) rest else None | _ -> None)
  else Some a
[@@decreases let j : int = j in let n : int = sorts p in if 0 <= j && j < n then n - j else 0]
let[@def] rec dates_say (b : file) (t : int) (a : Pixel_spec.field list) : bool =
  if 0 <= t && t < dates (core b) then (match date_says (year b (named b t)) t 0 a with None -> false | Some rest -> dates_say b (t + 1) rest) else (match a with [] -> true | _ -> false)
[@@decreases let t : int = t in let n : int = dates (core b) in if 0 <= t && t < n then n - t else 0]
let[@def] series_says (b : file) (a : Pixel_spec.field list) : bool =
  match a with
  | n :: all :: rest ->
    let p = year b 0 in is_number n (whole p 1) && is_number all (area_of p false (many p)) && (match years_say b 0 rest with None -> false | Some more -> dates_say b 0 more)
  | _ -> false

(* How many numbers the file has to have. *)
let[@def] series_needs (b : file) : Bigint.t =
  let q = core b in Bigint.add (Bigint.add 4Z (needed q)) (Bigint.add (whole q 3) (Bigint.mul (Bigint.sub (whole b 1) 1Z) (whole q 1)))
let[@def] series_reason (b : file) : Bigint.t =
  let q = core b in let why = groups_reason (year b 0) in
  if wrong_count q || outside 1Z (whole b 1) 1_000Z || Bigint.( < ) 1_000_000_000Z (Bigint.mul (whole b 1) (whole q 1)) then 11Z
  else if count q < 9 + sorts q then 2Z
  else if wrong_list q (sorts q) then 11Z
  else if not (Bigint.equal (Bigint.of_int (extent b)) (Bigint.mul 8Z (series_needs b))) then 2Z
  else if Bigint.equal why 12Z then why
  else if some_strange q (first_map b) (first_image b - first_map b) 0Z 255Z then 13Z
  else if not (Bigint.equal why 0Z) then why
  else if some_outside q (first_name b) (dates q) 1Z (whole b 1) then 18Z
  else if outside 1Z (whole b 2) 1_000_000_000Z || outside 1Z (whole b 3) 1_000_000_000_000Z then 19Z
  else 0Z

(* {1 Rings with their groups}  Question 2 begins at 1, and question 1 where it ends. *)

(* How many numbers question 2 has, when its counts are right. *)
let[@def] ring_needs (b : file) : int =
  if outside 0Z (whole b 2) 10_000_000Z || outside 1Z (whole b 4) 256Z then 11 else as_int (Bigint.add (Bigint.add 11Z (whole b 4)) (Bigint.mul 4Z (whole b 2)))
let[@def] rings_part (b : file) : file = Cut (b, 1, ring_needs b)
let[@def] groups_part (b : file) : file = Cut (b, 1 + ring_needs b, count b - (1 + ring_needs b))
(* The code of a pixel by its marks, as a class: 0, the number of its ring, or the number for M. *)
let[@def] mark (r : file) (i : int) : int =
  let k = Plain_rings.ring_number r i in
  match Plain_rings.lesser (if k = 0 then 0 else 2) (Plain_rings.lesser (Plain_rings.class_mark r i) (Plain_rings.height_mark r i)) with 0 -> 0 | 1 -> as_int (no_value ()) | _ -> k
let[@def] rec marks (r : file) (i : int) : int list = if 0 <= i && i < Plain_rings.many r then mark r i :: marks r (i + 1) else []
[@@decreases let i : int = i in let n : int = Plain_rings.many r in if 0 <= i && i < n then n - i else 0]
let[@def] marked (b : file) : file =
  let q = groups_part b in let images = stretch (dates q) (many q) in let s = count q - images in Joined (Cut (q, 0, s), Joined (Given (marks (rings_part b) 0), Cut (q, s, images)))
let[@def] both_reason (b : file) : Bigint.t =
  let q = groups_part b in let why = Plain_rings.rings_reason (rings_part b) in
  if Bigint.equal why 21Z then why
  else if count b < 10 + ring_needs b || not (Bigint.equal (whole q 0) 1Z) then 2Z
  else if not (Bigint.equal why 0Z) then why
  else if wrong_count q then 11Z
  else if count q < 9 + sorts q then 2Z
  else if wrong_list q (sorts q) then 11Z
  else if not (Bigint.equal (whole q 1) (whole b 2)) || not (Bigint.equal (Bigint.of_int (extent b)) (Bigint.mul 8Z (Bigint.sub (Bigint.add (Bigint.of_int (1 + ring_needs b)) (needed q)) (whole q 1)))) then 2Z
  else groups_reason (marked b)
