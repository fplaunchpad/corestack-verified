(* Which inputs are accepted: section 5 of the rule, with the ranges of section 2. *)
open Values
open Water_spec

(* {1 Ranges} *)

(* The first [k] numbers are from [low] to [high]. *)
let[@def] rec within (a : int iarray) (low : int) (high : int) (k : int) =
  if 0 < k then low <= item a (k - 1) && item a (k - 1) <= high && within a low high (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

(* One number for each of [n] places, from [low] to [high]. *)
let[@def] full (a : int iarray) (n : int) (low : int) (high : int) =
  Iarray.length a = n && within a low high n

let[@def] line (t : int iarray iarray) (y : int) : int iarray option =
  if 0 <= y && y < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = y in
    let l : int iarray = Iarray.Refined.get t j in
    Some l
  else None

(* The first [y] years have one number for each of [n] places. *)
let[@def] rec lines (t : int iarray iarray) (n : int) (y : int) =
  if 0 < y then (match line t (y - 1) with None -> false | Some l -> Iarray.length l = n) && lines t n (y - 1)
  else true
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] rec lines_within (t : int iarray iarray) (low : int) (high : int) (y : int) =
  if 0 < y then
    (match line t (y - 1) with None -> false | Some l -> within l low high (Iarray.length l))
    && lines_within t low high (y - 1)
  else true
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] shape (t : int iarray iarray) (years : int) (n : int) = Iarray.length t = years && lines t n years

let[@def] zero_or_one (x : int) = x = 0 || x = 1

(* {1 Lists of watersheds} *)

(* None of the first [m] entries from 1 on occurs again before it. *)
let[@def] rec once (l : int iarray) (m : int) =
  if 0 < m then (item l (m - 1) = 0 || not (listed l (item l (m - 1)) (m - 1))) && once l (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] good_list (l : int iarray) (watersheds : int) =
  1 <= Iarray.length l && Iarray.length l <= 100 && within l 0 watersheds (Iarray.length l) && once l (Iarray.length l)

(* The lists of the first [b] bodies. *)
let[@def] rec good_lists (i : input) (b : int) =
  if 0 < b then (match list_of i b with None -> false | Some l -> good_list l i.watersheds) && good_lists i (b - 1)
  else true
[@@decreases let b : int = b in if 0 < b then b else 0]

(* {1 Cropped land} *)

(* Missing, 0, or from 10,000 to 10^14. *)
let[@def] crop_area (v : int) = v = -1 || v = 0 || (10_000 <= v && v <= 100_000_000_000_000)

let[@def] rec crop_line (l : int iarray) (k : int) =
  if 0 < k then crop_area (item l (k - 1)) && crop_line l (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] rec crop_lines (t : int iarray iarray) (y : int) =
  if 0 < y then (match line t (y - 1) with None -> false | Some l -> crop_line l (Iarray.length l)) && crop_lines t (y - 1)
  else true
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] crop_table (i : input) (t : int iarray iarray) = shape t i.years i.watersheds && crop_lines t i.years

let[@def] good_crops (i : input) =
  crop_table i i.cropped.only_kharif && crop_table i i.cropped.only_other
  && crop_table i i.cropped.double && crop_table i i.cropped.triple

(* {1 Pixels} *)

(* Each of the first [k] pixels lies in 0 or in a watershed of the list of its body. *)
let[@def] rec holders_listed (i : input) (x : pixels) (k : int) =
  if 0 < k then
    (item x.holder (k - 1) = 0
     || (match list_of i (item x.body (k - 1)) with
         | None -> false
         | Some l -> listed l (item x.holder (k - 1)) (Iarray.length l)))
    && holders_listed i x (k - 1)
  else true
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] rec whole_area (a : int iarray) (k : int) : number =
  if 0 < k then Bigint.add (whole_area a (k - 1)) (Bigint.of_int (item a (k - 1))) else 0Z
[@@decreases let k : int = k in if 0 < k then k else 0]

(* The bodies [b] and later have a pixel each. *)
let[@def] rec all_have_pixels (i : input) (x : pixels) (b : int) =
  if b <= Iarray.length i.lists then some i.years x b Exists (size x) && all_have_pixels i x (b + 1) else true
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if b <= n then Bigint.sub (Bigint.of_int (n + 1)) (Bigint.of_int b) else 0Z]

(* All but the last condition, that every body has a pixel. *)
let[@def] good_pixels (i : input) (x : pixels) =
  full x.ground (size x) 10_000 2_000_000_000
  && full x.body (size x) 1 (Iarray.length i.lists)
  && full x.holder (size x) 0 i.watersheds
  && shape x.classes i.years (size x)
  && holders_listed i x (size x)
  && not (more (whole_area x.ground (size x)) 100_000_000_000_000Z)

(* {1 A published layer} *)

let[@def] distance (a : number) (b : number) : number = if more a b then Bigint.sub a b else Bigint.sub b a

(* The area of kharif differs from the published one by at most 1 + extent / 1,000,000. *)
let[@def] close (extent : number) (kharif : number) (published : number) =
  not (more (Bigint.mul 1_000_000Z (distance kharif published)) (Bigint.add 1_000_000Z extent))

let[@def] good_year (i : input) (l : layer) (b : int) (y : int) =
  if three_shares l b y then
    cell l.kr y (b - 1) <= cell l.k y (b - 1) && cell l.krz y (b - 1) <= cell l.kr y (b - 1)
    && (item l.given (b - 1) <= 0 || cell l.area y (b - 1) = -1
        || close (layer_extent i.years l b) (layer_total i.years l b (Area (Kharif, y))) (big l.area y (b - 1)))
  else true

let[@def] rec good_years (i : input) (l : layer) (b : int) (y : int) =
  if 0 < y then good_year i l b (y - 1) && good_years i l b (y - 1) else true
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] rec good_bodies (i : input) (l : layer) (b : int) =
  if 0 < b then good_years i l b i.years && good_bodies i l (b - 1) else true
[@@decreases let b : int = b in if 0 < b then b else 0]

(* The extents of the first [b] bodies, without the missing ones. *)
let[@def] rec extents (n : int) (l : layer) (b : int) : number =
  if 0 < b then Bigint.add (extents n l (b - 1)) (if gone (layer_extent n l b) then 0Z else layer_extent n l b) else 0Z
[@@decreases let b : int = b in if 0 < b then b else 0]

let[@def] layer_table (i : input) (t : int iarray iarray) (high : int) =
  shape t i.years (Iarray.length i.lists) && lines_within t (-1) high i.years

let[@def] good_layer (i : input) (l : layer) =
  i.split = 0
  && full l.given (Iarray.length i.lists) (-1) 100_000_000_000_000
  && full l.whole (Iarray.length i.lists) (-1) 100_000_000_000_000
  && layer_table i l.area 100_000_000_000_000
  && layer_table i l.k 1_000_000 && layer_table i l.kr 1_000_000 && layer_table i l.krz 1_000_000
  && good_bodies i l (Iarray.length i.lists)
  && not (more (extents i.years l (Iarray.length i.lists)) 100_000_000_000_000Z)

(* {1 The whole input} *)

let[@def] good_common (i : input) =
  1 <= i.years && i.years <= 100 && 1 <= i.watersheds
  && zero_or_one i.gaps && zero_or_one i.split && zero_or_one i.base && zero_or_one i.bare
  && good_lists i (Iarray.length i.lists) && good_crops i

let[@def] accepted (i : input) =
  good_common i
  && (match i.source with
      | Pixels x -> good_pixels i x && all_have_pixels i x 1
      | Layer l -> good_layer i l)

type answer = Refused | Accepted of results

(* {1 The whole calculation} *)

let[@def] answer (i : input) : answer = if accepted i then Accepted (results i) else Refused
