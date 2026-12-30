(* Section 2 a second time: the use of the land on slopes and plains. Places: 1 the entry, 2 W, 3 a 0, 4 gaps, 5 absent, 6 single, 7 over, and from 8 on for each
   watershed 34 places: its area, its shares of plains and of slopes, seven shares on the slopes and seven on the plains. A side is 0 for the slopes and 1 for the plains. *)
open Bigint
open Word_spec
open Plain
open Grid_plain

(* {1 A watershed}  Its area stands at place [p]. *)

(* The share at place [q]: why it is not known, and what it adds. Where no line is, it is 0 when that is asked for. *)
let[@def] share_gap (l : word list) (q : t) : t = if why l q = 2Z && number_at l 5Z = 1Z then 0Z else why l q
let[@def] share_at (l : word list) (q : t) : t = if why l q = 0Z then number_at l q else 0Z
(* The first crop of a side, and whether the second, which is outside kharif, is farmland. *)
let[@def] crops_place (p : t) (side : t) : t = p + 12Z + 14Z * side
let[@def] is_second_in (l : word list) (side : t) : bool = side = 0Z || number_at l 6Z = 0Z
let[@def] farm_gap (l : word list) (p : t) (side : t) : t =
  let q = crops_place p side in
  or_else (share_gap l q) (or_else (if is_second_in l side then share_gap l (q + 2Z) else 0Z) (or_else (share_gap l (q + 4Z)) (share_gap l (q + 6Z))))
let[@def] farm_share (l : word list) (p : t) (side : t) : t =
  let q = crops_place p side in share_at l (q + 6Z) + share_at l (q + 4Z) + (if is_second_in l side then share_at l (q + 2Z) else 0Z) + share_at l q
(* The use [k] of the land: 1 shrubs, 2 barren land, 3 trees and 4 farmland. *)
let[@def] use_gap (l : word list) (p : t) (side : t) (k : t) : t = if k = 4Z then farm_gap l p side else share_gap l (p + 4Z + 2Z * k + 14Z * side)
let[@def] use_share (l : word list) (p : t) (side : t) (k : t) : t = if k = 4Z then farm_share l p side else share_at l (p + 4Z + 2Z * k + 14Z * side)
(* What a watershed weighs: its area times the sum of its two shares, or with [over] = 1 the area alone; and why that is not known. *)
let[@def] weight_gap (l : word list) (p : t) : t = if number_at l 7Z = 1Z then why l p else or_else (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z)))
let[@def] weight_at (l : word list) (p : t) : t = if number_at l 7Z = 1Z then number_at l p else number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))
let[@def] use_lack (l : word list) (p : t) (side : t) (k : t) : t = or_else (use_gap l p side k) (weight_gap l p)

(* {1 All watersheds}  The [n] watersheds from place [p] on: how many are used, why the first of the others is not, and what the used ones add up to. *)

let[@def] rec land_used (l : word list) (side : t) (k : t) (p : t) (n : t) : t = if n <= 0Z then 0Z else land_used l side k (p + 34Z) (n - 1Z) + flag (use_lack l p side k = 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec land_lack (l : word list) (side : t) (k : t) (p : t) (n : t) : t = if n <= 0Z then 0Z else or_else (use_lack l p side k) (land_lack l side k (p + 34Z) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec land_all (l : word list) (side : t) (k : t) (p : t) (n : t) : t = if n <= 0Z then 0Z else land_all l side k (p + 34Z) (n - 1Z) + (if use_lack l p side k = 0Z then weight_at l p else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec land_in_use (l : word list) (side : t) (k : t) (p : t) (n : t) : t =
  if n <= 0Z then 0Z else land_in_use l side k (p + 34Z) (n - 1Z) + (if use_lack l p side k = 0Z then weight_at l p * use_share l p side k else 0Z)
[@@decreases if n <= 0Z then 0Z else n]

(* {1 The figures} *)

let[@def] use_reason (l : word list) (side : t) (k : t) : t =
  let n = number_at l 2Z in let r = (if number_at l 4Z = 1Z && 1Z <= land_used l side k 8Z n then 0Z else land_lack l side k 8Z n) in or_else r (no_answer_if (land_all l side k 8Z n <= 0Z))
let[@def] use_item (l : word list) (side : t) (k : t) : item = let n = number_at l 2Z in Figure (use_reason l side k, land_in_use l side k 8Z n, land_all l side k 8Z n)
let[@def] use_count (l : word list) (side : t) (k : t) : item = Number (land_used l side k 8Z (number_at l 2Z))
let[@def] rec farm_items (l : word list) (p : t) (n : t) : item list =
  if n <= 0Z then [] else Figure (farm_gap l p 0Z, farm_share l p 0Z, 1Z) :: Figure (farm_gap l p 1Z, farm_share l p 1Z, 1Z) :: farm_items l (p + 34Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] slopes_items (l : word list) : item list =
  use_item l 0Z 1Z :: use_item l 0Z 2Z :: use_item l 0Z 3Z :: use_item l 0Z 4Z :: use_item l 1Z 1Z :: use_item l 1Z 2Z :: use_item l 1Z 3Z :: use_item l 1Z 4Z
  :: use_count l 0Z 1Z :: use_count l 0Z 2Z :: use_count l 0Z 3Z :: use_count l 0Z 4Z :: use_count l 1Z 1Z :: use_count l 1Z 2Z :: use_count l 1Z 3Z :: use_count l 1Z 4Z :: farm_items l 8Z (number_at l 2Z)

let[@def] slopes_argument (l : word list) : bool = bad_argument l 4Z 0Z 1Z || bad_argument l 5Z 0Z 1Z || bad_argument l 6Z 0Z 1Z || bad_argument l 7Z 0Z 1Z
let[@def] slopes_range (l : word list) : bool = bad_areas l 8Z 2Z 1Z 34Z || bad_in_watersheds l 10Z 2Z 16Z 34Z (number_at l 2Z) 0Z 1_000_000Z
let[@def] slopes_says (l : word list) (a : t option list) : bool = shows a 1Z (slopes_items l)
