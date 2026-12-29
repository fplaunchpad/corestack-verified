(* Section 17, entry 304: the shares of land with one, two and three crops, and the grade of the group. Definition.

   A question is [17 304 W Y gaps low high c d] and for each watershed the land that was cropped and then for each year the land with one, two and three crops. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* {1 A year}  A watershed is used in a year when its three crops and its land are known. *)

type crops = { one : pair list; two : pair list; three : pair list }
let[@def] kept (r : t) (c : cell) : cell = if r <> 0Z then missing r else c
let[@def] rec crops_of (one : cell list) (two : cell list) (three : cell list) (land_ : cell list) : crops =
  match one, two, three, land_ with
  | a :: one, b :: two, c :: three, y :: land_ ->
    let r = first_missing [ a; b; c; y ] in let more = crops_of one two three land_ in { one = { x = kept r a; y } :: more.one; two = { x = kept r b; y } :: more.two; three = { x = kept r c; y } :: more.three }
  | _ -> { one = []; two = []; three = [] }
(* The land without a crop, cut at 0, as a part of the land. *)
let[@def] rest_of (gaps : t) (c : crops) : exact =
  let all = y_sum c.one in let used = x_sum c.one + x_sum c.two + x_sum c.three in { top = (if all < used then 0Z else all - used); under = all; lack = (ratio_of gaps c.one).lack }
let[@def] crop_share (gaps : t) (l : pair list) : cell = rounded 1_000_000Z (ratio_of gaps l)
let[@def] rec put_crop_years (gaps : t) (size : t) (w : t) (years : t) (y : t) (l : cell list) (rest : t option list) : t option list =
  if years < y then rest
  else
    let column (crop : t) = pick (3Z * (y - 1Z) + crop) size w l in let c = crops_of (column 1Z) (column 2Z) (column 3Z) (pick 0Z size w l) in
    put (crop_share gaps c.one) (put (crop_share gaps c.two) (put (crop_share gaps c.three) (put (rounded 1_000_000Z (rest_of gaps c)) (put_crop_years gaps size w years (y + 1Z) l rest))))
[@@decreases if years < y then 0Z else years - y + 1Z]

(* {1 The classes} *)

(* The grade from the exact share: at most low, at least high, or between. *)
let[@def] class_of (low : t) (high : t) (e : exact) : cell = over e.lack (if 1_000_000Z * e.top <= low * e.under then 1Z else if high * e.under <= 1_000_000Z * e.top then 3Z else 2Z)
let[@def] rec classes_of (gaps : t) (low : t) (high : t) (years : t) (n : t) (l : cell list) : cell list =
  if n <= 0Z then [] else class_of low high (ratio_of gaps (all_with (pick 2Z 3Z years l) (Latest_spec.cell_in l 1Z))) :: classes_of gaps low high years (n - 1Z) (cells_behind (1Z + 3Z * years) l)
[@@decreases if n <= 0Z then 0Z else n]
(* The smallest grade that enough of the known ones have, and 0 when none has. *)
let[@def] shared_class (c : t) (d : t) (l : cell list) : t =
  let k = knowns l in let enough (v : t) = Group_spec.is_enough 0Z (Group_spec.hits 1Z v l) k c d in if enough 1Z then 1Z else if enough 2Z then 2Z else if enough 3Z then 3Z else 0Z
let[@def] rec put_classes (l : cell list) : t option list = match l with [] -> [] | c :: rest -> put c (put_classes rest)
let[@def] put_crops (gaps : t) (low : t) (high : t) (c : t) (d : t) (size : t) (w : t) (years : t) (l : cell list) : t option list =
  let all = classes_of gaps low high years w l in
  put (over (gap_reason gaps all) (shared_class c d all)) (Some (Group_spec.hits 1Z 1Z all) :: Some (Group_spec.hits 1Z 2Z all) :: Some (Group_spec.hits 1Z 3Z all) :: put_crop_years gaps size w years 1Z l (put_classes all))

let[@def] crops_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: low :: high :: c :: d :: rest ->
    if not (is_grid 1Z 3Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z low 1_000_000Z && is_from_to 0Z high 1_000_000Z && is_from_to 1Z d 1_000Z && is_from_to 0Z c (number d)) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (are_cells 0Z 100_000_000_000_000Z cells) then refuse 13Z else Some 0Z :: put_crops (number gaps) (number low) (number high) (number c) (number d) (1Z + 3Z * y) w y cells
  | _ -> refuse 2Z
