(* Section 4 of rule_10.md: whether a cell is steep, and the label of 87 from it and from the images of a year. Definition. The steps are those of rule_4.md, section 4, and
   the images those of its section 6, both as native/image_labels has them.

   The questions are [1 own west east south north latitude per degree top under] and [2] with the same ten and [start y zone cloud n] and [n] images of Sentinel-2. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Step_spec
open Image_spec

(* {1 The slope}  Five heights in m, the latitude in billionths of a degree, how many cells are in a degree, how long that is in mm, and the limit [top] / [under]. *)

type site = { own : t option; west : t option; east : t option; south : t option; north : t option; latitude : t; per : t; degree : t; top : t; under : t }
(* 1, 0 or missing, and why it is missing: 5 when the bounds of the cosine do not decide, and else 0. *)
type steep = { steep_is : t option; why : t }
let[@def] steep_of (c : site) : steep =
  match c.own, c.west, c.east, c.south, c.north with
  | Some _, Some west, Some east, Some south, Some north ->
    let d = Cosine_spec.decided c.latitude (east - west) (north - south) c.per c.degree c.top c.under in if d = 2Z then { steep_is = None; why = 5Z } else { steep_is = Some d; why = 0Z }
  | _ -> { steep_is = None; why = 0Z }
let[@def] is_height (v : t option) : bool = is_between (-1_000Z) 10_000Z v
(* Reasons: 31 Height, 32 Latitude, 33 Grid, 34 Limit. *)
let[@def] cell_refusal (c : site) : t =
  if not (is_height c.own && is_height c.west && is_height c.east && is_height c.south && is_height c.north) then 31Z
  else if not (from_to (-60_000_000_000Z) c.latitude 60_000_000_000Z) then 32Z
  else if not (from_to 1Z c.per 1_000_000Z && from_to 1Z c.degree 112_000_000Z) then 33Z
  else if not (from_to 1Z c.top 1_000_000_000Z && from_to 1Z c.under 1_000_000_000Z) then 34Z
  else 0Z

(* {1 The label}  The figures are 1 steep and 2 green. The label is 5 for crops, 6 for trees and 7 for shrubs. *)

let[@def] the_steps (u : unit) : step list =
  [ { among = [ 5Z ]; figure = 1Z; test = 4Z; limit = 1Z; to_ = 6Z; drop = false }; { among = [ 5Z ]; figure = 2Z; test = 0Z; limit = 150_000Z; to_ = 7Z; drop = false };
    { among = [ 6Z ]; figure = 2Z; test = 0Z; limit = 300_000Z; to_ = 7Z; drop = false } ]
(* The label that the steps begin with. It is missing too when it is 5 and the slope is not decided. *)
let[@def] first_label (start : t option) (why : t) : t option = match start with Some v -> if v = 5Z && why = 5Z then None else start | None -> None
let[@def] label_answer (s : steep) (start : t option) (y : t) (zone : t) (cloud : t) (l : scene list) : t option list =
  let w = label_year y in let wet = top_index true cloud zone w l in let green = top_index false cloud zone w l in
  Some 0Z :: s.steep_is :: Some s.why :: wet :: green :: steps_answer (first_label start s.why) [ s.steep_is; green ] (the_steps ())

(* {1 The questions}  27 is Label, and behind it come 30 Year, 12 Zone, 13 Size, 14 Time and 15 Value of image_spec.ml. *)

let[@def] cell_in (l : word list) : site option =
  match l with
  | _ :: Word own :: Word west :: Word east :: Word south :: Word north :: Word (Some latitude) :: Word (Some per) :: Word (Some degree) :: Word (Some top) :: Word (Some under) :: _ ->
    Some { own; west; east; south; north; latitude; per; degree; top; under }
  | _ -> None
let[@def] steep_reply (l : word list) : t option list =
  match cell_in l, past 11Z l with
  | Some c, [] -> let why = cell_refusal c in if why <> 0Z then refuse why else let s = steep_of c in [ Some 0Z; s.steep_is; Some s.why ]
  | _ -> refuse 2Z
let[@def] label_reply (l : word list) : t option list =
  match cell_in l, past 11Z l with
  | Some c, Word start :: Word (Some y) :: Word (Some zone) :: Word (Some cloud) :: Word (Some n) :: r ->
    (match images_read 0Z n 0Z r with
      | None -> refuse 2Z
      | Some x ->
        let why = cell_refusal c in
        if why <> 0Z then refuse why
        else if not (is_class start) then refuse 27Z
        else let why = images_refusal y zone cloud 0Z n 0Z x in if why <> 0Z then refuse why else label_answer (steep_of c) start y zone cloud x.scenes)
  | _ -> refuse 2Z
