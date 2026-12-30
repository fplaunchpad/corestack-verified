(* Section 4 of rule_10.md: whether a cell is steep, and the label of 87 from it and from the images of a year. Definition. The steps are those of rule_4.md, section 4, and
   the images those of its section 6, both as native/image_labels has them.

   The questions are [1 own west east south north per edge row degree top under] and [2] with the same eleven and [start y zone cloud n] and [n] images of Sentinel-2. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Step_spec
open Image_spec

(* {1 The slope}  Five heights in m, how many cells are in a degree, the latitude of the north edge of the grid in degrees, the row of the cell from there on and counted from 0,
   how long a degree is in mm, and the limit [top] / [under]. *)

type site = { own : t option; west : t option; east : t option; south : t option; north : t option; per : t; edge : t; row : t; degree : t; top : t; under : t }
(* The latitude of the centre of the cell is [from_equator] / [per_half] degrees. *)
let[@def] from_equator (c : site) : t = 2Z * c.per * c.edge - (2Z * c.row + 1Z)
let[@def] per_half (c : site) : t = 2Z * c.per
(* 1, 0 or missing, and why it is missing: 1 without a height, and 5 when the bounds of the cosine do not decide. *)
type steep = { steep_is : t option; why : t }
let[@def] steep_of (c : site) : steep =
  match c.own, c.west, c.east, c.south, c.north with
  | Some _, Some west, Some east, Some south, Some north ->
    let d = Cosine_spec.decided (from_equator c) (per_half c) (east - west) (north - south) c.per c.degree c.top c.under in if d = 2Z then { steep_is = None; why = 5Z } else { steep_is = Some d; why = 0Z }
  | _ -> { steep_is = None; why = 1Z }
let[@def] is_height (v : t option) : bool = is_between (-1_000Z) 10_000Z v
(* Reasons: 31 Height, 33 Grid, 32 Latitude, 34 Limit. The cell ends at 60 degrees south or north of it. *)
let[@def] cell_refusal (c : site) : t =
  if not (is_height c.own && is_height c.west && is_height c.east && is_height c.south && is_height c.north) then 31Z
  else if not (from_to 1Z c.per 1_000_000Z && from_to 1Z c.degree 112_000_000Z) then 33Z
  else if not (from_to (-59Z) c.edge 60Z && from_to 0Z c.row ((c.edge + 60Z) * c.per - 1Z)) then 32Z
  else if not (from_to 1Z c.top 1_000_000_000Z && from_to 1Z c.under 1_000_000_000Z) then 34Z
  else 0Z

(* {1 The label}  The figures are 1 steep and 2 green. The label is 5 for crops, 6 for trees and 7 for shrubs. *)

let[@def] the_steps (u : unit) : step list =
  [ { among = [ 5Z ]; figure = 1Z; test = 4Z; limit = 1Z; to_ = 6Z; drop = false }; { among = [ 5Z ]; figure = 2Z; test = 0Z; limit = 150_000Z; to_ = 7Z; drop = false };
    { among = [ 6Z ]; figure = 2Z; test = 0Z; limit = 300_000Z; to_ = 7Z; drop = false } ]
(* The label, its last step, and a state and a distance for each step. *)
let[@def] followed (start : t option) (steep : t option) (green : t option) : t option list = steps_answer start [ steep; green ] (the_steps ())
let[@def] same_or_none (a : t option) (b : t option) : t option = match a, b with Some v, Some w -> if v = w then a else None | _ -> None
let[@def] rec what_agrees (l : t option list) (m : t option list) : t option list = match l, m with a :: r, b :: s -> same_or_none a b :: what_agrees r s | _ -> []
let[@def] differ (a : t option) (b : t option) : bool = match a, b with Some v, Some w -> v <> w | None, None -> false | _ -> true
(* The label with its reason, and what else is said of the steps. A slope that is not decided is followed both ways: what is said is what both ways say. *)
let[@def] label_told (s : steep) (start : t option) (green : t option) : t option list =
  if s.why = 5Z then
    let one = followed start (Some 1Z) green in let other = followed start (Some 0Z) green in
    (match one, other with a :: r, b :: t -> same_or_none a b :: Some (if differ a b then 5Z else 0Z) :: what_agrees r t | _ -> [])
  else (match followed start s.steep_is green with a :: r -> a :: Some 0Z :: r | [] -> [])
let[@def] label_answer (s : steep) (start : t option) (y : t) (zone : t) (cloud : t) (l : scene list) : t option list =
  let w = label_year y in let wet = top_index true cloud zone w l in let green = top_index false cloud zone w l in
  Some 0Z :: s.steep_is :: Some s.why :: wet :: green :: label_told s start green

(* {1 The questions}  27 is Label, and behind it come 30 Year, 12 Zone, 13 Size, 14 Time and 15 Value of image_spec.ml. *)

let[@def] cell_in (l : word list) : site option =
  match l with
  | _ :: Word own :: Word west :: Word east :: Word south :: Word north :: Word (Some per) :: Word (Some edge) :: Word (Some row) :: Word (Some degree) :: Word (Some top) :: Word (Some under) :: _ ->
    Some { own; west; east; south; north; per; edge; row; degree; top; under }
  | _ -> None
let[@def] steep_reply (l : word list) : t option list =
  match cell_in l, past 12Z l with
  | Some c, [] -> let why = cell_refusal c in if why <> 0Z then refuse why else let s = steep_of c in [ Some 0Z; s.steep_is; Some s.why ]
  | _ -> refuse 2Z
let[@def] label_reply (l : word list) : t option list =
  match cell_in l, past 12Z l with
  | Some c, Word start :: Word (Some y) :: Word (Some zone) :: Word (Some cloud) :: Word (Some n) :: r ->
    (match images_read 0Z n 0Z r with
      | None -> refuse 2Z
      | Some x ->
        let why = cell_refusal c in
        if why <> 0Z then refuse why
        else if not (is_class start) then refuse 27Z
        else let why = images_refusal y zone cloud 0Z n 0Z x in if why <> 0Z then refuse why else label_answer (steep_of c) start y zone cloud x.scenes)
  | _ -> refuse 2Z
