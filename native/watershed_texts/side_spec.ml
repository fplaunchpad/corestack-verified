(* Section 5 of the rule: on which side of a centre a place lies. Definition.

   A question is [5 axis] and the cells of the longitude and the latitude of the centre and of the place, in units of 10^-9 degree. *)
open Bigint
open Word_spec
open Cell_spec

(* 0 centre, 1 north, 2 north east, 3 east, 4 south east, 5 south, 6 south west, 7 west, 8 north west. *)
let[@def] side (x : t) (y : t) (px : t) (py : t) : t =
  if y < py then (if x < px then 2Z else if px < x then 8Z else 1Z) else if py < y then (if x < px then 4Z else if px < x then 6Z else 5Z) else if x < px then 3Z else if px < x then 7Z else 0Z
(* [axis] is 0 for centre and 1 for single. With the first a place that has only one of the two in common is at the centre. *)
let[@def] side_with (axis : t) (x : t) (y : t) (px : t) (py : t) : t = if axis = 0Z && (x = px || y = py) then 0Z else side x y px py

let[@def] is_longitude (c : cell) : bool = is_cell (-180_000_000_000Z) 180_000_000_000Z c
let[@def] is_latitude (c : cell) : bool = is_cell (-90_000_000_000Z) 90_000_000_000Z c

let[@def] side_reply (l : word list) : t option list =
  match l with
  | [ _; axis; x; x'; y; y'; px; px'; py; py' ] ->
    let x = cell_of x x' in let y = cell_of y y' in let px = cell_of px px' in let py = cell_of py py' in
    if not (is_from_to 0Z axis 1Z) then refuse 11Z
    else if not (is_longitude x && is_latitude y && is_longitude px && is_latitude py) then refuse 13Z
    else Some 0Z :: put (figure [ x; y; px; py ] true (side_with (number axis) (num x) (num y) (num px) (num py))) []
  | _ -> refuse 2Z
