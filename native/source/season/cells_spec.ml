(* The pixels of the 500 m images that belong to a watershed, and the rain cell under each of them.
   Definition, in whole numbers without a bound.

   The outline is in degrees, as in the file, and the images are on the sinusoidal grid of MODIS. So its
   corners are projected here, to 10^-15 m. The projection has a cosine, which is not a fraction. What
   stands for it is the first twelve terms of its series. *)
module Outline_spec = Areas.Outline_spec
module Outline_answer = Areas.Outline_answer
module Outline_window = Areas.Outline_window
module Outline_kernel = Areas.Outline_kernel
open Outline_spec

(* A rectangle of a grid: its first row and column, and how many it has. *)
type part = { row : int; col : int; down : int; across : int }

module Sphere = struct
  open Bigint

  (* 10^-15 m in a degree of a great circle, on the sphere of MODIS with a radius of 6,371,007.181 m. *)
  let[@def] great (u : unit) = 111195051976652323058Z

  (* 10^24, and a degree in radians times 10^24. *)
  let[@def] one (u : unit) = 1000000000000000000000000Z
  let[@def] turn (u : unit) = 17453292519943295769236Z

  (* 1 - z / (2k - 1)(2k) (1 - z / (2k + 1)(2k + 2) (...)), with z and the result times 10^24. *)
  let[@def] rec series (z : number) (k : int) : number =
    if Stdlib.( && ) (Stdlib.( <= ) 1 k) (Stdlib.( < ) k 12) then
      one () - z * series z (Stdlib.( + ) k 1) / (one () * (2Z * of_int k - 1Z) * (2Z * of_int k))
    else one ()
  [@@decreases let k : int = k in if Stdlib.( && ) (Stdlib.( <= ) 1 k) (Stdlib.( < ) k 12) then Stdlib.( - ) 12 k else 0]

  let[@def] cosine (angle : number) = series (angle * angle / one ()) 1

  (* A corner in degrees, projected. A degree has [degree] units. *)
  let[@def] flat (degree : number) (p : point) : point =
    { x = p.x * great () * cosine (p.y * turn () / degree) / (degree * one ()); y = p.y * great () / degree }

  (* The rain cells are 20 to a degree, from 180 degrees west and 50 degrees north. *)
  let[@def] rain_row (y : number) = 20Z * (50Z * great () - y) / great ()
  let[@def] rain_col (x : number) (y : number) =
    let c : number = cosine (y * turn () / great ()) * great () in
    if 0Z < c then 20Z * (x * one () + 180Z * c) / c else -1Z
end

let[@def] rec flat_ring (degree : number) (l : ring) : ring =
  match l with [] -> [] | p :: rest -> Sphere.flat degree p :: flat_ring degree rest
let[@def] rec flat_part (degree : number) (l : Outline_spec.part) : Outline_spec.part =
  match l with [] -> [] | r :: rest -> flat_ring degree r :: flat_part degree rest
let[@def] rec flat_region (degree : number) (l : region) : region =
  match l with [] -> [] | p :: rest -> flat_part degree p :: flat_region degree rest

(* {1 What is given of the place} *)

type site = {
  region : region;      (* the outline in degrees, [degree] units to a degree *)
  degree : number;
  grid : grid;          (* of the images, in 10^-15 m *)
  images : part;        (* the rows and columns of it that the images have *)
  rain : part;          (* the same for the rain cells *)
  cropland : int iarray;(* 1 for a cropland pixel and 0 for another, for each pixel of the images *)
}

(* {1 The two lists} *)

(* The place in an image of row [r] and column [c] of a part. *)
let[@def] place (p : part) (r : int) (c : int) = Indices_spec.times p.across r + c

(* The place of the rain cell under the centre of a pixel of the grid, -1 when the record does not have it. *)
let[@def] cell_under (s : site) (r : int) (c : int) =
  let y : number = centre_y s.grid r in
  match Bigint.to_int_opt (Sphere.rain_row y), Bigint.to_int_opt (Sphere.rain_col (centre_x s.grid c) y) with
  | Some q, Some k ->
    if s.rain.row <= q && q < s.rain.row + s.rain.down && s.rain.col <= k && k < s.rain.col + s.rain.across
    then place s.rain (q - s.rain.row) (k - s.rain.col) else -1
  | _ -> -1

type which = Every | Crop   (* the rain cell of every pixel, or the place of the cropland pixels *)

(* What the pixel in row [r] and column [c] of the images puts in front of the list. [region] is projected. *)
let[@def] put (s : site) (region : region) (w : which) (r : int) (c : int) (rest : int list) : int list =
  if belongs s.grid region (s.images.row + r) (s.images.col + c) then
    (match w with
     | Every -> cell_under s (s.images.row + r) (s.images.col + c) :: rest
     | Crop -> if Values.item s.cropland (place s.images r c) = 1 then place s.images r c :: rest else rest)
  else rest

(* Row [r] from column [c] on. *)
let[@def] rec row (s : site) (region : region) (w : which) (r : int) (c : int) (rest : int list) : int list =
  if 0 <= c && c < s.images.across then put s region w r c (row s region w r (c + 1) rest) else rest
[@@decreases let c : int = c in if 0 <= c && c < s.images.across then s.images.across - c else 0]

let[@def] rec rows (s : site) (region : region) (w : which) (r : int) : int list =
  if 0 <= r && r < s.images.down then row s region w r 0 (rows s region w (r + 1)) else []
[@@decreases let r : int = r in if 0 <= r && r < s.images.down then s.images.down - r else 0]

(* The list of a watershed. The pixels are in the order of the images, and none is there twice. *)
let[@def] listed (s : site) (w : which) : int list = rows s (flat_region s.degree s.region) w 0

(* The array has the numbers of the list from place [k] on, and no more. *)
let[@def] rec holds (a : int iarray) (l : int list) (k : int) =
  match l with
  | [] -> k = Iarray.length a
  | v :: rest -> k < Iarray.length a && Values.item a k = v && holds a rest (k + 1)

(* {1 What is good} *)

let[@def] good_part (p : part) =
  -1_000_000 <= p.row && p.row <= 1_000_000 && -1_000_000 <= p.col && p.col <= 1_000_000
  && 1 <= p.down && p.down <= 10_000 && 1 <= p.across && p.across <= 10_000

let[@def] size (p : part) = Indices_spec.times p.across p.down

(* No centre beyond the images can be in the outline: they reach at least to the last pixel on each side. *)
let[@def] reached (s : site) =
  Outline_answer.all_framed s.grid s.images.row s.images.col s.images.down s.images.across
    (Outline_answer.corners (flat_region s.degree s.region))
