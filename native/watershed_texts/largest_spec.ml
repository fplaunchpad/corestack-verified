(* Section 6 of the rule: the largest features. Definition.

   A question is [6 least top there n] and n cells with an area. [there] is 0 for an absent list, and then n is 0, or 1. *)
open Bigint
open Word_spec
open Cell_spec

(* A feature: its area and its place in the list, from 1 on. *)
type feature = { area : t; place : t }
let[@def] is_before (f : feature) (g : feature) : bool = g.area < f.area || (f.area = g.area && f.place < g.place)

(* The large ones, the first of them at place [i] or later. *)
let[@def] rec large (least : t) (i : t) (l : cell list) : feature list =
  match l with [] -> [] | c :: rest -> (match c.v with Some area when least <= area -> { area; place = i } :: large least (i + 1Z) rest | _ -> large least (i + 1Z) rest)
let[@def] same (f : feature) (g : feature) : bool = f.area = g.area && f.place = g.place
(* No two features have the same place, so none is left out here. *)
let[@def] rec insert (f : feature) (l : feature list) : feature list = match l with [] -> [ f ] | g :: rest -> if same f g then l else if is_before f g then f :: l else g :: insert f rest
let[@def] rec in_order (l : feature list) : feature list = match l with [] -> [] | f :: rest -> insert f (in_order rest)

let[@def] rec how_many (l : feature list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
(* The places of the first [n]. *)
let[@def] rec first_places (n : t) (l : feature list) : t option list = if n <= 0Z then [] else match l with [] -> [] | f :: rest -> Some f.place :: first_places (n - 1Z) rest
(* The [n]-th of them has the same area as the one behind it. *)
let[@def] rec is_cut (n : t) (l : feature list) : bool =
  match l with [] -> false | f :: rest -> if n <= 0Z then false else if n = 1Z then (match rest with [] -> false | g :: _ -> f.area = g.area) else is_cut (n - 1Z) rest

let[@def] chosen (top : t) (l : cell list) (sorted : feature list) : t option list =
  put (known (count l)) (put (known (how_many sorted)) (put (known (count l - knowns l)) (put (known (one_if (is_cut top sorted))) (first_places top sorted))))
let[@def] no_features (u : unit) : t option list = let f = missing 1Z in put f (put f (put f (put f [])))

let[@def] largest_reply (l : word list) : t option list =
  match l with
  | _ :: least :: top :: Word (Some there) :: Word (Some n) :: rest ->
    if not (((there = 1Z && 0Z <= n) || (there = 0Z && n = 0Z)) && words rest = 2Z * n) then refuse 2Z
    else if not (is_from_to 0Z least 100_000_000_000_000Z && is_from_to 0Z top 1_000_000Z) then refuse 11Z
    else if 1_000_000Z < n then refuse 12Z
    else
      let areas = cells_of rest in
      if not (are_cells 0Z 100_000_000_000_000Z areas) then refuse 13Z
      else Some 0Z :: (if there = 0Z then no_features () else chosen (number top) areas (in_order (large (number least) 1Z areas)))
  | _ -> refuse 2Z
