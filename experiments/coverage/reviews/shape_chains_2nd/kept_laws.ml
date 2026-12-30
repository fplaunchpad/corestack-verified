(* A question is handed to native/places and native/zones whole: each part, ring and corner of an outline in range, and each position, is there with its two numbers. *)
open Bigint
open Land_spec
open Handed
open Villages_spec

let[@def] corner_there (c : Area_spec.corner) : In_zones.Outline_spec.corner = { In_zones.Outline_spec.x = c.Area_spec.x; y = c.Area_spec.y }
let[@def] rec ring_there (r : ring) : In_zones.Outline_spec.ring = match r with [] -> [] | c :: s -> corner_there c :: ring_there s
let[@def] rec part_there (p : part) : In_zones.Outline_spec.part = match p with [] -> [] | r :: s -> ring_there r :: part_there s
let[@def] rec land_there (o : outline) : In_zones.Outline_spec.part list = match o with [] -> [] | p :: s -> part_there p :: land_there s
let (corner_whole @ total) (c : {c : Area_spec.corner | not (Land_plain.is_far c)}) : {u : unit | back (corner_of c) === corner_there c} = Villages_laws.same_corner c; back_def (corner_of c); corner_there_def c
let rec (ring_whole @ total) (r : {r : ring | not (Land_plain.ring_far r)}) : {u : unit | ring_back (ring_of r) === ring_there r} =
  Land_plain.ring_far_def r; ring_of_def r; ring_back_def (ring_of r); ring_there_def r; match r with [] -> () | c :: s -> corner_whole c; ring_whole s
let rec (part_whole @ total) (p : {p : part | not (Land_plain.part_far p)}) : {u : unit | part_back (part_of p) === part_there p} =
  Land_plain.part_far_def p; part_of_def p; part_back_def (part_of p); part_there_def p; match p with [] -> () | r :: s -> ring_whole r; part_whole s
let rec (land_whole @ total) (o : {o : outline | not (Land_plain.some_far o)}) : {u : unit | land_back (land_of o) === land_there o} =
  Land_plain.some_far_def o; land_of_def o; land_back_def (land_of o); land_there_def o; match o with [] -> () | p :: s -> part_whole p; land_whole s
let (place_whole @ total) (c : {c : Area_spec.corner | not (Land_plain.is_far c)}) : {u : unit | match place_of (Some c) with In_places.Form_spec.At d -> back d === corner_there c | _ -> false} =
  place_of_def (Some c); corner_whole c
