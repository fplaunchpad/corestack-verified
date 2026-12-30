(* The two statements about outlines say the same. *)
open Bigint
open Land_spec
open Land_plain

let rec (many_up @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | 0Z <= many l} = fun l -> many_def l; match l with [] -> () | _ :: r -> many_up r
let rec (corners_are @ total) (r : ring) : {u : unit | corners_of r = many r} = corners_of_def r; many_def r; match r with [] -> () | _ :: s -> corners_are s
let rec (part_things @ total) (p : part) : {u : unit | things_of_part p = 1Z + part_size p} = things_of_part_def p; part_size_def p; match p with [] -> () | r :: s -> corners_are r; part_things s
let rec (land_things @ total) (o : outline) : {u : unit | things_of o = land_size o} = things_of_def o; land_size_def o; match o with [] -> () | p :: s -> part_things p; land_things s
let (far_is @ total) (c : Area_spec.corner) : {u : unit | is_place c === not (is_far c)} =
  is_place_def c; is_far_def c; in__def (-180_000_000_000_000_000Z) c.Area_spec.x 180_000_000_000_000_000Z; in__def (-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z
let rec (ring_is @ total) (r : ring) : {u : unit | ring_fits r === not (ring_far r)} = ring_fits_def r; ring_far_def r; match r with [] -> () | c :: s -> far_is c; ring_is s
let rec (part_is @ total) (p : part) : {u : unit | part_fits p === not (part_far p)} = part_fits_def p; part_far_def p; match p with [] -> () | r :: s -> ring_is r; part_is s
let rec (land_is @ total) (o : outline) : {u : unit | land_fits o === not (some_far o)} = land_fits_def o; some_far_def o; match o with [] -> () | p :: s -> part_is p; land_is s
let (range_is @ total) (low : t) (v : t) (high : t) : {u : unit | in_ low v high === not (Plain.outside low v high)} = in__def low v high; Plain.outside_def low v high
