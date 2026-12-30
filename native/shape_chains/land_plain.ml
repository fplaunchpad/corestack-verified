(* What both sections of the second statement say of outlines: how many things they have, and whether a corner is out of range. Nothing of the definition is used but the
   types of the format. *)
open Bigint
open Land_spec

let[@def] rec corners_of (r : ring) : t = match r with [] -> 0Z | _ :: s -> corners_of s + 1Z
let[@def] rec things_of_part (p : part) : t = match p with [] -> 1Z | r :: s -> things_of_part s + 1Z + corners_of r
let[@def] rec things_of (o : outline) : t = match o with [] -> 0Z | p :: s -> things_of s + things_of_part p

(* Farther than 180 degrees to the east or west, or than 60 to the north or south. *)
let[@def] is_far (c : Area_spec.corner) : bool =
  let x = c.Area_spec.x in let y = c.Area_spec.y in 180_000_000_000_000_000Z < x || x < -180_000_000_000_000_000Z || 60_000_000_000_000_000Z < y || y < -60_000_000_000_000_000Z
let[@def] rec ring_far (r : ring) : bool = match r with [] -> false | c :: s -> ring_far s || is_far c
let[@def] rec part_far (p : part) : bool = match p with [] -> false | r :: s -> part_far s || ring_far r
let[@def] rec some_far (o : outline) : bool = match o with [] -> false | p :: s -> some_far s || part_far p
