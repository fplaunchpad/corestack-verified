(* A question in range is handed to native/places whole: each number, part, ring, corner and position is there, in its order and with the same numbers, and nothing else is. *)
open Bigint
open Land_spec
open In_places
open Handed
open Kept_plain

let (corner_kept @ total) (c : {c : Area_spec.corner | not (Land_plain.is_far c)}) : {u : unit | same_corner c (corner_of c)} = Villages_laws.same_corner c; same_corner_def c (corner_of c)
let rec (ring_kept @ total) (r : {r : ring | not (Land_plain.ring_far r)}) : {u : unit | same_ring r (ring_of r)} =
  Land_plain.ring_far_def r; ring_of_def r; same_ring_def r (ring_of r); match r with [] -> () | c :: s -> corner_kept c; ring_kept s
let rec (part_kept @ total) (p : {p : part | not (Land_plain.part_far p)}) : {u : unit | same_part p (part_of p)} =
  Land_plain.part_far_def p; part_of_def p; same_part_def p (part_of p); match p with [] -> () | r :: s -> ring_kept r; part_kept s
let rec (land_kept @ total) (o : {o : outline | not (Land_plain.some_far o)}) : {u : unit | same_land o (land_of o)} =
  Land_plain.some_far_def o; land_of_def o; same_land_def o (land_of o); match o with [] -> () | p :: s -> part_kept p; land_kept s
let rec (lines_kept @ total) (l : {l : shed list | not (Villages_plain.shed_outside l)}) : {u : unit | same_lines l (lines_of l)} =
  Villages_plain.shed_outside_def l; lines_of_def l; same_lines_def l (lines_of l);
  match l with
  | [] -> ()
  | w :: r -> lines_kept r; Plain.outside_def 1Z w.number 1_000_000_000Z; Villages_laws.same_number w.number; land_kept w.land_; (match lines_of l with h :: _ -> same_line_def w h | [] -> ())
let rec (places_are_kept @ total) (l : {l : Area_spec.corner option list | not (Villages_plain.place_outside l)}) : {u : unit | places_kept l} =
  Villages_plain.place_outside_def l; places_kept_def l; match l with [] -> () | p :: r -> places_are_kept r; place_of_def p; same_place_def p (place_of p); (match p with None -> () | Some c -> corner_kept c)
