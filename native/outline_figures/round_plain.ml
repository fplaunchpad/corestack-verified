(* Section 3 of rule_3.md a second time, from the places of the answer. Each corner of a ring is joined to the one that follows it, and the last to the first. The centre and the scales
   are asked for as in body_plain.ml of native/shape_chains_2, and the area is that of native/overlaps, whose value Lean proves. Of the definition nothing is used but the types of the
   format. The length of an edge is the function of native/recharge, whose meaning the contract says. [a] are the values of the answer behind the 0. *)
open Bigint
open Land_spec
open Plain
open Villages_plain
open Round_spec

(* {1 The length of all edges}  In thousandths of a mm. *)

let[@def] length_between (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : t =
  In_streams.Stream_spec.length_of kx ky { In_streams.Region_spec.x = a.Area_spec.x; y = a.Area_spec.y } { In_streams.Region_spec.x = b.Area_spec.x; y = b.Area_spec.y }
(* For each corner the one that follows it, and [first] for the last. *)
let[@def] rec following (first : Area_spec.corner) (r : ring) : ring = match r with [] -> [] | _ :: s -> (match s with [] -> [ first ] | b :: _ -> b :: following first s)
let[@def] rec lengths_between (kx : t) (ky : t) (from : ring) (upto : ring) : t =
  match from with [] -> 0Z | a :: f -> (match upto with [] -> 0Z | b :: u -> lengths_between kx ky f u + length_between kx ky a b)
let[@def] length_around (kx : t) (ky : t) (r : ring) : t = match r with [] -> 0Z | a :: _ -> lengths_between kx ky r (following a r)
let[@def] rec length_of_rings (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> length_of_rings kx ky s + length_around kx ky r
let[@def] rec length_of_parts (kx : t) (ky : t) (o : outline) : t = match o with [] -> 0Z | p :: s -> length_of_parts kx ky s + length_of_rings kx ky p

(* {1 The compactness} *)

let[@def] squared (v : t) : t = v * v
(* Pi is more than [pi_below] and less than [pi_below] + 1 over 10^85. The first condition holds also with a pi that is too large, and the second with one that is too small. *)
let[@def] pi_below (u : unit) : t = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z
let[@def] ten85 (u : unit) : t = 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let[@def] surely_fits (p : t) (a : t) (k : t) : bool = squared (2Z * k - 1Z) * a * 1_000_000Z * (pi_below () + 1Z) <= 100Z * squared p * ten85 ()
let[@def] surely_not (p : t) (a : t) (k : t) : bool = 100Z * squared p * ten85 () < squared (2Z * k - 1Z) * a * 1_000_000Z * pi_below ()
(* The largest whole number from 1 on that fits, and 0 when none does. *)
let[@def] is_compactness (p : t) (a : t) (k : t) : bool = 0Z <= k && (k = 0Z || surely_fits p a k) && surely_not p a (k + 1Z)
(* The compactness and its reason for the length [p] and the area [a]. *)
let[@def] is_compact (p : t) (a : t option) (k : t option) (reason : t) : bool =
  match a with
  | None -> no_value k && reason = 4Z
  | Some a -> if a < 1Z then no_value k && reason = 5Z else reason = 0Z && (match k with None -> false | Some k -> is_compactness p a k)

(* {1 The answer} *)

let[@def] is_area_of (q : basin) (v : t option) : bool =
  if q.area = 0Z then (match v, q.stored with None, None -> true | Some v, Some w -> v = w | _ -> false)
  else let f = Areas_plain.ground q.rim in match v with None -> false | Some v -> is_nearest f.Area_spec.n f.Area_spec.d v
let[@def] basin_told (q : basin) (a : t option list) : bool =
  match a with
  | k :: Some reason :: Some mm :: area :: east :: north :: Some kx :: Some ky :: [] ->
    let l = Handed.land_of q.rim in let p = length_of_parts kx ky q.rim in
    near_to l 1Z east && near_to l 2Z north && Body_plain.are_scales (Body_plain.middle l 2Z) (Some kx) (Some ky) && is_nearest p 1_000Z mm && is_area_of q area && is_compact p area k reason
  | _ -> false

(* {1 Refusals} *)

let[@def] basin_words_bad (q : basin) : bool = outside 0Z q.area 1Z
let[@def] basin_too_much (q : basin) : bool = 100_000_000Z < Land_plain.things_of q.rim
let[@def] basin_out_of_range (q : basin) : bool = Land_plain.some_far q.rim || (match q.stored with None -> false | Some v -> outside 0Z v 100_000_000_000_000Z)
let[@def] without_scales (q : basin) : bool = not (Body_plain.has_scales (Handed.land_of q.rim))
