(* Section 6 of rule_2.md a second time, from the places of the answer. Which lines are one river, and which river is before another, is read sign by sign from two names, by the words
   of plain_texts.ml of native/village_texts: no name is cleaned, and no list is sorted. A length is added up as a fraction from the share and the length of each edge. Of the
   definition nothing is used but the types of the format and [land_region]; the share and the length of an edge are those of native/recharge, and the area that two outlines have in
   common is that of native/overlaps, whose value Lean proves. [a] are the values of the answer behind the 0. *)
open Bigint
open Land_spec
open Plain
open Body_plain
open Villages_plain
open Rivers_spec

(* {1 Two names}  written one behind the other: -1 when the first is before the second, 0 when they are one name and 1 when it is behind. *)

let[@def] rec signs_onto (l : t list) (rest : t option list) : t option list = match l with [] -> rest | c :: r -> Some c :: signs_onto r rest
let[@def] text_onto (b : In_texts.Cell_spec.bag) (rest : t option list) : t option list =
  match b with In_texts.Cell_spec.Blank -> Some (-1_000_000_000_000Z) :: rest | In_texts.Cell_spec.Full l -> Some (many l) :: signs_onto l rest
let[@def] compared (a : In_texts.Cell_spec.bag) (b : In_texts.Cell_spec.bag) : t =
  let l = text_onto a (text_onto b []) in In_texts.Plain_texts.names_compared l 0Z (In_texts.Plain.behind_bag l 0Z)

(* {1 Lengths}  [up] of [down] parts of a thousandth of a mm. *)

type exact = { up : t; down : t }
let[@def] none (u : unit) : exact = { up = 0Z; down = 1Z }
let[@def] together (f : exact) (g : exact) : exact = { up = f.up * g.down + g.up * f.down; down = f.down * g.down }
let[@def] point_of (c : Area_spec.corner) : In_streams.Region_spec.point = { In_streams.Region_spec.x = c.Area_spec.x; y = c.Area_spec.y }
let[@def] edge_length (o : outline) (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : exact =
  let s = In_streams.Stream_spec.share (In_streams.Region_spec.edges_of (land_region o)) (point_of a) (point_of b) in
  { up = In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b) * s.In_streams.Fraction_spec.n; down = s.In_streams.Fraction_spec.d }
(* Each corner is joined to the next one, the last to none. *)
let[@def] rec way_length (o : outline) (kx : t) (ky : t) (r : ring) : exact =
  match r with [] -> none () | a :: s -> together (way_length o kx ky s) (match s with [] -> none () | b :: _ -> edge_length o kx ky a b)
let[@def] rec ways_length (o : outline) (kx : t) (ky : t) (p : ring list) : exact = match p with [] -> none () | r :: s -> together (ways_length o kx ky s) (way_length o kx ky r)
let[@def] rec named_length (o : outline) (kx : t) (ky : t) (name : In_texts.Cell_spec.bag) (l : line list) : exact =
  match l with [] -> none () | x :: r -> if compared x.name name = 0Z then together (named_length o kx ky name r) (ways_length o kx ky x.ways) else named_length o kx ky name r

(* {1 The rivers} *)

let[@def] rec line_at (i : t) (l : line list) : line option = match l with [] -> None | x :: r -> if i = 1Z then Some x else line_at (i - 1Z) r
(* The first line that has the name, when that in front is number [i], and 0 for none. *)
let[@def] rec first_named (name : In_texts.Cell_spec.bag) (i : t) (l : line list) : t = match l with [] -> 0Z | x :: r -> if compared x.name name = 0Z then i else first_named name (i + 1Z) r
(* For [c] rivers the first line of each and its length in mm. The name of each comes behind [before], the name of the river in front of it. *)
let[@def] rec rivers_told (q : basin) (kx : t) (ky : t) (c : t) (before : line option) (a : t option list) : bool =
  if c <= 0Z then true
  else
    match a with
    | Some i :: Some v :: a ->
      (match line_at i q.lines with
       | None -> false
       | Some x ->
         i = first_named x.name 1Z q.lines && (match before with None -> true | Some w -> compared w.name x.name < 0Z)
         && (let f = named_length q.rim kx ky x.name q.lines in is_nearest f.up (f.down * 1_000Z) v) && rivers_told q kx ky (c - 1Z) (Some x) a)
    | _ -> false
[@@decreases if c <= 0Z then 0Z else c]
(* Among [c] rivers there is one with the name; and that holds for the name of every line of [l]. *)
let[@def] rec has_river (q : basin) (c : t) (a : t option list) (name : In_texts.Cell_spec.bag) : bool =
  if c <= 0Z then false else match a with Some i :: _ :: a -> (match line_at i q.lines with None -> false | Some x -> compared x.name name = 0Z) || has_river q (c - 1Z) a name | _ -> false
[@@decreases if c <= 0Z then 0Z else c]
let[@def] rec all_have_rivers (q : basin) (c : t) (a : t option list) (l : line list) : bool = match l with [] -> true | x :: r -> all_have_rivers q c a r && has_river q c a x.name

(* {1 The answer} *)

let[@def] rec lakes_told (o : outline) (l : lake list) (a : t option list) : bool =
  match l with
  | [] -> true
  | x :: r -> (match a with Some v :: a -> (let f = Area_spec.shared Area_spec.Steps (Areas_plain.hundredth ()) x.shore o in is_nearest f.Area_spec.n f.Area_spec.d v) && lakes_told o r a | _ -> false)
(* The values behind the first [n]. *)
let[@def] rec from_place (n : t) (a : t option list) : t option list = if n <= 0Z then a else match a with [] -> [] | _ :: r -> from_place (n - 1Z) r
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec lines_in (l : line list) : t = match l with [] -> 0Z | _ :: r -> lines_in r + 1Z
let[@def] rec lakes_in (l : lake list) : t = match l with [] -> 0Z | _ :: r -> lakes_in r + 1Z
let[@def] basin_told (q : basin) (a : t option list) : bool =
  match a with
  | Some c :: a ->
    0Z <= c
    && (let o = Handed.land_of q.rim in
        match from_place (2Z * c + lakes_in q.lakes) a with
        | east :: north :: Some kx :: Some ky :: [] ->
          near_to o 1Z east && near_to o 2Z north && are_scales (middle o 2Z) (Some kx) (Some ky)
          && rivers_told q kx ky c None a && all_have_rivers q c a q.lines && lakes_told q.rim q.lakes (from_place (2Z * c) a)
        | _ -> false)
  | _ -> false

(* {1 Refusals} *)

let[@def] name_long (b : In_texts.Cell_spec.bag) : bool = match b with In_texts.Cell_spec.Blank -> false | In_texts.Cell_spec.Full s -> 1_000Z < many s
(* Each part of a line and each corner is one. *)
let[@def] rec things_of_ways (p : ring list) : t = match p with [] -> 0Z | r :: s -> things_of_ways s + 1Z + Land_plain.corners_of r
let[@def] rec things_of_lines (l : line list) : t = match l with [] -> 0Z | x :: r -> things_of_lines r + things_of_ways x.ways
let[@def] rec things_of_lakes (l : lake list) : t = match l with [] -> 0Z | x :: r -> things_of_lakes r + Land_plain.things_of x.shore
let[@def] rec some_line_long (l : line list) : bool = match l with [] -> false | x :: r -> some_line_long r || name_long x.name
let[@def] rec some_lake_long (l : lake list) : bool = match l with [] -> false | x :: r -> some_lake_long r || name_long x.called
let[@def] basin_too_much (q : basin) : bool =
  1_000_000Z < lines_in q.lines || 1_000_000Z < lakes_in q.lakes || 100_000_000Z < Land_plain.things_of q.rim + things_of_lines q.lines + things_of_lakes q.lakes || some_line_long q.lines || some_lake_long q.lakes
let[@def] rec some_line_far (l : line list) : bool = match l with [] -> false | x :: r -> some_line_far r || Land_plain.part_far x.ways
let[@def] rec some_lake_far (l : lake list) : bool = match l with [] -> false | x :: r -> some_lake_far r || Land_plain.some_far x.shore
let[@def] basin_out_of_range (q : basin) : bool = Land_plain.some_far q.rim || some_line_far q.lines || some_lake_far q.lakes
let[@def] without_scales (q : basin) : bool = not (has_scales (Handed.land_of q.rim))
