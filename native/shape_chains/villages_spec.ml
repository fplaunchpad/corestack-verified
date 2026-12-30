(* Section 3 of rule_2.md: the watershed of each settlement and well, and the centre of the village. Definition. Which watershed a position has is asked of
   native/places, and the sums of an outline and its centre of native/zones, both unchanged. *)
open Bigint
open Land_spec
open In_places
open Handed

(* {1 The watershed of a position}  Its state and the number of the watershed, the first two of the four that native/places gives. *)

type found = { state : t; of_number : t }
let[@def] value (c : Shape_spec.cell) : t = match c with Shape_spec.M -> 0Z | Shape_spec.N v -> v
let[@def] found_of (l : Shape_spec.cell list) : found = match l with s :: n :: _ -> { state = value s; of_number = value n } | _ -> { state = 0Z; of_number = 0Z }
let[@def] rec all_found (pick : int) (r : Region_spec.region list) (l : Area_spec.corner option list) : found list =
  match l with [] -> [] | p :: s -> found_of (Site_spec.feature pick r (place_of p)) :: all_found pick r s

(* {1 The chosen watersheds}  The lines, in the order of the list, whose number a settlement of state 1 has. *)

let[@def] rec numbers_found (l : found list) : int list = match l with [] -> [] | f :: r -> if f.state = 1Z then small f.of_number :: numbers_found r else numbers_found r
let[@def] line_number (h : Form_spec.line) : int = match h.Form_spec.number with Some n -> n | None -> 0
let[@def] rec chosen_lines (n : int list) (l : Form_spec.line list) : Form_spec.line list =
  match l with [] -> [] | h :: r -> if Region_laws.member (line_number h) n then h :: chosen_lines n r else chosen_lines n r
let[@def] rec all_lands (l : Form_spec.line list) : Form_spec.outline = match l with [] -> [] | h :: r -> Region_spec.joined (Region_spec.shape_of h) (all_lands r)

(* {1 Centres} *)

let[@def] back (c : Form_spec.corner) : In_zones.Outline_spec.corner = { In_zones.Outline_spec.x = of_int c.Form_spec.x; y = of_int c.Form_spec.y }
let[@def] rec ring_back (r : Form_spec.corner list) : In_zones.Outline_spec.ring = match r with [] -> [] | c :: s -> back c :: ring_back s
let[@def] rec part_back (p : Form_spec.corner list list) : In_zones.Outline_spec.part = match p with [] -> [] | r :: s -> ring_back r :: part_back s
let[@def] rec land_back (o : Form_spec.outline) : In_zones.Outline_spec.part list = match o with [] -> [] | p :: s -> part_back p :: land_back s
(* The two numbers of the centre in 10^-9 degree, two marks when there is none, and [rest] behind them. A degree has 10^15 units. *)
let[@def] centre_out (o : Form_spec.outline) (rest : t option list) : t option list =
  let s = In_zones.Outline_spec.of_outline (land_back o) in
  if s.In_zones.Outline_spec.a <= 0Z then None :: None :: rest
  else let c = In_zones.Outline_spec.centre_of 1_000_000_000_000_000Z s in Some c.In_zones.Outline_spec.cx :: Some c.In_zones.Outline_spec.cy :: rest

(* {1 The answer} *)

let[@def] rec found_out (l : found list) (rest : t option list) : t option list = match l with [] -> rest | f :: r -> Some f.state :: Some f.of_number :: found_out r rest
let[@def] rec regions_out (l : Region_spec.region list) (rest : t option list) : t option list =
  match l with [] -> rest | g :: r -> Some (of_int g.Region_spec.number) :: centre_out g.Region_spec.shape (regions_out r rest)
let[@def] villages_answer (q : village) : t option list =
  let pick = small q.pick in let lines = lines_of q.sheds in let regions = Region_spec.regions lines in
  let homes = all_found pick regions q.homes in
  let kept = chosen_lines (numbers_found homes) lines in let chosen = Region_spec.regions kept in
  let wells = all_found pick (if q.among = 0Z then chosen else regions) q.wells in
  found_out homes (Some (many chosen) :: regions_out chosen (centre_out (all_lands kept) (found_out wells [])))

(* {1 What is refused}  11 Argument, 12 Size and 13 Range, the first that holds, and 0 for none. *)

let[@def] rec sheds_size (l : shed list) : t = match l with [] -> 0Z | w :: r -> land_size w.land_ + sheds_size r
let[@def] rec sheds_in (l : shed list) : bool = match l with [] -> true | w :: r -> in_ 1Z w.number 1_000_000_000Z && land_fits w.land_ && sheds_in r
let[@def] rec places_in (l : Area_spec.corner option list) : bool = match l with [] -> true | p :: r -> (match p with None -> true | Some c -> is_place c) && places_in r
let[@def] villages_refusal (q : village) : t =
  if not (in_ 0Z q.pick 1Z && in_ 0Z q.among 1Z) then 11Z
  else if not (many q.sheds <= 10_000_000Z && many q.homes <= 10_000_000Z && many q.wells <= 10_000_000Z && sheds_size q.sheds <= 100_000_000Z) then 12Z
  else if not (sheds_in q.sheds && places_in q.homes && places_in q.wells) then 13Z else 0Z
