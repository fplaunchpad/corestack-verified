(* Section 3 of rule_2.md a second time, from the places of the answer: which watershed a settlement or a well may name, seen from all others, which watersheds are chosen, seen
   from the values that were given out for the settlements, and which numbers a centre may have. Which watershed is seen from the others by the words of site_plain.ml of
   native/places. Of the definition nothing is used but the types of the format and handed.ml, which makes lines of native/places. [a] are the values of the answer
   behind the 0. *)
open Bigint
open Land_spec
open In_places
open Handed
open Land_plain
open Plain

(* {1 The watershed of a position} *)

(* The number that a value is, as a number of the machine. *)
let[@def] machine (v : t option) : int = match v with None -> 0 | Some v -> (match to_int_opt v with Some n -> n | None -> 0)
let[@def] is_value (v : t option) (w : t) : bool = match v with None -> false | Some v -> v = w
(* [s] is the state and [n] the number for the position [f]: 3 and 0 without a place, 2 and 0 when no number can be given, and else 1 and a number that can be given, before which
   no other one comes. *)
let[@def] is_found (pick : int) (l : Form_spec.line list) (f : Form_spec.place) (s : t option) (n : t option) : bool =
  if not (Site_plain.has_place f) then is_value s 3Z && is_value n 0Z
  else if Site_plain.no_one pick f l 0 then is_value s 2Z && is_value n 0Z
  else let v = machine n in is_value s 1Z && is_value n (of_int v) && Site_plain.some_line v l && Site_plain.can pick f l v && Site_plain.no_better pick f l v 0

(* {1 The chosen watersheds} *)

(* One of the first [h] pairs is 1 and [v]. *)
let[@def] rec is_chosen (v : int) (h : t) (a : t option list) : bool =
  if h <= 0Z then false else match a with [] -> false | s :: a -> (match a with [] -> false | n :: a -> is_chosen v (h - 1Z) a || (is_value s 1Z && is_value n (of_int v)))
[@@decreases if h < 0Z then 0Z else h]
let[@def] rec lines_kept (h : t) (a : t option list) (l : Form_spec.line list) : Form_spec.line list =
  match l with [] -> [] | k :: r -> if (match k.Form_spec.number with None -> false | Some v -> is_chosen v h a) then k :: lines_kept h a r else lines_kept h a r
let[@def] rec lands_together (l : Form_spec.line list) : Form_spec.outline = match l with [] -> [] | k :: r -> Shapes_plain.onto (Shapes_plain.parts_of k) (lands_together r)

(* {1 A centre}  The sums over the sides of a ring: [axis] 0 for the area, 1 for the longitude and 2 for the latitude. A ring counts for what it is the other way round when its
   area is below 0, and for nothing when it is 0. *)

let[@def] cross (p : Form_spec.corner) (q : Form_spec.corner) : t = of_int p.Form_spec.x * of_int q.Form_spec.y - of_int q.Form_spec.x * of_int p.Form_spec.y
let[@def] arm (axis : t) (p : Form_spec.corner) (q : Form_spec.corner) : t =
  if axis = 1Z then of_int p.Form_spec.x + of_int q.Form_spec.x else if axis = 2Z then of_int p.Form_spec.y + of_int q.Form_spec.y else 1Z
let[@def] rec side_total (axis : t) (from : Form_spec.corner list) (upto : Form_spec.corner list) : t =
  match from with [] -> 0Z | p :: from -> (match upto with [] -> 0Z | q :: upto -> side_total axis from upto + arm axis p q * cross p q)
let[@def] ring_total (axis : t) (r : Form_spec.corner list) : t =
  let e = Shapes_plain.ends r in let a = side_total 0Z r e in if a = 0Z then 0Z else if 0Z < a then side_total axis r e else 0Z - side_total axis r e
let[@def] rec rings_total (axis : t) (l : Form_spec.corner list list) : t = match l with [] -> 0Z | r :: s -> rings_total axis s + ring_total axis r
let[@def] rec land_total (axis : t) (o : Form_spec.outline) : t =
  match o with [] -> 0Z | p :: s -> land_total axis s + (match p with [] -> 0Z | r :: holes -> ring_total axis r - rings_total axis holes)
(* The number nearest to 10^9 X / (3 A 10^15), and the same for Y. *)
let[@def] near_to (o : Form_spec.outline) (axis : t) (v : t option) : bool =
  match v with None -> false | Some v -> is_nearest (1_000_000_000Z * land_total axis o) (3Z * land_total 0Z o * 1_000_000_000_000_000Z) v
let[@def] no_value (v : t option) : bool = match v with None -> true | Some _ -> false
let[@def] is_centre (o : Form_spec.outline) (east : t option) (north : t option) : bool =
  if land_total 0Z o < 1Z then no_value east && no_value north else near_to o 1Z east && near_to o 2Z north

(* {1 The parts of an answer} *)

let[@def] rec wells_told (pick : int) (l : Form_spec.line list) (p : Area_spec.corner option list) (a : t option list) : bool =
  match p with
  | [] -> (match a with [] -> true | _ :: _ -> false)
  | c :: p -> (match a with [] -> false | s :: a -> (match a with [] -> false | n :: a -> is_found pick l (place_of c) s n && wells_told pick l p a))
(* The centre of the village, and behind it the wells. *)
let[@def] village_told (pick : int) (every : bool) (l : Form_spec.line list) (kept : Form_spec.line list) (wells : Area_spec.corner option list) (a : t option list) : bool =
  match a with [] -> false | east :: a -> (match a with [] -> false | north :: a -> is_centre (lands_together kept) east north && wells_told pick (if every then l else kept) wells a)
(* The chosen watersheds with a number above [low], [k] of them, by growing number: each with its number and its centre. *)
let[@def] rec chosen_told (pick : int) (every : bool) (l : Form_spec.line list) (kept : Form_spec.line list) (wells : Area_spec.corner option list) (low : int) (k : t) (a : t option list) : bool =
  ghost_ (Shapes_plain.fewer low kept);
  match Shapes_plain.after low kept with
  | None -> k = 0Z && village_told pick every l kept wells a
  | Some v ->
    ghost_ (Shapes_plain.fewer v kept);
    (match a with [] -> false | n :: a -> (match a with [] -> false | east :: a -> (match a with [] -> false | north :: a ->
      is_value n (of_int v) && is_centre (Shapes_plain.land_of v kept) east north && chosen_told pick every l kept wells v (k - 1Z) a)))
[@@decreases Shapes_plain.lines_after low kept]
let[@def] rec how_many_places (l : Area_spec.corner option list) : t = match l with [] -> 0Z | _ :: r -> how_many_places r + 1Z
(* The pairs of the settlements, and behind them how many watersheds are chosen. [all] is the whole answer. *)
let[@def] rec homes_told (q : village) (pick : int) (l : Form_spec.line list) (p : Area_spec.corner option list) (all : t option list) (a : t option list) : bool =
  match p with
  | [] -> (match a with [] -> false | k :: a -> (match k with None -> false | Some k -> chosen_told pick (q.among = 1Z) l (lines_kept (how_many_places q.homes) all l) q.wells 0 k a))
  | c :: p -> (match a with [] -> false | s :: a -> (match a with [] -> false | n :: a -> is_found pick l (place_of c) s n && homes_told q pick l p all a))
let[@def] villages_told (q : village) (a : t option list) : bool = homes_told q (if q.pick = 1Z then 1 else 0) (lines_of q.sheds) q.homes a a

(* {1 Refusals} *)

let[@def] no_words (q : village) : bool = outside 0Z q.pick 1Z || outside 0Z q.among 1Z
let[@def] rec how_many_sheds (l : shed list) : t = match l with [] -> 0Z | _ :: r -> how_many_sheds r + 1Z
let[@def] rec things_of_sheds (l : shed list) : t = match l with [] -> 0Z | w :: r -> things_of_sheds r + things_of w.land_
let[@def] much (q : village) : bool = 10_000_000Z < how_many_sheds q.sheds || 10_000_000Z < how_many_places q.homes || 10_000_000Z < how_many_places q.wells || 100_000_000Z < things_of_sheds q.sheds
let[@def] rec shed_outside (l : shed list) : bool = match l with [] -> false | w :: r -> shed_outside r || outside 1Z w.number 1_000_000_000Z || some_far w.land_
let[@def] rec place_outside (l : Area_spec.corner option list) : bool = match l with [] -> false | p :: r -> place_outside r || (match p with None -> false | Some c -> is_far c)
let[@def] out_of_reach (q : village) : bool = shed_outside q.sheds || place_outside q.homes || place_outside q.wells
