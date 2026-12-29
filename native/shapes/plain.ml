(* The second statement: the rule once more, in its words and with none of the functions of the definition that say the same. Points and shapes, and the
   reasons to refuse a question. What it shares with the definition is named in words.ml, and is there told by laws. *)
open Bigint
open Shape_spec
open Map_spec
open Meet_spec
open Census_spec
open Question_spec

let[@def] rec amount (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: rest -> amount rest + 1Z

(* {1 The edges of a ring}  from the corner before to the next one, beginning with the last corner. *)

(* The edge from [p] to [q] goes up and counts: [q] is strictly north of the point and [p] is not, and at the height of the point the edge is strictly
   east of it. All is taken times q.y - p.y, which is above 0. *)
let[@def] counts_up (p : corner) (q : corner) (x : t) (y : t) : bool = p.y <= y && y < q.y && x * (q.y - p.y) < p.x * (q.y - p.y) + (y - p.y) * (q.x - p.x)
let[@def] rec last_of (c : corner) (r : ring) : corner = match r with [] -> c | d :: rest -> last_of d rest
let[@def] rec ups (before_ : corner) (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> (if counts_up before_ c x y then 1Z else 0Z) + ups c rest x y
(* An edge goes down when the way back goes up. *)
let[@def] rec downs (before_ : corner) (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> (if counts_up c before_ x y then 1Z else 0Z) + downs c rest x y
let[@def] up_in (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> ups (last_of c rest) r x y
let[@def] down_in (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> downs (last_of c rest) r x y
(* The sum of P.x Q.y - Q.x P.y. *)
let[@def] rec around (before_ : corner) (r : ring) : t = match r with [] -> 0Z | c :: rest -> before_.x * c.y - c.x * before_.y + around c rest
let[@def] is_plain_way (r : ring) : bool = match r with [] -> false | c :: rest -> 0Z < around (last_of c rest) r

(* {1 The three ways} *)

let[@def] rec rings_with (p : part) (x : t) (y : t) : t = match p with [] -> 0Z | r :: rest -> (if (up_in r x y + down_in r x y) mod 2Z = 1Z then 1Z else 0Z) + rings_with rest x y
let[@def] rec by_odd (o : outline) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> if rings_with p x y mod 2Z = 1Z then true else by_odd rest x y
(* How many of the rings are wound. *)
let[@def] rec wound_in (p : part) (x : t) (y : t) : t = match p with [] -> 0Z | r :: rest -> (if up_in r x y = down_in r x y then 0Z else 1Z) + wound_in rest x y
let[@def] rec by_round (o : outline) (x : t) (y : t) : bool =
  match o with [] -> false | p :: rest -> (match p with [] -> by_round rest x y | first :: holes -> if up_in first x y = down_in first x y || 0Z < wound_in holes x y then by_round rest x y else true)
(* Turns in the direction of the ring, for all rings of a part, each taken [sign] times: 1 for the first ring and -1 for the others. *)
let[@def] rec part_sum (sign : t) (p : part) (x : t) (y : t) : t =
  match p with [] -> 0Z | r :: rest -> sign * (if is_plain_way r then up_in r x y - down_in r x y else down_in r x y - up_in r x y) + part_sum (-1Z) rest x y
let[@def] rec total_sum (o : outline) (x : t) (y : t) : t = match o with [] -> 0Z | p :: rest -> part_sum 1Z p x y + total_sum rest x y
let[@def] is_there (fill : fill) (o : outline) (x : t) (y : t) : bool = match fill with Odd -> by_odd o x y | Round -> by_round o x y | Side -> 0Z < total_sum o x y

(* {1 Reasons}  A question is refused for the first of the reasons of its section that holds. *)

let[@def transparent] degrees (v : t) : t = v * 1_000_000_000_000_000Z
let[@def] out_of_range (c : corner) : bool = c.x < degrees (-180Z) || degrees 180Z < c.x || c.y < degrees (-60Z) || degrees 60Z < c.y
let[@def] rec one_out (l : corner list) : bool = match l with [] -> false | c :: rest -> if out_of_range c then true else one_out rest
let[@def] rec ring_out (p : part) : bool = match p with [] -> false | r :: rest -> if one_out r then true else ring_out rest
let[@def] rec corner_out (o : outline) : bool = match o with [] -> false | p :: rest -> if ring_out p then true else corner_out rest
let[@def] rec one_corner_out (l : outline list) : bool = match l with [] -> false | o :: rest -> if corner_out o then true else one_corner_out rest
(* Outlines, parts, rings and corners. *)
let[@def] rec corners_of (p : part) : t = match p with [] -> 0Z | r :: rest -> corners_of rest + amount r
let[@def] rec rings_and_corners (o : outline) : t = match o with [] -> 0Z | p :: rest -> rings_and_corners rest + (amount p + corners_of p)
let[@def] things_in (o : outline) : t = 1Z + amount o + rings_and_corners o
let[@def] rec things_in_all (l : outline list) : t = match l with [] -> 0Z | o :: rest -> things_in_all rest + things_in o
let[@def] rec lands (l : place list) : outline list = match l with [] -> [] | p :: rest -> p.land_ :: lands rest
let[@def] rec lands_of_waters (l : water list) : outline list = match l with [] -> [] | w :: rest -> w.land_ :: lands_of_waters rest
let[@def] bad_scale (kx : t) (ky : t) : bool = kx < 1Z || 120_000_000Z < kx || ky < 1Z || 120_000_000Z < ky
(* An area of more than 10^17, or below 0. *)
let[@def] bad_area (v : t) : bool = v < 0Z || 100_000_000Z * 1_000_000_000Z < v
let[@def] bad_known (v : t option) : bool = match v with None -> false | Some v -> bad_area v
let[@def] rec bad_shape (l : shape list) : bool = match l with [] -> false | s :: rest -> if bad_known s.drawn || bad_known s.stored then true else bad_shape rest
let[@def] rec all_pixels (l : t option list list) : t = match l with [] -> 0Z | r :: rest -> all_pixels rest + amount r
let[@def] bad_grid (m : map) : bool = out_of_range { x = m.x0; y = m.y0 } || m.dx < 1Z || degrees 1Z < m.dx || m.dy < 1Z || degrees 1Z < m.dy
(* Two rows, one after the other, differ in length. *)
let[@def] rec uneven_rows (l : t option list list) : bool = match l with [] -> false | r :: rest -> (match rest with [] -> false | s :: _ -> if amount r = amount s then uneven_rows rest else true)
let[@def] rec bad_value (r : t option list) : bool = match r with [] -> false | v :: rest -> (match v with None -> bad_value rest | Some v -> if v < -1_000_000_000_000_000Z || 1_000_000_000_000_000Z < v then true else bad_value rest)
let[@def] rec bad_row (l : t option list list) : bool = match l with [] -> false | r :: rest -> if bad_value r then true else bad_row rest
let[@def] rec long_name (l : place list) : bool = match l with [] -> false | p :: rest -> (match p.name with None -> long_name rest | Some n -> if 10_000Z < amount n then true else long_name rest)
let[@def] rec no_name (l : place list) : bool = match l with [] -> false | p :: rest -> (match p.name with None -> true | Some _ -> no_name rest)
let[@def] rec bad_point_scale (l : point list) : bool = match l with [] -> false | p :: rest -> if bad_scale p.pkx p.pky then true else bad_point_scale rest
let[@def] rec point_out (l : point list) : bool = match l with [] -> false | p :: rest -> if out_of_range { x = p.px; y = p.py } then true else point_out rest
let[@def] bad_size (v : t) : bool = v < 0Z || 10_000_000Z * 1_000_000Z < v
let[@def] rec bad_water (l : water list) : bool = match l with [] -> false | w :: rest -> if bad_size w.size_ then true else bad_water rest
let[@def] rec bad_point (l : point list) : bool = match l with [] -> false | p :: rest -> (match p.psize with None -> bad_point rest | Some v -> if bad_size v then true else bad_point rest)
let[@def] rec equal_texts (a : t list) (b : t list) : bool = match a with [] -> (match b with [] -> true | _ -> false) | c :: a -> (match b with [] -> false | d :: b -> if c = d then equal_texts a b else false)
let[@def] rec named (n : t list) (l : t list list) : bool = match l with [] -> false | m :: rest -> if equal_texts n m then true else named n rest
let[@def] rec twice (l : t list list) : bool = match l with [] -> false | n :: rest -> if named n rest then true else twice rest
let[@def] rec water_row_off (n : t) (l : water list) : bool = match l with [] -> false | w :: rest -> if amount w.own = n then water_row_off n rest else true
let[@def] rec point_row_off (n : t) (l : point list) : bool = match l with [] -> false | p :: rest -> if amount p.fields = n then point_row_off n rest else true

let[@def] section (q : question) : t = match q with Repair _ -> 2Z | Remain _ -> 3Z | Pixels _ -> 4Z | Places _ -> 5Z | Records _ -> 6Z | Merge _ -> 7Z
(* The reason with the place [k] in the list of the section, from 1. *)
let[@def] is_against (q : question) (k : t) : bool =
  match q with
  | Repair (_, kx, ky, o, l) -> if k = 1Z then 100_000_000Z < things_in o + amount l else if k = 2Z then bad_scale kx ky else if k = 3Z then corner_out o else if k = 4Z then one_out l else false
  | Remain (_, least, l) -> if k = 1Z then 1_000_000Z < amount l else if k = 2Z then bad_area least else if k = 3Z then bad_shape l else false
  | Pixels (b, m, n, o) ->
    if k = 1Z then 100_000_000Z < things_in o || 1_000_000_000Z < all_pixels m.rows + all_pixels n.rows
    else if k = 2Z then bad_scale b.kx b.ky else if k = 3Z then bad_area b.size else if k = 4Z then corner_out o
    else if k = 5Z then b.grow < 0Z || 1_000_000Z < b.grow || bad_area b.small else if k = 6Z then bad_grid m || bad_grid n
    else if k = 7Z then uneven_rows m.rows || uneven_rows n.rows else if k = 8Z then bad_row m.rows || bad_row n.rows else false
  | Places (_, l, w, v) ->
    let v = (match v with None -> [] | Some v -> v) in
    if k = 1Z then 100_000_000Z < things_in_all l + things_in_all (lands w) + things_in_all (lands v) || long_name w || long_name v
    else if k = 2Z then one_corner_out l || one_corner_out (lands w) || one_corner_out (lands v) else if k = 3Z then no_name w else false
  | Records c ->
    if k = 1Z then 1_000_000Z < amount c.points || 100_000_000Z < things_in_all (lands_of_waters c.waters) || 1000Z < amount c.columns || 1000Z < amount c.census_columns
    else if k = 2Z then c.reach < 0Z || 10_000_000Z < c.reach else if k = 3Z then bad_point_scale c.points else if k = 4Z then one_corner_out (lands_of_waters c.waters)
    else if k = 5Z then point_out c.points else if k = 6Z then bad_water c.waters || bad_point c.points else if k = 7Z then twice c.columns || twice c.census_columns
    else if k = 8Z then water_row_off (amount c.columns) c.waters || point_row_off (amount c.census_columns) c.points else false
  | Merge (_, _, l, p) -> if k = 1Z then 100_000_000Z < things_in_all l + things_in_all p else if k = 2Z then one_corner_out l || one_corner_out p else false
(* The first that holds from the place [k] on, and 0 when none of the eight does. *)
let[@def] rec first_against (q : question) (k : t) : t = if 8Z < k then 0Z else if is_against q k then k else first_against q (k + 1Z)
[@@decreases if 8Z < k then 0Z else 9Z - k]
(* 0 when it is not refused, and else ten times the section and the place in its list from 0. *)
let[@def] refused_with (q : question) : t = let k = first_against q 1Z in if k = 0Z then 0Z else 10Z * section q + (k - 1Z)
