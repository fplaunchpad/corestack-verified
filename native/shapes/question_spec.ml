(* One question of the rule, the reasons to refuse it, and its answer as a list of numbers. Definition. *)
open Bigint
open Shape_spec
open Map_spec
open Text_order
open Meet_spec
open Census_spec

type question =
  | Repair of fill * t * t * outline * corner list
  | Remain of source * t * shape list
  | Pixels of body * map * map * outline
  | Places of meet * outline list * place list * place list option
  | Records of census
  | Merge of meet * join * outline list * outline list

(* {1 Things}  An outline, a part, a ring and a corner count as one each. *)

let[@def] rec corners_count (r : ring) : t = match r with [] -> 0Z | _ :: rest -> 1Z + corners_count rest
let[@def] rec part_things (p : part) : t = match p with [] -> 1Z | r :: rest -> 1Z + corners_count r + part_things rest
let[@def] rec things (o : outline) : t = match o with [] -> 1Z | p :: rest -> part_things p + things rest
let[@def] rec all_things (l : outline list) : t = match l with [] -> 0Z | o :: rest -> things o + all_things rest
let[@def] rec place_things (l : place list) : t = match l with [] -> 0Z | p :: rest -> things p.land_ + place_things rest
let[@def] rec water_things (l : water list) : t = match l with [] -> 0Z | w :: rest -> things w.land_ + water_things rest

(* {1 Limits} *)

let[@def] within_limits (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] is_scale (kx : t) (ky : t) : bool = within_limits 1Z kx 120_000_000Z && within_limits 1Z ky 120_000_000Z
let[@def] is_position (x : t) (y : t) : bool = within_limits (-180_000_000_000_000_000Z) x 180_000_000_000_000_000Z && within_limits (-60_000_000_000_000_000Z) y 60_000_000_000_000_000Z
let[@def] rec places_right (l : corner list) : bool = match l with [] -> true | c :: rest -> is_position c.x c.y && places_right rest
let[@def] rec part_right (p : part) : bool = match p with [] -> true | r :: rest -> places_right r && part_right rest
let[@def] rec outline_right (o : outline) : bool = match o with [] -> true | p :: rest -> part_right p && outline_right rest
let[@def] rec outlines_right (l : outline list) : bool = match l with [] -> true | o :: rest -> outline_right o && outlines_right rest
let[@def] rec lands_right (l : place list) : bool = match l with [] -> true | p :: rest -> outline_right p.land_ && lands_right rest
let[@def] rec waters_right (l : water list) : bool = match l with [] -> true | w :: rest -> outline_right w.land_ && waters_right rest
let[@def] is_area (v : t) : bool = within_limits 0Z v 100_000_000_000_000_000Z
let[@def] known_area (v : t option) : bool = match v with None -> true | Some v -> is_area v

(* {1 Section 3} *)
let[@def] rec shapes_count (l : shape list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + shapes_count rest
let[@def] rec areas_right (l : shape list) : bool = match l with [] -> true | s :: rest -> known_area s.drawn && known_area s.stored && areas_right rest

(* {1 Section 4} *)
let[@def] rec cols_count (l : t option list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + cols_count rest
let[@def] rec pixels_count (l : t option list list) : t = match l with [] -> 0Z | r :: rest -> cols_count r + pixels_count rest
let[@def] is_grid (m : map) : bool = is_position m.x0 m.y0 && within_limits 1Z m.dx 1_000_000_000_000_000Z && within_limits 1Z m.dy 1_000_000_000_000_000Z
let[@def] rec rows_of_length (n : t) (l : t option list list) : bool = match l with [] -> true | r :: rest -> cols_count r = n && rows_of_length n rest
let[@def] is_even (l : t option list list) : bool = match l with [] -> true | r :: rest -> rows_of_length (cols_count r) rest
let[@def] is_value (v : t option) : bool = match v with None -> true | Some v -> within_limits (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let[@def] rec row_right (l : t option list) : bool = match l with [] -> true | v :: rest -> is_value v && row_right rest
let[@def] rec values_right (l : t option list list) : bool = match l with [] -> true | r :: rest -> row_right r && values_right rest

(* {1 Section 5} *)
let[@def] rec letters (n : letters) : t = match n with [] -> 0Z | _ :: rest -> 1Z + letters rest
let[@def] rec names_short (l : place list) : bool = match l with [] -> true | p :: rest -> (match p.name with None -> true | Some n -> letters n <= 10_000Z) && names_short rest
let[@def] rec names_known (l : place list) : bool = match l with [] -> true | p :: rest -> (match p.name with None -> false | Some _ -> true) && names_known rest
let[@def] or_none (l : place list option) : place list = match l with None -> [] | Some l -> l

(* {1 Section 6} *)
let[@def] rec points_count (l : point list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + points_count rest
let[@def] rec scales_right (l : point list) : bool = match l with [] -> true | p :: rest -> is_scale p.pkx p.pky && scales_right rest
let[@def] rec positions_right (l : point list) : bool = match l with [] -> true | p :: rest -> is_position p.px p.py && positions_right rest
let[@def] is_size (v : t) : bool = within_limits 0Z v 10_000_000_000_000Z
let[@def] rec water_sizes (l : water list) : bool = match l with [] -> true | w :: rest -> is_size w.size_ && water_sizes rest
let[@def] rec point_sizes (l : point list) : bool = match l with [] -> true | p :: rest -> (match p.psize with None -> true | Some v -> is_size v) && point_sizes rest
let[@def] rec all_different (l : letters list) : bool = match l with [] -> true | n :: rest -> not (has_name rest n) && all_different rest
let[@def] rec water_fields (n : t) (l : water list) : bool = match l with [] -> true | w :: rest -> length w.own = n && water_fields n rest
let[@def] rec point_fields (n : t) (l : point list) : bool = match l with [] -> true | p :: rest -> length p.fields = n && point_fields n rest

(* {1 Reasons}  The first that holds, as ten times the section and its place in the list of the rule. 0 is none. *)

let[@def] refusal (q : question) : t =
  match q with
  | Repair (_, kx, ky, o, l) ->
    if 100_000_000Z < things o + corners_count l then 20Z else if not (is_scale kx ky) then 21Z else if not (outline_right o) then 22Z else if not (places_right l) then 23Z else 0Z
  | Remain (_, least, l) -> if 1_000_000Z < shapes_count l then 30Z else if not (is_area least) then 31Z else if not (areas_right l) then 32Z else 0Z
  | Pixels (b, m, n, o) ->
    if 100_000_000Z < things o || 1_000_000_000Z < pixels_count m.rows + pixels_count n.rows then 40Z
    else if not (is_scale b.kx b.ky) then 41Z else if not (is_area b.size) then 42Z else if not (outline_right o) then 43Z
    else if not (within_limits 0Z b.grow 1_000_000Z && is_area b.small) then 44Z else if not (is_grid m && is_grid n) then 45Z
    else if not (is_even m.rows && is_even n.rows) then 46Z else if not (values_right m.rows && values_right n.rows) then 47Z else 0Z
  | Places (_, l, w, v) ->
    let v = or_none v in
    if 100_000_000Z < all_things l + place_things w + place_things v || not (names_short w && names_short v) then 50Z
    else if not (outlines_right l && lands_right w && lands_right v) then 51Z else if not (names_known w) then 52Z else 0Z
  | Records c ->
    if 1_000_000Z < points_count c.points || 100_000_000Z < water_things c.waters || 1000Z < how_many c.columns || 1000Z < how_many c.census_columns then 60Z
    else if not (within_limits 0Z c.reach 10_000_000Z) then 61Z else if not (scales_right c.points) then 62Z else if not (waters_right c.waters) then 63Z
    else if not (positions_right c.points) then 64Z else if not (water_sizes c.waters && point_sizes c.points) then 65Z
    else if not (all_different c.columns && all_different c.census_columns) then 66Z
    else if not (water_fields (how_many c.columns) c.waters && point_fields (how_many c.census_columns) c.points) then 67Z else 0Z
  | Merge (_, _, l, k) -> if 100_000_000Z < all_things l + all_things k then 70Z else if not (outlines_right l && outlines_right k) then 71Z else 0Z

(* {1 Writing}  A list is its length and then its members. A number that can be missing is 1 and the number, or 0. A text is its length and its characters,
   and a missing one is -1. [more] is what follows. *)

let[@def] rec ring_written (r : ring) (more : t list) : t list = match r with [] -> more | c :: rest -> c.x :: c.y :: ring_written rest more
let[@def] rec rings_count (p : part) : t = match p with [] -> 0Z | _ :: rest -> 1Z + rings_count rest
let[@def] rec rings_written (p : part) (more : t list) : t list = match p with [] -> more | r :: rest -> corners_count r :: ring_written r (rings_written rest more)
let[@def] rec parts_count (o : outline) : t = match o with [] -> 0Z | _ :: rest -> 1Z + parts_count rest
let[@def] rec parts_written (o : outline) (more : t list) : t list = match o with [] -> more | p :: rest -> rings_count p :: rings_written p (parts_written rest more)
let[@def] outline_written (o : outline) (more : t list) : t list = parts_count o :: parts_written o more
let[@def] maybe_written (v : t option) (more : t list) : t list = match v with None -> 0Z :: more | Some v -> 1Z :: v :: more
let[@def] text_written (n : letters) (more : t list) : t list = letters n :: join n more
let[@def] name_written (n : letters option) (more : t list) : t list = match n with None -> -1Z :: more | Some n -> text_written n more
let[@def] rec numbers_written (l : t list) (more : t list) : t list = match l with [] -> more | v :: rest -> v :: numbers_written rest more
let[@def] rec numbers_count (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + numbers_count rest
let[@def] list_written (l : t list) (more : t list) : t list = numbers_count l :: numbers_written l more

(* {1 Answers} *)

let[@def] rec verdicts_written (l : verdict list) : t list = match l with [] -> [] | v :: rest -> v.reason :: maybe_written v.area (verdicts_written rest)
let[@def] found_written (f : found) (more : t list) : t list = maybe_written f.best (f.taken :: f.known :: more)
let[@def] villages_written (v : villages option) (more : t list) : t list =
  match v with None -> 0Z :: more | Some v -> 1Z :: v.count_ :: v.without_name :: v.names :: name_written v.text_ (text_written v.list_ more)
let[@def] rec records_written (l : record list) : t list = match l with [] -> [] | r :: rest -> text_written r.id (r.watersheds :: villages_written r.of_villages (records_written rest))
let[@def] rec names_written (l : letters list) (more : t list) : t list = match l with [] -> more | n :: rest -> text_written n (names_written rest more)
let[@def] rec fields_written (l : letters option list) (more : t list) : t list = match l with [] -> more | n :: rest -> name_written n (fields_written rest more)
let[@def] rec tables_written (l : letters option list list) : t list = match l with [] -> [] | r :: rest -> fields_written r (tables_written rest)
let[@def] census_answer (c : census) : t list =
  let chosen = choices c c.points in let keeps = kept c 1Z c.waters chosen in let columns = all_columns c in
  list_written chosen (list_written keeps (how_many columns :: names_written columns (tables_written (all_values c c.waters keeps))))
let[@def] rec lines_count (l : line list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + lines_count rest
let[@def] rec lines_written (bodies : outline list) (ponds : outline list) (l : line list) (more : t list) : t list =
  match l with [] -> more | k :: rest -> list_written k.bodies (list_written k.ponds (outline_written (all_parts bodies k.bodies (all_parts ponds k.ponds [])) (lines_written bodies ponds rest more)))
let[@def] merged_answer (how : meet) (join : join) (bodies : outline list) (ponds : outline list) : t list =
  let l = lines how join bodies ponds in lines_count l :: lines_written bodies ponds l (list_written (shared_ponds l 1Z (number_of_outlines ponds)) [])

let[@def] answer (q : question) : t list =
  match q with
  | Repair (fill, kx, ky, o, l) -> repaired fill kx ky o l
  | Remain (source, least, l) -> let v = judged_all source (some_stored l) least l in list_written (remaining 1Z v) (verdicts_written v)
  | Pixels (b, m, n, o) -> found_written (map_found b o m) (found_written (map_found b o n) [])
  | Places (how, l, w, v) -> records_written (records how w v l 0Z)
  | Records c -> census_answer c
  | Merge (how, join, l, k) -> merged_answer how join l k
