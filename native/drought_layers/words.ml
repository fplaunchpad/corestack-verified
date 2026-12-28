(* What the words of the contract in build.sh mean: for each word of the second statement the equation that says what it is, in full names. A word of
   plain.ml, plain_figures.ml, plain_maps.ml, text_laws.ml, sense_laws.ml or whole_laws.ml that is made to say less, or nothing, fails here. build.sh
   holds this text to a checksum. Nothing is opened, so no file of the proof can put something else in front of a name.

   Not here are [cut], [append] and [together] of text_spec.ml, and [pixel], [outline_enters] and [outline_near] of the definition: the contract says of
   each what it does. [Area_spec.area] is what the theorems of native/overlaps/lean speak of. *)
let (at_means @ total) (b : Text_spec.characters) (i : int) : {u : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c |
    None -> -1)} = Text_spec.at_def b i
let (sort_of_means @ total) (c : int) : {u : unit | Text_laws.sort_of c === (match c with | 32 | 9 | 13 -> Between | 10 -> Feed | 45 -> Minus | 48 -> Digit 0Z
    | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z | 57 -> Digit 9Z |
    _ -> Other)} = Text_laws.sort_of_def c
let (bytes_means @ total) (b : Text_spec.characters) (i : int) (stop : int) : {u : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else
    (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (glued_means @ total) (l : Text_spec.text list) : {u : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later -> Text_spec.append w
    (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_means @ total) (w : Text_spec.text) : {u : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 && Text_laws.no_feed
    later)} = Text_laws.no_feed_def w
let (no_feeds_means @ total) (l : Text_spec.text list) : {u : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w &&
    Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_means @ total) (b : Text_spec.characters) : {u : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b (n -
    1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_means @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {u : unit | Text_laws.cut_into b l === (Text_laws.no_feeds l &&
    Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))} =
    Text_laws.cut_into_def b l
let (solid_means @ total) (w : Text_spec.text) : {u : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with
    Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_means @ total) (t : Text_spec.text) (w : Text_spec.text) : {u : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match t
    with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_means @ total) (t : Text_spec.text) (l : Text_spec.text list) : {u : unit | Text_laws.is_cut t l === (match l with | [] -> false | w :: more ->
    Text_laws.solid w && (match Text_laws.after t w with | None -> false | Some [] -> (match more with [] -> true | _ -> false) | Some (c :: later) -> (match
    Text_laws.sort_of c with Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_means @ total) (w : Text_spec.text) : {u : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places
    later) 10Z)} = Text_laws.places_def w
let (value_means @ total) (w : Text_spec.text) : {u : unit | Text_laws.value w === (match w with | [] -> Some 0Z | c :: later -> (match Text_laws.sort_of c,
    Text_laws.value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} = Text_laws.value_def w
let (stands_for_means @ total) (w : Text_spec.text) : {u : unit | Text_laws.stands_for w === (match w with | [] -> None | [ _ ] -> Text_laws.value w | c ::
    later -> (match Text_laws.sort_of c, Text_laws.value later with Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} =
    Text_laws.stands_for_def w
let (some_bad_means @ total) (l : Text_spec.text list) : {u : unit | Text_laws.some_bad l === (match l with [] -> false | w :: later -> (match w with [] ->
    false | _ -> (match Text_laws.stands_for w with None -> true | Some _ -> false)) || Text_laws.some_bad later)} = Text_laws.some_bad_def l
let (values_means @ total) (l : Text_spec.text list) : {u : unit | Text_laws.values l === (match l with [] -> [] | w :: later -> (match Text_laws.stands_for w
    with Some v -> v :: Text_laws.values later | None -> Text_laws.values later))} = Text_laws.values_def l
let (neat_means @ total) (place : int) (t : Text_spec.text) : {u : unit | Text_laws.neat place t === (match t with | [ 10 ] -> 2 <= place | 32 :: rest -> 2 <=
    place && Text_laws.neat 0 rest | 45 :: rest -> place = 0 && Text_laws.neat 1 rest | 48 :: rest -> place <> 1 && place <> 3 && Text_laws.neat (if place = 0
    then 3 else 2) rest | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && Text_laws.neat 2 rest | _ -> false)} = Text_laws.neat_def
    place t
let (bare_means @ total) (t : Text_spec.text) : {u : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c ::
    Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_means @ total) (t : Text_spec.text) : {u : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] -> c =
    10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
(* From here on the signs of arithmetic are those of whole numbers without a bound. *)
let ( + ) = Bigint.( + )
let ( - ) = Bigint.( - )
let ( * ) = Bigint.( * )
let ( / ) = Bigint.( / )
let ( mod ) = Bigint.( mod )
let ( < ) = Bigint.( < )
let ( <= ) = Bigint.( <= )
let (amount_means @ total) (l : Bigint.t list) : {u : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)} =
    Plain.amount_def l
let (number_at_means @ total) (l : Bigint.t list) (i : Bigint.t) : {u : unit | Plain.number_at l i === (match l with [] -> 0Z | v :: rest -> if i <= 0Z then v
    else Plain.number_at rest (i - 1Z))} = Plain.number_at_def l i
let (inside_means @ total) (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {u : unit | Plain.inside low v high === (not (v < low) && not (high < v))} = ()
let (corner_at_means @ total) (l : Bigint.t list) (p : Bigint.t) : {u : unit | Plain.corner_at l p === ({ Area_spec.x = Plain.number_at l p; y =
    Plain.number_at l (p + 1Z) })} = Plain.corner_at_def l p
let (corners_from_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.corners_from l p n === (if n < 1Z then [] else
    Plain.corner_at l p :: Plain.corners_from l (p + 2Z) (n - 1Z))} = Plain.corners_from_def l p n
let (ring_end_means @ total) (l : Bigint.t list) (p : Bigint.t) : {u : unit | Plain.ring_end l p === (p + 1Z + 2Z * Plain.number_at l p)} = Plain.ring_end_def
    l p
let (rings_from_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.rings_from l p n === (if n < 1Z then [] else
    Plain.corners_from l (p + 1Z) (Plain.number_at l p) :: Plain.rings_from l (Plain.ring_end l p) (n - 1Z))} = Plain.rings_from_def l p n
let (rings_end_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.rings_end l p n === (if n < 1Z then p else Plain.rings_end
    l (Plain.ring_end l p) (n - 1Z))} = Plain.rings_end_def l p n
let (parts_from_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.parts_from l p n === (if n < 1Z then [] else
    Plain.rings_from l (p + 1Z) (Plain.number_at l p) :: Plain.parts_from l (Plain.rings_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} =
    Plain.parts_from_def l p n
let (parts_end_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.parts_end l p n === (if n < 1Z then p else Plain.parts_end
    l (Plain.rings_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} = Plain.parts_end_def l p n
let (outlines_from_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.outlines_from l p n === (if n < 1Z then [] else
    Plain.parts_from l (p + 1Z) (Plain.number_at l p) :: Plain.outlines_from l (Plain.parts_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} =
    Plain.outlines_from_def l p n
let (outlines_end_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.outlines_end l p n === (if n < 1Z then p else
    Plain.outlines_end l (Plain.parts_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z))} = Plain.outlines_end_def l p n
let (rings_fit_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.rings_fit l p n === (n = 0Z || (0Z < n && p < Plain.amount
    l && 0Z <= Plain.number_at l p && Plain.ring_end l p <= Plain.amount l && Plain.rings_fit l (Plain.ring_end l p) (n - 1Z)))} = Plain.rings_fit_def l p n
let (parts_fit_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.parts_fit l p n === (n = 0Z || (0Z < n && p < Plain.amount
    l && Plain.rings_fit l (p + 1Z) (Plain.number_at l p) && Plain.parts_fit l (Plain.rings_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z)))} =
    Plain.parts_fit_def l p n
let (outlines_fit_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.outlines_fit l p n === (n = 0Z || (0Z < n && p <
    Plain.amount l && Plain.parts_fit l (p + 1Z) (Plain.number_at l p) && Plain.outlines_fit l (Plain.parts_end l (p + 1Z) (Plain.number_at l p)) (n - 1Z)))}
    = Plain.outlines_fit_def l p n
let (mark_at_means @ total) (l : Bigint.t list) (p : Bigint.t) : {u : unit | Plain.mark_at l p === (if Plain.number_at l p = 0Z then Missing else Known
    (Plain.number_at l (p + 1Z)))} = Plain.mark_at_def l p
let (members_from_means @ total) (l : Bigint.t list) (width : Bigint.t) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.members_from l width p n === (if n <
    1Z then [] else { group = Plain.number_at l p; weight = Plain.number_at l (p + 1Z); first = Plain.mark_at l (p + 2Z); second = (if width = 6Z then
    Plain.mark_at l (p + 4Z) else Missing) } :: Plain.members_from l width (p + width) (n - 1Z))} = Plain.members_from_def l width p n
let (mark_fits_means @ total) (l : Bigint.t list) (p : Bigint.t) : {u : unit | Plain.mark_fits l p === (Plain.number_at l p = 1Z || (Plain.number_at l p = 0Z
    && Plain.number_at l (p + 1Z) = 0Z))} = Plain.mark_fits_def l p
let (marks_fit_means @ total) (l : Bigint.t list) (width : Bigint.t) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.marks_fit l width p n === (n < 1Z ||
    (Plain.mark_fits l (p + 2Z) && (width <> 6Z || Plain.mark_fits l (p + 4Z)) && Plain.marks_fit l width (p + width) (n - 1Z)))} = Plain.marks_fit_def l
    width p n
let (fractions_fit_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.fractions_fit l p n === (n < 1Z || (((Plain.number_at
    l p = 1Z && 1Z <= Plain.number_at l (p + 2Z)) || (Plain.number_at l p = 0Z && Plain.number_at l (p + 1Z) = 0Z && Plain.number_at l (p + 2Z) = 1Z)) &&
    Plain.fractions_fit l (p + 3Z) (n - 1Z)))} = Plain.fractions_fit_def l p n
let (numbers_from_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.numbers_from l p n === (if n < 1Z then [] else
    Plain.number_at l p :: Plain.numbers_from l (p + 1Z) (n - 1Z))} = Plain.numbers_from_def l p n
let (tile_end_means @ total) (l : Bigint.t list) (p : Bigint.t) : {u : unit | Plain.tile_end l p === (p + 5Z + Plain.number_at l (p + 3Z) * Plain.number_at l
    (p + 4Z))} = Plain.tile_end_def l p
let (tiles_from_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.tiles_from l p n === (if n < 1Z then [] else { h =
    Plain.number_at l p; v = Plain.number_at l (p + 1Z); made = Plain.number_at l (p + 2Z); high = Plain.number_at l (p + 3Z); wide = Plain.number_at l (p +
    4Z); values = Plain.numbers_from l (p + 5Z) (Plain.number_at l (p + 3Z) * Plain.number_at l (p + 4Z)) } :: Plain.tiles_from l (Plain.tile_end l p) (n -
    1Z))} = Plain.tiles_from_def l p n
let (tiles_fit_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) : {u : unit | Plain.tiles_fit l p n === ((n = 0Z && p = Plain.amount l) || (0Z
    < n && p + 5Z <= Plain.amount l && 0Z <= Plain.number_at l (p + 3Z) && 0Z <= Plain.number_at l (p + 4Z) && Plain.tile_end l p <= Plain.amount l &&
    Plain.tiles_fit l (Plain.tile_end l p) (n - 1Z)))} = Plain.tiles_fit_def l p n
let (width_of_means @ total) (l : Bigint.t list) : {u : unit | Plain.width_of l === (if Plain.number_at l 1Z = 2Z then 6Z else 4Z)} = Plain.width_of_def l
let (is_question_means @ total) (l : Bigint.t list) : {u : unit | Plain.is_question l === (let n = Plain.amount l in let v (i : Bigint.t) = Plain.number_at l
    i in let kind = v 0Z in (kind = 1Z && 2Z <= n && Plain.outlines_fit l 2Z (v 1Z) && Plain.outlines_end l 2Z (v 1Z) = n) || (kind = 2Z && 8Z <= n &&
    Plain.inside 0Z (v 1Z) 1Z && Plain.outlines_fit l 8Z (v 7Z) && Plain.outlines_end l 8Z (v 7Z) = n) || (kind = 3Z && 6Z <= n && Plain.inside 1Z (v 1Z) 3Z
    && Plain.inside 0Z (v 2Z) 2Z && n = 6Z + Plain.width_of l * v 5Z && Plain.marks_fit l (Plain.width_of l) 6Z (v 5Z)) || (kind = 4Z && 8Z <= n &&
    Plain.inside 0Z (v 1Z) 1Z && Plain.inside 0Z (v 2Z) 1Z && Plain.inside 0Z (v 4Z) 2Z && 1Z <= v 6Z && (v 4Z <> 0Z || (v 5Z = 0Z && v 6Z = 1Z)) && n = 8Z +
    3Z * v 7Z && Plain.fractions_fit l 8Z (v 7Z)) || (kind = 5Z && 6Z <= n && Plain.parts_fit l 6Z (v 5Z) && Plain.parts_end l 6Z (v 5Z) = n) || (kind = 6Z &&
    0Z <= v 7Z && 9Z + v 7Z <= n && Plain.tiles_fit l (9Z + v 7Z) (v (8Z + v 7Z))))} = Plain.is_question_def l
let (far_off_means @ total) (v : Bigint.t) : {u : unit | Plain.far_off v === (v < -100_000_000_000_000_000_000_000Z || 100_000_000_000_000_000_000_000Z < v)}
    = Plain.far_off_def v
let (far_corner_means @ total) (r : Geometry_spec.ring) : {u : unit | Plain.far_corner r === (match r with [] -> false | c :: rest -> Plain.far_corner rest ||
    Plain.far_off c.Area_spec.x || Plain.far_off c.Area_spec.y)} = Plain.far_corner_def r
let (far_ring_means @ total) (p : Geometry_spec.part) : {u : unit | Plain.far_ring p === (match p with [] -> false | r :: rest -> Plain.far_ring rest ||
    Plain.far_corner r)} = Plain.far_ring_def p
let (far_part_means @ total) (o : Geometry_spec.outline) : {u : unit | Plain.far_part o === (match o with [] -> false | p :: rest -> Plain.far_part rest ||
    Plain.far_ring p)} = Plain.far_part_def o
let (far_outline_means @ total) (l : Geometry_spec.outline list) : {u : unit | Plain.far_outline l === (match l with [] -> false | o :: rest ->
    Plain.far_outline rest || Plain.far_part o)} = Plain.far_outline_def l
let (odd_grid_means @ total) (side : Bigint.t) (x0 : Bigint.t) (y0 : Bigint.t) : {u : unit | Plain.odd_grid side x0 y0 === (side < 2Z ||
    100_000_000_000_000_000_000Z < side || 2Z * (side / 2Z) < side || Plain.far_off x0 || Plain.far_off y0)} = Plain.odd_grid_def side x0 y0
let (joined_means @ total) (a : Geometry_spec.ring) (b : Geometry_spec.ring) : {u : unit | Plain.joined a b === (match a with [] -> b | c :: rest -> c ::
    Plain.joined rest b)} = Plain.joined_def a b
let (part_corners_means @ total) (p : Geometry_spec.part) : {u : unit | Plain.part_corners p === (match p with [] -> [] | r :: rest -> Plain.joined r
    (Plain.part_corners rest))} = Plain.part_corners_def p
let (all_corners_means @ total) (o : Geometry_spec.outline) : {u : unit | Plain.all_corners o === (match o with [] -> [] | p :: rest -> Plain.joined
    (Plain.part_corners p) (Plain.all_corners rest))} = Plain.all_corners_def o
let (west_most_means @ total) (v : Bigint.t) (r : Geometry_spec.ring) : {u : unit | Plain.west_most v r === (match r with [] -> v | c :: rest ->
    Plain.west_most (if c.Area_spec.x < v then c.Area_spec.x else v) rest)} = Plain.west_most_def v r
let (east_most_means @ total) (v : Bigint.t) (r : Geometry_spec.ring) : {u : unit | Plain.east_most v r === (match r with [] -> v | c :: rest ->
    Plain.east_most (if v < c.Area_spec.x then c.Area_spec.x else v) rest)} = Plain.east_most_def v r
let (south_most_means @ total) (v : Bigint.t) (r : Geometry_spec.ring) : {u : unit | Plain.south_most v r === (match r with [] -> v | c :: rest ->
    Plain.south_most (if c.Area_spec.y < v then c.Area_spec.y else v) rest)} = Plain.south_most_def v r
let (north_most_means @ total) (v : Bigint.t) (r : Geometry_spec.ring) : {u : unit | Plain.north_most v r === (match r with [] -> v | c :: rest ->
    Plain.north_most (if v < c.Area_spec.y then c.Area_spec.y else v) rest)} = Plain.north_most_def v r
let (first_column_means @ total) (l : Bigint.t list) (c : Geometry_spec.corner) (r : Geometry_spec.ring) : {u : unit | Plain.first_column l c r ===
    ((Plain.west_most c.Area_spec.x r - Plain.number_at l 4Z - Plain.number_at l 2Z) / Plain.number_at l 1Z)} = Plain.first_column_def l c r
let (next_column_means @ total) (l : Bigint.t list) (c : Geometry_spec.corner) (r : Geometry_spec.ring) : {u : unit | Plain.next_column l c r ===
    ((Plain.east_most c.Area_spec.x r + Plain.number_at l 4Z - Plain.number_at l 2Z + Plain.number_at l 1Z - 1Z) / Plain.number_at l 1Z)} =
    Plain.next_column_def l c r
let (first_row_means @ total) (l : Bigint.t list) (c : Geometry_spec.corner) (r : Geometry_spec.ring) : {u : unit | Plain.first_row l c r ===
    ((Plain.number_at l 3Z - Plain.north_most c.Area_spec.y r - Plain.number_at l 4Z) / Plain.number_at l 1Z)} = Plain.first_row_def l c r
let (next_row_means @ total) (l : Bigint.t list) (c : Geometry_spec.corner) (r : Geometry_spec.ring) : {u : unit | Plain.next_row l c r === ((Plain.number_at
    l 3Z - Plain.south_most c.Area_spec.y r + Plain.number_at l 4Z + Plain.number_at l 1Z - 1Z) / Plain.number_at l 1Z)} = Plain.next_row_def l c r
let (odd_group_means @ total) (last : Bigint.t) (l : Figure_spec.member list) : {u : unit | Plain.odd_group last l === (match l with [] -> false | m :: rest
    -> Plain.odd_group last rest || m.group <= 0Z || last < m.group)} = Plain.odd_group_def last l
let (odd_weight_means @ total) (l : Figure_spec.member list) : {u : unit | Plain.odd_weight l === (match l with [] -> false | m :: rest -> Plain.odd_weight
    rest || m.weight <= 0Z || 1_000_001Z <= m.weight)} = Plain.odd_weight_def l
let (odd_value_means @ total) (v : Figure_spec.value) : {u : unit | Plain.odd_value v === (match v with Missing -> false | Known v -> v <= -1_000_000_000_001Z
    || 1_000_000_000_001Z <= v)} = Plain.odd_value_def v
let (some_odd_value_means @ total) (l : Figure_spec.member list) : {u : unit | Plain.some_odd_value l === (match l with [] -> false | m :: rest ->
    Plain.some_odd_value rest || Plain.odd_value m.first || Plain.odd_value m.second)} = Plain.some_odd_value_def l
let (odd_bit_means @ total) (l : Bigint.t list) : {u : unit | Plain.odd_bit l === (match l with [] -> false | v :: rest -> Plain.odd_bit rest || not
    (Plain.inside 0Z v 1Z))} = Plain.odd_bit_def l
let (is_wide_means @ total) (v : Bigint.t) : {u : unit | Plain.is_wide v === (v < -2_147_483_648Z || 2_147_483_648Z <= v)} = Plain.is_wide_def v
let (some_wide_means @ total) (l : Bigint.t list) : {u : unit | Plain.some_wide l === (match l with [] -> false | v :: rest -> Plain.some_wide rest ||
    Plain.is_wide v)} = Plain.some_wide_def l
let (is_huge_means @ total) (v : Bigint.t) : {u : unit | Plain.is_huge v === (v < -1_000_000_000_000_000_000Z || 1_000_000_000_000_000_000Z < v)} =
    Plain.is_huge_def v
let (odd_tile_means @ total) (size : Bigint.t) (l : Map_spec.tile list) : {u : unit | Plain.odd_tile size l === (match l with [] -> false | k :: rest ->
    Plain.odd_tile size rest || k.high <> size || k.wide <> size || Plain.is_huge k.h || Plain.is_huge k.v || Plain.is_huge k.made || Plain.some_wide
    k.values)} = Plain.odd_tile_def size l
let (wrong_means @ total) (l : Bigint.t list) (why : Bigint.t) : {u : unit | Plain.wrong l why === (let v (i : Bigint.t) = Plain.number_at l i in if why = 10Z
    then Plain.far_outline (Plain.outlines_from l 2Z (v 1Z)) else if why = 11Z then v 1Z < 1Z || 1_000_000Z < v 1Z else if why = 20Z then Plain.odd_grid (v
    2Z) (v 3Z) (v 4Z) || not (Plain.inside 1Z (v 5Z) 100_000Z) || not (Plain.inside 1Z (v 6Z) 100_000Z) else if why = 21Z then Plain.far_outline
    (Plain.outlines_from l 8Z (v 7Z)) else if why = 22Z then v 7Z < 1Z || 1_000_000Z < v 7Z else if why = 30Z then 10_000_000Z < v 5Z || not (Plain.inside 1Z
    (v 4Z) 1_000_000Z) else if why = 31Z then Plain.odd_group (v 4Z) (Plain.members_from l (Plain.width_of l) 6Z (v 5Z)) else if why = 32Z then
    Plain.odd_weight (Plain.members_from l (Plain.width_of l) 6Z (v 5Z)) else if why = 33Z then Plain.some_odd_value (Plain.members_from l (Plain.width_of l)
    6Z (v 5Z)) else if why = 34Z then v 3Z <= 0Z || 1_000_001Z <= v 3Z else if why = 40Z then v 3Z <= 0Z || 1_000_001Z <= v 3Z else if why = 50Z then
    Plain.odd_grid (v 1Z) (v 2Z) (v 3Z) else if why = 51Z then Plain.far_part (Plain.parts_from l 6Z (v 5Z)) else if why = 52Z then v 4Z <= -1Z ||
    100_000_000_000_000_000_001Z <= v 4Z else if why = 53Z then (match Plain.all_corners (Plain.parts_from l 6Z (v 5Z)) with [] -> true | _ -> false) else if
    why = 54Z then (match Plain.all_corners (Plain.parts_from l 6Z (v 5Z)) with [] -> false | c :: r -> 100_000Z < Plain.next_column l c r -
    Plain.first_column l c r || 100_000Z < Plain.next_row l c r - Plain.first_row l c r) else if why = 60Z then not (Plain.inside 1Z (v 1Z) 10_000Z &&
    Plain.inside 1Z (v 2Z) 100_000Z && Plain.inside 1Z (v 3Z) 100_000Z && Plain.inside (-1_000_000_000Z) (v 4Z) 1_000_000_000Z && Plain.inside
    (-1_000_000_000Z) (v 5Z) 1_000_000_000Z) else if why = 61Z then v 7Z <> v 2Z * v 3Z || Plain.odd_bit (Plain.numbers_from l 8Z (v 7Z)) else if why = 62Z
    then Plain.is_wide (v 6Z) || Plain.odd_tile (v 1Z) (Plain.tiles_from l (9Z + v 7Z) (v (8Z + v 7Z))) else false)} = Plain.wrong_def l why
let (last_reason_means @ total) (kind : Bigint.t) : {u : unit | Plain.last_reason kind === (if kind = 1Z then 11Z else if kind = 2Z then 22Z else if kind = 3Z
    then 34Z else if kind = 4Z then 40Z else if kind = 5Z then 54Z else 62Z)} = Plain.last_reason_def kind
let (none_holds_means @ total) (l : Bigint.t list) (from : Bigint.t) (last : Bigint.t) : {u : unit | Plain.none_holds l from last === (last < from || (not
    (Plain.wrong l from) && Plain.none_holds l (from + 1Z) last))} = Plain.none_holds_def l from last
let (is_refused_means @ total) (l : Bigint.t list) (why : Bigint.t) : {u : unit | Plain.is_refused l why === (let kind = Plain.number_at l 0Z in Plain.inside
    (10Z * kind) why (Plain.last_reason kind) && Plain.wrong l why && Plain.none_holds l (10Z * kind) (why - 1Z))} = Plain.is_refused_def l why
let (is_accepted_means @ total) (l : Bigint.t list) : {u : unit | Plain.is_accepted l === (let kind = Plain.number_at l 0Z in Plain.none_holds l (10Z * kind)
    (Plain.last_reason kind))} = Plain.is_accepted_def l
let (has_value_means @ total) (v : Figure_spec.value) : {u : unit | Plain_figures.has_value v === (match v with Known _ -> true | Missing -> false)} =
    Plain_figures.has_value_def v
let (worth_means @ total) (v : Figure_spec.value) : {u : unit | Plain_figures.worth v === (match v with Known a -> a | Missing -> 0Z)} =
    Plain_figures.worth_def v
let (counts_means @ total) (ratio : bool) (g : Bigint.t) (m : Figure_spec.member) : {u : unit | Plain_figures.counts ratio g m === (not (m.group < g || g <
    m.group) && Plain_figures.has_value m.first && (Plain_figures.has_value m.second || not ratio))} = Plain_figures.counts_def ratio g m
let (tally_means @ total) (ratio : bool) (g : Bigint.t) (l : Figure_spec.member list) : {u : unit | Plain_figures.tally ratio g l === (match l with [] -> 0Z |
    m :: rest -> Plain_figures.tally ratio g rest + (if Plain_figures.counts ratio g m then 1Z else 0Z))} = Plain_figures.tally_def ratio g l
let (above_means @ total) (ratio : bool) (g : Bigint.t) (l : Figure_spec.member list) : {u : unit | Plain_figures.above ratio g l === (match l with [] -> 0Z |
    m :: rest -> Plain_figures.above ratio g rest + (if Plain_figures.counts ratio g m then (if ratio then Plain_figures.worth m.first else
    Plain_figures.worth m.first * m.weight) else 0Z))} = Plain_figures.above_def ratio g l
let (below_means @ total) (ratio : bool) (g : Bigint.t) (l : Figure_spec.member list) : {u : unit | Plain_figures.below ratio g l === (match l with [] -> 0Z |
    m :: rest -> Plain_figures.below ratio g rest + (if Plain_figures.counts ratio g m then (if ratio then Plain_figures.worth m.second else m.weight) else
    0Z))} = Plain_figures.below_def ratio g l
let (lighter_means @ total) (g : Bigint.t) (l : Figure_spec.member list) (v : Bigint.t) : {u : unit | Plain_figures.lighter g l v === (match l with [] -> 0Z |
    m :: rest -> Plain_figures.lighter g rest v + (if Plain_figures.counts false g m && Plain_figures.worth m.first < v then m.weight else 0Z))} =
    Plain_figures.lighter_def g l v
let (heavier_means @ total) (g : Bigint.t) (l : Figure_spec.member list) (v : Bigint.t) : {u : unit | Plain_figures.heavier g l v === (match l with [] -> 0Z |
    m :: rest -> Plain_figures.heavier g rest v + (if Plain_figures.counts false g m && v < Plain_figures.worth m.first then m.weight else 0Z))} =
    Plain_figures.heavier_def g l v
let (occurs_means @ total) (g : Bigint.t) (l : Figure_spec.member list) (v : Bigint.t) : {u : unit | Plain_figures.occurs g l v === (match l with [] -> false
    | m :: rest -> Plain_figures.occurs g rest v || (Plain_figures.counts false g m && Plain_figures.worth m.first = v))} = Plain_figures.occurs_def g l v
let (turned_means @ total) (turn : Bigint.t) (n : Bigint.t) (d : Bigint.t) (x : Bigint.t) : {u : unit | Plain_figures.turned turn n d x === (let v = x * d in
    if turn = 0Z then 2Z * n - d < 2Z * v && 2Z * v <= 2Z * n + d else if turn = 1Z then v <= n && n < v + d else n <= v && v < n + d)} =
    Plain_figures.turned_def turn n d x
let (figure_says_means @ total) (l : Bigint.t list) (m : Figure_spec.member list) (g : Bigint.t) (is_there : Bigint.t) (x : Bigint.t) : {u : unit |
    Plain_figures.figure_says l m g is_there x === (let figure = Plain.number_at l 1Z in let ratio = figure = 2Z in if Plain_figures.tally ratio g m = 0Z ||
    (ratio && Plain_figures.below true g m <= 0Z) then is_there = 0Z && x = 0Z else is_there = 1Z && (if figure = 3Z then Plain_figures.occurs g m x && 2Z *
    Plain_figures.heavier g m x <= Plain_figures.below false g m && 2Z * Plain_figures.lighter g m x < Plain_figures.below false g m else Plain_figures.turned
    (Plain.number_at l 2Z) (Plain.number_at l 3Z * Plain_figures.above ratio g m) (Plain_figures.below ratio g m) x))} = Plain_figures.figure_says_def l m g
    is_there x
let (groups_say_means @ total) (l : Bigint.t list) (m : Figure_spec.member list) (a : Bigint.t list) (g : Bigint.t) : {u : unit | Plain_figures.groups_say l m
    a g === (let last = Plain.number_at l 4Z in last < g || (Plain_figures.figure_says l m g (Plain.number_at a (2Z * g - 1Z)) (Plain.number_at a (2Z * g)) &&
    Plain_figures.groups_say l m a (g + 1Z)))} = Plain_figures.groups_say_def l m a g
let (figures_answer_means @ total) (l : Bigint.t list) (a : Bigint.t list) : {u : unit | Plain_figures.figures_answer l a === (Plain.amount a = 2Z *
    Plain.number_at l 4Z + 1Z && Plain_figures.groups_say l (Plain.members_from l (Plain.width_of l) 6Z (Plain.number_at l 5Z)) a 1Z)} =
    Plain_figures.figures_answer_def l a
let (bottom_means @ total) (l : Bigint.t list) : {u : unit | Plain_figures.bottom l === (if Plain.number_at l 2Z = 0Z then -32_767Z else 0Z)} =
    Plain_figures.bottom_def l
let (top_means @ total) (l : Bigint.t list) : {u : unit | Plain_figures.top l === (if Plain.number_at l 2Z = 0Z then 32_767Z else 65_534Z)} =
    Plain_figures.top_def l
let (is_odd_means @ total) (v : Bigint.t) : {u : unit | Plain_figures.is_odd v === (2Z * (v / 2Z) < v)} = Plain_figures.is_odd_def v
let (rounds_below_means @ total) (l : Bigint.t list) (p : Bigint.t) (q : Bigint.t) (k : Bigint.t) : {u : unit | Plain_figures.rounds_below l p q k === (let v
    = 2Z * (p * Plain.number_at l 3Z) + q in v < 2Z * (k * q) || (v = 2Z * (k * q) && Plain.number_at l 1Z = 0Z && Plain_figures.is_odd k))} =
    Plain_figures.rounds_below_def l p q k
let (on_this_side_means @ total) (l : Bigint.t list) (p : Bigint.t) (q : Bigint.t) : {u : unit | Plain_figures.on_this_side l p q === (let v = Plain.number_at
    l 5Z * q - p * Plain.number_at l 6Z in 0Z < v || (v = 0Z && Plain.number_at l 4Z = 2Z))} = Plain_figures.on_this_side_def l p q
let (differ_means @ total) (a : bool) (b : bool) : {u : unit | Plain_figures.differ_ a b === ((a || b) && not (a && b))} = ()
let (value_says_means @ total) (l : Bigint.t list) (is_there : Bigint.t) (p : Bigint.t) (q : Bigint.t) (stored : Bigint.t) (word : Bigint.t) (moved :
    Bigint.t) (back : Bigint.t) (again : Bigint.t) : {u : unit | Plain_figures.value_says l is_there p q stored word moved back again === (if is_there = 0Z
    then stored = (if Plain.number_at l 2Z = 0Z then -32_768Z else 65_535Z) && word = 0Z && moved = 0Z && back = 0Z && again = 0Z else (if
    Plain_figures.rounds_below l p q (Plain_figures.bottom l) then word = 1Z && stored = Plain_figures.bottom l else if not (Plain_figures.rounds_below l p q
    (Plain_figures.top l + 1Z)) then word = 2Z && stored = Plain_figures.top l else word = 3Z && not (Plain_figures.rounds_below l p q stored) &&
    Plain_figures.rounds_below l p q (stored + 1Z)) && moved = (if Plain.number_at l 4Z <> 0Z && Plain_figures.differ_ (Plain_figures.on_this_side l p q)
    (Plain_figures.on_this_side l stored (Plain.number_at l 3Z)) then 1Z else 0Z) && back = 1Z && again = stored)} = Plain_figures.value_says_def l is_there p
    q stored word moved back again
let (values_say_means @ total) (l : Bigint.t list) (a : Bigint.t list) (i : Bigint.t) : {u : unit | Plain_figures.values_say l a i === (Plain.number_at l 7Z
    <= i || (let p = 8Z + 3Z * i in let o = 5Z * i + 1Z in Plain_figures.value_says l (Plain.number_at l p) (Plain.number_at l (p + 1Z)) (Plain.number_at l (p
    + 2Z)) (Plain.number_at a o) (Plain.number_at a (o + 1Z)) (Plain.number_at a (o + 2Z)) (Plain.number_at a (o + 3Z)) (Plain.number_at a (o + 4Z)) &&
    Plain_figures.values_say l a (i + 1Z)))} = Plain_figures.values_say_def l a i
let (stored_answer_means @ total) (l : Bigint.t list) (a : Bigint.t list) : {u : unit | Plain_figures.stored_answer l a === (Plain.amount a = 5Z *
    Plain.number_at l 7Z + 1Z && Plain_figures.values_say l a 0Z)} = Plain_figures.stored_answer_def l a
let (passes_east_means @ total) (p : Geometry_spec.corner) (c : Geometry_spec.corner) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_maps.passes_east p c x
    y === (let rise = c.Area_spec.y - p.Area_spec.y in ((p.Area_spec.y <= y && y < c.Area_spec.y) || (c.Area_spec.y <= y && y < p.Area_spec.y)) && 0Z <
    (p.Area_spec.x * rise + (y - p.Area_spec.y) * (c.Area_spec.x - p.Area_spec.x) - x * rise) * rise)} = Plain_maps.passes_east_def p c x y
let (last_corner_means @ total) (c : Geometry_spec.corner) (r : Geometry_spec.ring) : {u : unit | Plain_maps.last_corner c r === (match r with [] -> c | d ::
    rest -> Plain_maps.last_corner d rest)} = Plain_maps.last_corner_def c r
let (passing_means @ total) (p : Geometry_spec.corner) (r : Geometry_spec.ring) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_maps.passing p r x y ===
    (match r with [] -> 0Z | c :: rest -> Plain_maps.passing c rest x y + (if Plain_maps.passes_east p c x y then 1Z else 0Z))} = Plain_maps.passing_def p r x
    y
let (part_passing_means @ total) (p : Geometry_spec.part) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_maps.part_passing p x y === (match p with [] -> 0Z
    | r :: rest -> Plain_maps.part_passing rest x y + (match r with [] -> 0Z | c :: later -> Plain_maps.passing (Plain_maps.last_corner c later) r x y))} =
    Plain_maps.part_passing_def p x y
let (is_in_means @ total) (o : Geometry_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u : unit | Plain_maps.is_in o x y === (match o with [] -> false | p ::
    rest -> Plain_maps.is_in rest x y || Plain_maps.part_passing p x y mod 2Z = 1Z)} = Plain_maps.is_in_def o x y
let (side_of_means @ total) (p : Geometry_spec.corner) (r : Geometry_spec.ring) (e : Geometry_spec.edge) : {u : unit | Plain_maps.side_of p r e === (match r
    with [] -> false | c :: rest -> Plain_maps.side_of c rest e || (e.a.x = p.Area_spec.x && e.a.y = p.Area_spec.y && e.b.x = c.Area_spec.x && e.b.y =
    c.Area_spec.y))} = Plain_maps.side_of_def p r e
let (part_side_means @ total) (p : Geometry_spec.part) (e : Geometry_spec.edge) : {u : unit | Plain_maps.part_side p e === (match p with [] -> false | r ::
    rest -> Plain_maps.part_side rest e || (match r with [] -> false | c :: later -> Plain_maps.side_of (Plain_maps.last_corner c later) r e))} =
    Plain_maps.part_side_def p e
let (is_side_means @ total) (o : Geometry_spec.outline) (e : Geometry_spec.edge) : {u : unit | Plain_maps.is_side o e === (match o with [] -> false | p ::
    rest -> Plain_maps.is_side rest e || Plain_maps.part_side p e)} = Plain_maps.is_side_def o e
let (ring_times_means @ total) (n : Bigint.t) (r : Geometry_spec.ring) : {u : unit | Plain_maps.ring_times n r === (match r with [] -> [] | c :: rest -> {
    Area_spec.x = n * c.Area_spec.x; y = n * c.Area_spec.y } :: Plain_maps.ring_times n rest)} = Plain_maps.ring_times_def n r
let (part_times_means @ total) (n : Bigint.t) (p : Geometry_spec.part) : {u : unit | Plain_maps.part_times n p === (match p with [] -> [] | r :: rest ->
    Plain_maps.ring_times n r :: Plain_maps.part_times n rest)} = Plain_maps.part_times_def n p
let (outline_times_means @ total) (n : Bigint.t) (o : Geometry_spec.outline) : {u : unit | Plain_maps.outline_times n o === (match o with [] -> [] | p :: rest
    -> Plain_maps.part_times n p :: Plain_maps.outline_times n rest)} = Plain_maps.outline_times_def n o
let (area_says_means @ total) (o : Geometry_spec.outline) (v : Bigint.t) : {u : unit | Plain_maps.area_says o v === (match Plain.all_corners o with | [] -> v
    = 0Z | c :: r -> let u = (Plain.north_most c.Area_spec.y r - Plain.south_most c.Area_spec.y r) / 32Z + 1Z in let f = Area_spec.area Area_spec.Degrees u o
    in let above = f.n * (u * u) in let below = 100_000_000_000_000_000_000_000_000_000Z * f.d in v = (2Z * above + below) / (2Z * below))} =
    Plain_maps.area_says_def o v
let (areas_say_means @ total) (o : Geometry_spec.outline list) (a : Bigint.t list) (i : Bigint.t) : {u : unit | Plain_maps.areas_say o a i === (match o with
    [] -> Plain.amount a = i | s :: rest -> Plain_maps.area_says s (Plain.number_at a i) && Plain_maps.areas_say rest a (i + 1Z))} = Plain_maps.areas_say_def
    o a i
let (centre_is_in_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (p : Bigint.t) : {u : unit | Plain_maps.centre_is_in l o p === (let s =
    Plain.number_at l 2Z in let across = Plain.number_at l 6Z in Plain_maps.is_in o (Plain.number_at l 3Z + (p mod across) * s + s / 2Z) (Plain.number_at l 4Z
    - (p / across) * s - s / 2Z))} = Plain_maps.centre_is_in_def l o p
let (a_later_one_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline list) (p : Bigint.t) : {u : unit | Plain_maps.a_later_one l o p === (match o
    with [] -> false | s :: rest -> Plain_maps.a_later_one l rest p || Plain_maps.centre_is_in l s p)} = Plain_maps.a_later_one_def l o p
let (is_own_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (later : Geometry_spec.outline list) (p : Bigint.t) : {u : unit | Plain_maps.is_own
    l o later p === (Plain_maps.centre_is_in l o p && (Plain.number_at l 1Z = 0Z || not (Plain_maps.a_later_one l later p)))} = Plain_maps.is_own_def l o
    later p
let (grid_of_means @ total) (l : Bigint.t list) : {u : unit | Plain_maps.grid_of l === ({ side = Plain.number_at l 2Z; x0 = Plain.number_at l 3Z; y0 =
    Plain.number_at l 4Z; down = Plain.number_at l 5Z; across = Plain.number_at l 6Z })} = Plain_maps.grid_of_def l
let (is_touched_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (p : Bigint.t) : {u : unit | Plain_maps.is_touched l o p ===
    (Plain_maps.centre_is_in l o p || Geometry_spec.outline_enters o (Map_spec.pixel (Plain_maps.grid_of l) (p / Plain.number_at l 6Z) (p mod Plain.number_at
    l 6Z)))} = Plain_maps.is_touched_def l o p
let (is_chosen_means @ total) (l : Bigint.t list) (own : bool) (o : Geometry_spec.outline) (later : Geometry_spec.outline list) (p : Bigint.t) : {u : unit |
    Plain_maps.is_chosen l own o later p === (if own then Plain_maps.is_own l o later p else Plain_maps.is_touched l o p)} = Plain_maps.is_chosen_def l own o
    later p
let (pixels_of_means @ total) (l : Bigint.t list) : {u : unit | Plain_maps.pixels_of l === (Plain.number_at l 5Z * Plain.number_at l 6Z)} =
    Plain_maps.pixels_of_def l
let (picked_means @ total) (l : Bigint.t list) (own : bool) (o : Geometry_spec.outline) (later : Geometry_spec.outline list) (a : Bigint.t list) (p :
    Bigint.t) (i : Bigint.t) (stop : Bigint.t) : {u : unit | Plain_maps.picked l own o later a p i stop === (let n = Plain_maps.pixels_of l in if n <= p then
    i = stop else if Plain_maps.is_chosen l own o later p then i < stop && Plain.number_at a i = p && Plain_maps.picked l own o later a (p + 1Z) (i + 1Z) stop
    else Plain_maps.picked l own o later a (p + 1Z) i stop)} = Plain_maps.picked_def l own o later a p i stop
let (has_own_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (later : Geometry_spec.outline list) (p : Bigint.t) : {u : unit |
    Plain_maps.has_own l o later p === (let n = Plain_maps.pixels_of l in p < n && (Plain_maps.is_own l o later p || Plain_maps.has_own l o later (p + 1Z)))}
    = Plain_maps.has_own_def l o later p
let (watersheds_say_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline list) (a : Bigint.t list) (i : Bigint.t) : {u : unit |
    Plain_maps.watersheds_say l o a i === (match o with | [] -> Plain.amount a = i | s :: later -> let own = Plain_maps.has_own l s later 0Z in let n =
    Plain.number_at a (i + 1Z) in let stop = i + 2Z + n in Plain.number_at a i = (if own || n = 0Z then 0Z else 1Z) && Plain_maps.picked l own s later a 0Z (i
    + 2Z) stop && Plain_maps.watersheds_say l later a stop)} = Plain_maps.watersheds_say_def l o a i
let (near_enough_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (r : Bigint.t) (c : Bigint.t) : {u : unit | Plain_maps.near_enough l o r c ===
    (let s = Plain.number_at l 1Z in Plain_maps.is_in o (Plain.number_at l 2Z + c * s + s / 2Z) (Plain.number_at l 3Z - r * s - s / 2Z) ||
    Geometry_spec.outline_near o (Plain.number_at l 4Z) (Map_spec.pixel { side = s; x0 = Plain.number_at l 2Z; y0 = Plain.number_at l 3Z; down = 0Z; across =
    0Z } r c))} = Plain_maps.near_enough_def l o r c
let (mask_says_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (a : Bigint.t list) (p : Bigint.t) : {u : unit | Plain_maps.mask_says l o a p
    === (let n = Plain.number_at a 3Z * Plain.number_at a 4Z in if n <= p then Plain.amount a = 5Z + n else Plain.number_at a (5Z + p) = (if
    Plain_maps.near_enough l o (Plain.number_at a 1Z + p / Plain.number_at a 4Z) (Plain.number_at a 2Z + p mod Plain.number_at a 4Z) then 1Z else 0Z) &&
    Plain_maps.mask_says l o a (p + 1Z))} = Plain_maps.mask_says_def l o a p
let (mask_answer_means @ total) (l : Bigint.t list) (a : Bigint.t list) : {u : unit | Plain_maps.mask_answer l a === (let o = Plain.parts_from l 6Z
    (Plain.number_at l 5Z) in match Plain.all_corners o with | [] -> false | c :: r -> Plain.number_at a 1Z = Plain.first_row l c r && Plain.number_at a 2Z =
    Plain.first_column l c r && Plain.number_at a 3Z = Plain.next_row l c r - Plain.first_row l c r && Plain.number_at a 4Z = Plain.next_column l c r -
    Plain.first_column l c r && Plain_maps.mask_says l o a 0Z)} = Plain_maps.mask_answer_def l a
let (newest_means @ total) (best : Map_spec.tile option) (k : Map_spec.tile list) (h : Bigint.t) (v : Bigint.t) : {u : unit | Plain_maps.newest best k h v ===
    (match k with | [] -> best | m :: rest -> if m.h = h && m.v = v && (match best with None -> true | Some b -> b.made < m.made) then Plain_maps.newest (Some
    m) rest h v else Plain_maps.newest best rest h v)} = Plain_maps.newest_def best k h v
let (cells_means @ total) (l : Bigint.t list) : {u : unit | Plain_maps.cells l === (Plain.number_at l 2Z * Plain.number_at l 3Z)} = Plain_maps.cells_def l
let (cell_says_means @ total) (l : Bigint.t list) (k : Map_spec.tile list) (i : Bigint.t) (value : Bigint.t) : {u : unit | Plain_maps.cell_says l k i value
    === (let size = Plain.number_at l 1Z in let row = Plain.number_at l 4Z + i / Plain.number_at l 3Z in let col = Plain.number_at l 5Z + i mod
    Plain.number_at l 3Z in let v = row / size in let h = col / size in value = (if Plain.number_at l (8Z + i) = 0Z then Plain.number_at l 6Z else match
    Plain_maps.newest None k h v with None -> Plain.number_at l 6Z | Some m -> Plain.number_at m.values ((row - v * size) * size + (col - h * size))))} =
    Plain_maps.cell_says_def l k i value
let (cells_say_means @ total) (l : Bigint.t list) (k : Map_spec.tile list) (a : Bigint.t list) (i : Bigint.t) : {u : unit | Plain_maps.cells_say l k a i ===
    (let n = Plain_maps.cells l in n <= i || (Plain_maps.cell_says l k i (Plain.number_at a (1Z + i)) && Plain_maps.cells_say l k a (i + 1Z)))} =
    Plain_maps.cells_say_def l k a i
let (some_pixel_means @ total) (l : Bigint.t list) (h : Bigint.t) (v : Bigint.t) (n : Bigint.t) : {u : unit | Plain_maps.some_pixel l h v n === (0Z < n &&
    (Plain_maps.some_pixel l h v (n - 1Z) || (let size = Plain.number_at l 1Z in let row = Plain.number_at l 4Z + (n - 1Z) / Plain.number_at l 3Z in let col =
    Plain.number_at l 5Z + (n - 1Z) mod Plain.number_at l 3Z in Plain.number_at l (7Z + n) <> 0Z && h * size <= col && col < h * size + size && v * size <=
    row && row < v * size + size)))} = Plain_maps.some_pixel_def l h v n
let (is_there_means @ total) (k : Map_spec.tile list) (h : Bigint.t) (v : Bigint.t) : {u : unit | Plain_maps.is_there k h v === (match k with [] -> false | m
    :: rest -> Plain_maps.is_there rest h v || (m.h = h && m.v = v))} = Plain_maps.is_there_def k h v
let (lacks_means @ total) (l : Bigint.t list) (k : Map_spec.tile list) (h : Bigint.t) (v : Bigint.t) : {u : unit | Plain_maps.lacks l k h v === (not
    (Plain_maps.is_there k h v) && Plain_maps.some_pixel l h v (Plain_maps.cells l))} = Plain_maps.lacks_def l k h v
let (span_of_means @ total) (l : Bigint.t list) : {u : unit | Plain_maps.span_of l === (let size = Plain.number_at l 1Z in let h1 = Plain.number_at l 5Z /
    size in let v1 = Plain.number_at l 4Z / size in { h1; v1; tall = (Plain.number_at l 5Z + Plain.number_at l 3Z - 1Z) / size - h1 + 1Z; wide_ =
    (Plain.number_at l 4Z + Plain.number_at l 2Z - 1Z) / size - v1 + 1Z })} = Plain_maps.span_of_def l
let (lacking_means @ total) (l : Bigint.t list) (k : Map_spec.tile list) (a : Bigint.t list) (s : Plain_maps.span) (j : Bigint.t) (i : Bigint.t) : {u : unit |
    Plain_maps.lacking l k a s j i === (let n = s.tall * s.wide_ in if n <= j then Plain.amount a = i else (let h = s.h1 + j / s.wide_ in let v = s.v1 + j mod
    s.wide_ in if Plain_maps.lacks l k h v then Plain.number_at a i = h && Plain.number_at a (i + 1Z) = v && Plain_maps.lacking l k a s (j + 1Z) (i + 2Z) else
    Plain_maps.lacking l k a s (j + 1Z) i))} = Plain_maps.lacking_def l k a s j i
let (tiles_answer_means @ total) (l : Bigint.t list) (a : Bigint.t list) : {u : unit | Plain_maps.tiles_answer l a === (let k = Plain.tiles_from l (9Z +
    Plain.number_at l 7Z) (Plain.number_at l (8Z + Plain.number_at l 7Z)) in let n = Plain_maps.cells l in Plain_maps.cells_say l k a 0Z && Plain.amount a =
    2Z + n + 2Z * Plain.number_at a (1Z + n) && Plain_maps.lacking l k a (Plain_maps.span_of l) 0Z (2Z + n))} = Plain_maps.tiles_answer_def l a
let (answer_says_means @ total) (l : Bigint.t list) (a : Bigint.t list) : {u : unit | Plain_maps.answer_says l a === (let kind = Plain.number_at l 0Z in
    Plain.number_at a 0Z = 0Z && (if kind = 1Z then Plain_maps.areas_say (Plain.outlines_from l 2Z (Plain.number_at l 1Z)) a 1Z else if kind = 2Z then
    Plain_maps.watersheds_say l (Plain.outlines_from l 8Z (Plain.number_at l 7Z)) a 1Z else if kind = 3Z then Plain_figures.figures_answer l a else if kind =
    4Z then Plain_figures.stored_answer l a else if kind = 5Z then Plain_maps.mask_answer l a else Plain_maps.tiles_answer l a))} = Plain_maps.answer_says_def
    l a
let (on_side_means @ total) (o : Geometry_spec.outline) (e : Geometry_spec.edge) (k : Bigint.t) (n : Bigint.t) (x : Bigint.t) (y : Bigint.t) : {u : unit |
    Sense_laws.on_side o e k n x y === (Plain_maps.is_side o e && 0Z < n && 0Z <= k && k <= n && x = n * e.a.x + k * (e.b.x - e.a.x) && y = n * e.a.y + k *
    (e.b.y - e.a.y))} = Sense_laws.on_side_def o e k n x y
let (strictly_within_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) (x : Bigint.t) (y : Bigint.t) : {u : unit | Sense_laws.strictly_within l
    p n x y === (let s = Plain.number_at l 2Z in let across = Plain.number_at l 6Z in let west = Plain.number_at l 3Z + (p mod across) * s in let north =
    Plain.number_at l 4Z - (p / across) * s in n * west < x && x < n * (west + s) && n * (north - s) < y && y < n * north)} = Sense_laws.strictly_within_def l
    p n x y
let (is_close_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (r : Bigint.t) (c : Bigint.t) (w : Sense_laws.close) : {u : unit |
    Sense_laws.is_close l o r c w === (let s = Plain.number_at l 1Z in let west = Plain.number_at l 2Z + c * s in let north = Plain.number_at l 3Z - r * s in
    let far = w.m * Plain.number_at l 4Z in 0Z < w.m && w.m * west <= w.u && w.u <= w.m * (west + s) && w.m * (north - s) <= w.v && w.v <= w.m * north && (w.u
    - w.px) * (w.u - w.px) + (w.v - w.py) * (w.v - w.py) <= far * far && (match w.on with None -> Plain_maps.is_in (Plain_maps.outline_times w.m o) w.px w.py
    | Some z -> Sense_laws.on_side o z.side z.k w.m w.px w.py))} = Sense_laws.is_close_def l o r c w
let (line_right_means @ total) (t : Text_spec.text) (out : Text_spec.text) : {u : unit | Whole_laws.line_right t out === ( let v = Text_laws.values
    (Text_spec.cut t) in let a = Text_laws.values (Text_spec.cut (Text_laws.bare out)) in Text_laws.one_line out && Text_laws.is_cut t (Text_spec.cut t) &&
    Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Text_laws.neat 0 out && not (Text_laws.some_bad (Text_spec.cut
    (Text_laws.bare out))) && (if Text_laws.some_bad (Text_spec.cut t) then a === [ 1Z ] else if not (Plain.is_question v) then a === [ 2Z ] else if
    Plain.is_accepted v then Plain_maps.answer_says v a else Plain.amount a = 1Z && Plain.is_refused v (Plain.number_at a 0Z)))} = Whole_laws.line_right_def t
    out
let (all_right_means @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {u : unit | Whole_laws.all_right l out === ( match l, out with [], [] ->
    true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false)} = Whole_laws.all_right_def l out
