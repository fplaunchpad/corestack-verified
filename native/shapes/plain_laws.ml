(* The first part of the second statement and the definition agree: the points of a shape, and the reasons. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Map_spec
open Meet_spec
open Census_spec
open Question_spec
open Plain

(* {1 Edges} *)

let[@def transparent] one_if (b : bool) : t = if b then 1Z else 0Z
let (edge_told @ total) (p : corner) (q : corner) (x : t) (y : t) :
    {u : unit | let e = { a = p; b = q } in counts_up p q x y === (p.y < q.y && crosses e x y) && counts_up q p x y === (q.y < p.y && crosses e x y) && climb e = (if p.y < q.y then 1Z else -1Z) && (p.y <> q.y || not (crosses e x y))} =
  let e = { a = p; b = q } in counts_up_def p q x y; counts_up_def q p x y; crosses_def e x y; climb_def e; left_def e x y;
  let same (a : t) (b : t) (c : t) (d : t) : {u : unit | (b - a) * (y - c) - (d - c) * (x - a) = a * (d - c) + (y - c) * (b - a) - x * (d - c)} = () in same p.x q.x p.y q.y;
  let back (a : t) (b : t) (c : t) (d : t) : {u : unit | (b - a) * (y - c) - (d - c) * (x - a) = x * (c - d) - (b * (c - d) + (y - d) * (a - b))} = () in back p.x q.x p.y q.y
let[@def transparent] is_odd (v : t) : bool = v mod 2Z = 1Z
let rec (path_told @ total) (first : corner) (from : corner) (later : ring) (x : t) (y : t) :
    {u : unit | let l = path first from later in let e = last_of from later in let u = ups from later x y + one_if (counts_up e first x y) in let d = downs from later x y + one_if (counts_up first e x y) in
      turns l x y = u - d && odd_crossed l x y === is_odd (u + d) && circling l = around from later + (e.x * first.y - first.x * e.y) && 0Z <= u && 0Z <= d} =
  let l = path first from later in path_def first from later; last_of_def from later; ups_def from later x y; downs_def from later x y; around_def from later; turns_def l x y; odd_crossed_def l x y; circling_def l;
  turns_def [] x y; odd_crossed_def [] x y; circling_def [];
  match later with [] -> edge_told from first x y | c :: rest -> edge_told from c x y; path_told first c rest x y
let (ring_told @ total) (r : ring) (x : t) (y : t) :
    {u : unit | let l = ring_edges r in let u = up_in r x y in let d = down_in r x y in turns l x y = u - d && odd_crossed l x y === is_odd (u + d) && direction r = (if is_plain_way r then 1Z else -1Z)} =
  ring_edges_def r; up_in_def r x y; down_in_def r x y; is_plain_way_def r; direction_def r; turns_def [] x y; odd_crossed_def [] x y; circling_def [];
  match r with [] -> () | c :: rest -> let e = last_of c rest in ups_def e r x y; downs_def e r x y; around_def e r; path_told c c rest x y

(* {1 The three ways} *)

let rec (rings_same @ total) (p : part) (x : t) (y : t) : {u : unit | in_part p x y === is_odd (rings_with p x y)} = in_part_def p x y; rings_with_def p x y; match p with [] -> () | r :: rest -> ring_told r x y; rings_same rest x y
let rec (odd_told @ total) (o : outline) (x : t) (y : t) : {u : unit | in_outline o x y === by_odd o x y} = in_outline_def o x y; by_odd_def o x y; match o with [] -> () | p :: rest -> rings_same p x y; odd_told rest x y
let rec (still_told @ total) (p : part) (x : t) (y : t) : {u : unit | 0Z <= wound_in p x y && still p x y === (wound_in p x y = 0Z)} = still_def p x y; wound_in_def p x y; match p with [] -> () | r :: rest -> ring_told r x y; still_told rest x y
let rec (round_told @ total) (o : outline) (x : t) (y : t) : {u : unit | in_round o x y === by_round o x y} =
  in_round_def o x y; by_round_def o x y; match o with [] -> () | p :: rest -> round_told rest x y; (match p with [] -> () | r :: holes -> ring_told r x y; still_told holes x y)
let rec (holes_told @ total) (p : part) (x : t) (y : t) : {u : unit | part_sum (-1Z) p x y = 0Z - holes_sum p x y} =
  part_sum_def (-1Z) p x y; holes_sum_def p x y; match p with [] -> () | r :: rest -> ring_told r x y; holes_told rest x y
let rec (sum_told @ total) (o : outline) (x : t) (y : t) : {u : unit | total_sum o x y = side_sum o x y} =
  total_sum_def o x y; side_sum_def o x y; match o with [] -> () | p :: rest -> sum_told rest x y; part_sum_def 1Z p x y; (match p with [] -> () | r :: holes -> ring_told r x y; holes_told holes x y)
let (there_told @ total) (fill : fill) (o : outline) (x : t) (y : t) : {u : unit | is_filled fill o x y === is_there fill o x y} =
  is_filled_def fill o x y; is_there_def fill o x y; match fill with Odd -> odd_told o x y | Round -> round_told o x y | Side -> sum_told o x y

(* {1 Limits} *)

let (range_told @ total) (c : corner) : {u : unit | is_position c.x c.y === not (out_of_range c)} = is_position_def c.x c.y; out_of_range_def c; within_limits_def (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z; within_limits_def (-60_000_000_000_000_000Z) c.y 60_000_000_000_000_000Z
let rec (one_told @ total) (l : corner list) : {u : unit | places_right l === not (one_out l) && corners_count l = amount l} = places_right_def l; one_out_def l; corners_count_def l; amount_def l; match l with [] -> () | c :: rest -> range_told c; one_told rest
let rec (part_told @ total) (p : part) : {u : unit | part_right p === not (ring_out p) && part_things p = 1Z + amount p + corners_of p} =
  part_right_def p; ring_out_def p; part_things_def p; amount_def p; corners_of_def p; match p with [] -> () | r :: rest -> one_told r; part_told rest
let rec (outline_told @ total) (o : outline) : {u : unit | outline_right o === not (corner_out o) && things o = things_in o} =
  outline_right_def o; corner_out_def o; things_def o; things_in_def o; amount_def o; rings_and_corners_def o; match o with [] -> () | p :: rest -> part_told p; outline_told rest; things_in_def rest
let rec (outlines_told @ total) (l : outline list) : {u : unit | outlines_right l === not (one_corner_out l) && all_things l = things_in_all l} =
  outlines_right_def l; one_corner_out_def l; all_things_def l; things_in_all_def l; match l with [] -> () | o :: rest -> outline_told o; outlines_told rest
let rec (lands_told @ total) (l : place list) : {u : unit | lands_right l === not (one_corner_out (lands l)) && place_things l = things_in_all (lands l)} =
  lands_right_def l; lands_def l; place_things_def l; one_corner_out_def (lands l); things_in_all_def (lands l); match l with [] -> () | p :: rest -> outline_told p.land_; lands_told rest
let rec (waters_told @ total) (l : water list) : {u : unit | waters_right l === not (one_corner_out (lands_of_waters l)) && water_things l = things_in_all (lands_of_waters l)} =
  waters_right_def l; lands_of_waters_def l; water_things_def l; one_corner_out_def (lands_of_waters l); things_in_all_def (lands_of_waters l); match l with [] -> () | w :: rest -> outline_told w.land_; waters_told rest
let (scale_told @ total) (kx : t) (ky : t) : {u : unit | is_scale kx ky === not (bad_scale kx ky)} = is_scale_def kx ky; bad_scale_def kx ky; within_limits_def 1Z kx 120_000_000Z; within_limits_def 1Z ky 120_000_000Z
let (area_told @ total) (v : t) : {u : unit | is_area v === not (bad_area v)} = is_area_def v; bad_area_def v; within_limits_def 0Z v 100_000_000_000_000_000Z
let (known_told @ total) (v : t option) : {u : unit | known_area v === not (bad_known v)} = known_area_def v; bad_known_def v; match v with None -> () | Some v -> area_told v
let rec (shapes_told @ total) (l : shape list) : {u : unit | areas_right l === not (bad_shape l) && shapes_count l = amount l} = areas_right_def l; bad_shape_def l; shapes_count_def l; amount_def l; match l with [] -> () | s :: rest -> known_told s.drawn; known_told s.stored; shapes_told rest
let rec (cols_told @ total) (l : t option list) : {u : unit | cols_count l = amount l} = cols_count_def l; amount_def l; match l with [] -> () | _ :: rest -> cols_told rest
let rec (pixels_same @ total) (l : t option list list) : {u : unit | pixels_count l = all_pixels l} = pixels_count_def l; all_pixels_def l; match l with [] -> () | r :: rest -> cols_told r; pixels_same rest
let (grid_told @ total) (m : map) : {u : unit | is_grid m === not (bad_grid m)} = is_grid_def m; bad_grid_def m; range_told { x = m.x0; y = m.y0 }; within_limits_def 1Z m.dx 1_000_000_000_000_000Z; within_limits_def 1Z m.dy 1_000_000_000_000_000Z
let rec (rows_same @ total) (r : t option list) (l : t option list list) : {u : unit | rows_of_length (cols_count r) l === not (uneven_rows (r :: l))} =
  rows_of_length_def (cols_count r) l; uneven_rows_def (r :: l); match l with [] -> uneven_rows_def [ r ] | s :: rest -> cols_told r; cols_told s; if cols_count r = cols_count s then rows_same s rest else ()
let (even_told @ total) (l : t option list list) : {u : unit | is_even l === not (uneven_rows l)} = is_even_def l; uneven_rows_def l; match l with [] -> () | r :: rest -> rows_same r rest
let rec (taken_row_same @ total) (l : t option list) : {u : unit | row_right l === not (bad_value l)} = row_right_def l; bad_value_def l; match l with [] -> () | v :: rest -> taken_row_same rest; is_value_def v; (match v with None -> () | Some v -> within_limits_def (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z)
let rec (values_told @ total) (l : t option list list) : {u : unit | values_right l === not (bad_row l)} = values_right_def l; bad_row_def l; match l with [] -> () | r :: rest -> taken_row_same r; values_told rest
let rec (letters_told @ total) (l : t list) : {u : unit | letters l = amount l} = letters_def l; amount_def l; match l with [] -> () | _ :: rest -> letters_told rest
let rec (names_told @ total) (l : place list) : {u : unit | names_short l === not (long_name l) && names_known l === not (no_name l)} =
  names_short_def l; long_name_def l; names_known_def l; no_name_def l; match l with [] -> () | p :: rest -> names_told rest; (match p.name with None -> () | Some n -> letters_told n)
let rec (points_told @ total) (l : point list) : {u : unit | points_count l = amount l && scales_right l === not (bad_point_scale l) && positions_right l === not (point_out l) && point_sizes l === not (bad_point l)} =
  points_count_def l; amount_def l; scales_right_def l; bad_point_scale_def l; positions_right_def l; point_out_def l; point_sizes_def l; bad_point_def l;
  match l with [] -> () | p :: rest -> points_told rest; scale_told p.pkx p.pky; range_told { x = p.px; y = p.py }; (match p.psize with None -> () | Some v -> is_size_def v; bad_size_def v; within_limits_def 0Z v 10_000_000_000_000Z)
let rec (sizes_told @ total) (l : water list) : {u : unit | water_sizes l === not (bad_water l)} = water_sizes_def l; bad_water_def l; match l with [] -> () | w :: rest -> sizes_told rest; is_size_def w.size_; bad_size_def w.size_; within_limits_def 0Z w.size_ 10_000_000_000_000Z
let rec (equal_told @ total) (a : t list) (b : t list) : {u : unit | equal_texts a b === Text_order.same_text b a} = equal_texts_def a b; Text_order.same_text_def b a; match a, b with _ :: a, _ :: b -> equal_told a b | _ -> ()
let rec (named_told @ total) (n : t list) (l : t list list) : {u : unit | named n l === has_name l n} = named_def n l; has_name_def l n; match l with [] -> () | m :: rest -> equal_told n m; named_told n rest
let rec (twice_told @ total) (l : t list list) : {u : unit | all_different l === not (twice l) && how_many l = amount l} = all_different_def l; twice_def l; how_many_def l; amount_def l; match l with [] -> () | n :: rest -> named_told n rest; twice_told rest
let rec (length_told @ total) (l : t list option list) : {u : unit | length l = amount l} = length_def l; amount_def l; match l with [] -> () | _ :: rest -> length_told rest
let rec (water_rows_told @ total) (n : t) (l : water list) : {u : unit | water_fields n l === not (water_row_off n l)} = water_fields_def n l; water_row_off_def n l; match l with [] -> () | w :: rest -> length_told w.own; water_rows_told n rest
let rec (point_rows_told @ total) (n : t) (l : point list) : {u : unit | point_fields n l === not (point_row_off n l)} = point_fields_def n l; point_row_off_def n l; match l with [] -> () | p :: rest -> length_told p.fields; point_rows_told n rest

(* {1 Reasons} *)

let (refusal_told @ total) (q : question) : {u : unit | refusal q = refused_with q} =
  refusal_def q; refused_with_def q; section_def q;
  let ask (k : t) : {u : unit | first_against q k = (if 8Z < k then 0Z else if is_against q k then k else first_against q (k + 1Z))} = first_against_def q k in
  ask 1Z; ask 2Z; ask 3Z; ask 4Z; ask 5Z; ask 6Z; ask 7Z; ask 8Z; ask 9Z;
  is_against_def q 1Z; is_against_def q 2Z; is_against_def q 3Z; is_against_def q 4Z; is_against_def q 5Z; is_against_def q 6Z; is_against_def q 7Z; is_against_def q 8Z;
  match q with
  | Repair (_, kx, ky, o, l) -> outline_told o; one_told l; scale_told kx ky
  | Remain (_, least, l) -> shapes_told l; area_told least
  | Pixels (b, m, n, o) ->
    outline_told o; pixels_same m.rows; pixels_same n.rows; scale_told b.kx b.ky; area_told b.size; area_told b.small; within_limits_def 0Z b.grow 1_000_000Z; grid_told m; grid_told n; even_told m.rows; even_told n.rows; values_told m.rows; values_told n.rows
  | Places (_, l, w, v) -> or_none_def v; let k = or_none v in outlines_told l; lands_told w; lands_told k; names_told w; names_told k
  | Records c ->
    points_told c.points; waters_told c.waters; twice_told c.columns; twice_told c.census_columns; within_limits_def 0Z c.reach 10_000_000Z; sizes_told c.waters; water_rows_told (amount c.columns) c.waters; point_rows_told (amount c.census_columns) c.points
  | Merge (_, _, l, k) -> outlines_told l; outlines_told k
