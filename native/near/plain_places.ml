(* The places of the numbers of a line. Number 0 is the first of the line, and each number of a question is the one at a place that is
   said here with the counts of the line alone. Nothing of question_spec.ml is used but its types: no line is read or written here.

   A place [i] is where something begins, and [after_] something is the place behind it: -1 when a count is missing or below 0, or when
   the line ends too early. The laws are in place_laws.ml. *)
open Bigint
open Shape_spec
open Rule_spec
open Question_spec
open Plain_shapes

let[@def] there (v : 'a option) = match v with Some _ -> true | None -> false
(* The count at place [i], or -1. *)
let[@def] count_at (l : t list) (i : t) : t = match item l i with Some n -> if n < 0Z then -1Z else n | None -> -1Z
(* Behind [n] numbers. The last of them has to be there. *)
let[@def] after_numbers (l : t list) (i : t) (n : t) : t = if i < 0Z || n < 0Z then -1Z else if n = 0Z || there (item l (i + n - 1Z)) then i + n else -1Z

(* {1 Where things end} *)

(* A run: its count, and two numbers for each corner. *)
let[@def] after_run (l : t list) (i : t) : t = after_numbers l (i + 1Z) (2Z * count_at l i)
let[@def] rec after_runs (l : t list) (i : t) (n : t) : t = if n < 0Z then -1Z else if n = 0Z then i else after_runs l (after_run l i) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
(* A part, or a line: the count of its runs, and those. *)
let[@def] after_part (l : t list) (i : t) : t = after_runs l (i + 1Z) (count_at l i)
let[@def] rec after_parts (l : t list) (i : t) (n : t) : t = if n < 0Z then -1Z else if n = 0Z then i else after_parts l (after_part l i) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] after_outline (l : t list) (i : t) : t = after_parts l (i + 1Z) (count_at l i)
let[@def] rec after_outlines (l : t list) (i : t) (n : t) : t = if n < 0Z then -1Z else if n = 0Z then i else after_outlines l (after_outline l i) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] after_bodies (l : t list) (i : t) : t = after_outlines l (i + 1Z) (count_at l i)

(* A river or canal: 0 or 1, three fields, and then a line for 0 and an outline for 1. *)
let[@def] after_feature (l : t list) (i : t) : t =
  match item l i with Some how -> if how = 0Z then after_part l (i + 4Z) else if how = 1Z then after_outline l (i + 4Z) else -1Z | None -> -1Z
let[@def] rec after_features (l : t list) (i : t) (n : t) : t = if n < 0Z then -1Z else if n = 0Z then i else after_features l (after_feature l i) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] is_absent_at (l : t list) (i : t) = match item l i with Some n -> n = -1Z | None -> false
let[@def] after_list (l : t list) (i : t) : t = if is_absent_at l i then i + 1Z else after_features l (i + 1Z) (count_at l i)

(* Rows times columns. *)
let[@def] pixels_at (l : t list) (i : t) : t = if count_at l i < 0Z || count_at l (i + 1Z) < 0Z then -1Z else count_at l i * count_at l (i + 1Z)
(* A map: rows, columns, west, north, width and height of a pixel, 0 or else 1 and a number, and then a number for each pixel. *)
let[@def] values_at (l : t list) (i : t) : t =
  match item l (i + 6Z) with Some has -> if has = 0Z then i + 7Z else if has = 1Z && there (item l (i + 7Z)) then i + 8Z else -1Z | None -> -1Z
let[@def] after_map (l : t list) (i : t) : t = after_numbers l (values_at l i) (pixels_at l i)
(* 0, a count and two numbers for each pixel; or 1 and an outline. *)
let[@def] after_body (l : t list) (i : t) : t =
  match item l i with Some how -> if how = 0Z then after_numbers l (i + 2Z) (2Z * count_at l (i + 1Z)) else if how = 1Z then after_outline l (i + 1Z) else -1Z | None -> -1Z
let[@def] rec after_some_bodies (l : t list) (i : t) (n : t) : t = if n < 0Z then -1Z else if n = 0Z then i else after_some_bodies l (after_body l i) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] after_pixel_bodies (l : t list) (i : t) : t = after_some_bodies l (i + 1Z) (count_at l i)
let[@def] after_counted (l : t list) (i : t) : t = after_numbers l (i + 1Z) (count_at l i)
let[@def] after_share (l : t list) (i : t) : t = after_counted l (after_counted l (after_counted l i))
let[@def] rec after_shares (l : t list) (i : t) (n : t) : t = if n < 0Z then -1Z else if n = 0Z then i else after_shares l (after_share l i) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] after_all_shares (l : t list) (i : t) : t = after_shares l (i + 1Z) (count_at l i)
let[@def] after_codes (l : t list) (i : t) : t = after_numbers l (i + 2Z) (pixels_at l i)
let[@def] rec after_code_maps (l : t list) (i : t) (n : t) : t = if n < 0Z then -1Z else if n = 0Z then i else after_code_maps l (after_codes l i) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] after_all_codes (l : t list) (i : t) : t = after_code_maps l (i + 1Z) (count_at l i)

(* {1 Which lines are a question}  Its last thing ends where the line does, and each choice is 0 or 1. *)

let[@def] ends (l : t list) (i : t) = 0Z <= i && not (there (item l i))
let[@def] two_ways (l : t list) (i : t) = match item l i with Some v -> v = 0Z || v = 1Z | None -> false
let[@def] is_question (l : t list) =
  match item l 0Z with
  | None -> false
  | Some kind ->
    if kind = 1Z then ends l (after_bodies l (after_outline l 2Z))
    else if kind = 2Z then two_ways l 3Z && two_ways l 4Z && two_ways l 5Z && ends l (after_bodies l (after_list l (after_list l 6Z)))
    else if kind = 3Z then two_ways l 2Z && ends l (after_pixel_bodies l (after_map l (after_map l 7Z)))
    else if kind = 4Z then two_ways l 1Z && two_ways l 2Z && ends l (after_all_shares l 3Z)
    else if kind = 5Z then two_ways l 2Z && ends l (after_bodies l 3Z)
    else if kind = 6Z then ends l (after_all_codes l 10Z)
    else kind = 7Z && ends l (after_bodies l 5Z)

(* {1 What the numbers are}  [n], [p], [q] and [j] are the numbers of a body or feature, a part, a ring and a corner, or [j] that of a
   pixel or year. They are any numbers: an item is there exactly for those from 0 to below the count. *)

let[@def] in_count (l : t list) (i : t) (j : t) (is_there : bool) = Stdlib.( = ) is_there (0Z <= j && j < count_at l i)
let[@def] number_at (l : t list) (i : t) (v : t) = match item l i with Some w -> w = v | None -> false
(* [k] are [n] numbers from place [i] on. *)
let[@def] numbers_at (l : t list) (i : t) (n : t) (k : t list) (j : t) =
  match item k j with Some v -> 0Z <= j && j < n && number_at l (i + j) v | None -> j < 0Z || n <= j

let[@def] run_at (l : t list) (i : t) (r : run) (j : t) =
  in_count l i j (there (item r j)) && (match item r j with Some c -> number_at l (i + 1Z + 2Z * j) c.x && number_at l (i + 2Z + 2Z * j) c.y | None -> true)
let[@def] part_at (l : t list) (i : t) (m : runs) (q : t) (j : t) =
  in_count l i q (there (item m q)) && (match item m q with Some r -> run_at l (after_runs l (i + 1Z) q) r j | None -> true)
let[@def] outline_at (l : t list) (i : t) (o : outline) (p : t) (q : t) (j : t) =
  in_count l i p (there (item o p)) && (match item o p with Some m -> part_at l (after_parts l (i + 1Z) p) m q j | None -> true)
let[@def] bodies_at (l : t list) (i : t) (b : outline list) (n : t) (p : t) (q : t) (j : t) =
  in_count l i n (there (item b n)) && (match item b n with Some o -> outline_at l (after_outlines l (i + 1Z) n) o p q j | None -> true)

let[@def] feature_at (l : t list) (i : t) (f : feature) (p : t) (q : t) (j : t) =
  number_at l (i + 1Z) f.f1 && number_at l (i + 2Z) f.f2 && number_at l (i + 3Z) f.f3
  && (match f.shape with Line m -> number_at l i 0Z && part_at l (i + 4Z) m q j | Outline o -> number_at l i 1Z && outline_at l (i + 4Z) o p q j)
let[@def] list_at (l : t list) (i : t) (f : features) (n : t) (p : t) (q : t) (j : t) =
  match f with
  | Absent -> number_at l i (-1Z)
  | Present k -> 0Z <= count_at l i && in_count l i n (there (item k n)) && (match item k n with Some f -> feature_at l (after_features l (i + 1Z) n) f p q j | None -> true)

let[@def] grid_at (l : t list) (i : t) (g : grid) = number_at l i g.x0 && number_at l (i + 1Z) g.y0 && number_at l (i + 2Z) g.dx && number_at l (i + 3Z) g.dy
let[@def] map_at (l : t list) (i : t) (m : map) (j : t) =
  number_at l i m.rows && number_at l (i + 1Z) m.cols && grid_at l (i + 2Z) m.grid
  && (match m.marked with None -> number_at l (i + 6Z) 0Z | Some v -> number_at l (i + 6Z) 1Z && number_at l (i + 7Z) v)
  && numbers_at l (match m.marked with None -> i + 7Z | Some _ -> i + 8Z) (m.rows * m.cols) m.values j
let[@def] pixel_run_at (l : t list) (i : t) (k : pixel list) (j : t) =
  in_count l i j (there (item k j)) && (match item k j with Some c -> number_at l (i + 1Z + 2Z * j) c.row && number_at l (i + 2Z + 2Z * j) c.col | None -> true)
let[@def] body_at (l : t list) (i : t) (b : body) (p : t) (q : t) (j : t) =
  match b with Pixels k -> number_at l i 0Z && pixel_run_at l (i + 1Z) k j | Drawn o -> number_at l i 1Z && outline_at l (i + 1Z) o p q j
let[@def] pixel_bodies_at (l : t list) (i : t) (b : body list) (n : t) (p : t) (q : t) (j : t) =
  in_count l i n (there (item b n)) && (match item b n with Some b -> body_at l (after_some_bodies l (i + 1Z) n) b p q j | None -> true)
let[@def] share_at (l : t list) (i : t) (s : shares) (j : t) =
  let second = after_counted l i in let third = after_counted l second in
  numbers_at l (i + 1Z) (count_at l i) s.k j && numbers_at l (second + 1Z) (count_at l second) s.kr j && numbers_at l (third + 1Z) (count_at l third) s.krz j
let[@def] shares_at (l : t list) (i : t) (b : shares list) (n : t) (j : t) =
  in_count l i n (there (item b n)) && (match item b n with Some s -> share_at l (after_shares l (i + 1Z) n) s j | None -> true)
let[@def] codes_at (l : t list) (i : t) (m : codes) (j : t) =
  number_at l i m.c_rows && number_at l (i + 1Z) m.c_cols && numbers_at l (i + 2Z) (m.c_rows * m.c_cols) m.codes j
let[@def] code_maps_at (l : t list) (i : t) (b : codes list) (n : t) (j : t) =
  in_count l i n (there (item b n)) && (match item b n with Some m -> codes_at l (after_code_maps l (i + 1Z) n) m j | None -> true)

type which = { w_n : t; w_p : t; w_q : t; w_j : t }
let[@def] stands (l : t list) (question : question) (w : which) =
  let n = w.w_n in let p = w.w_p in let q = w.w_q in let j = w.w_j in
  match question with
  | Drainage d -> number_at l 0Z 1Z && number_at l 1Z d.d_unit && outline_at l 2Z d.lines p q j && bodies_at l (after_outline l 2Z) d.d_bodies n p q j
  | Type d ->
    let canals = after_list l 6Z in
    number_at l 0Z 2Z && number_at l 1Z d.t_unit && number_at l 2Z d.t_limit
    && number_at l 3Z (match d.partial with Unknown_when_absent -> 1Z | Plain -> 0Z) && number_at l 4Z (match d.pick with First -> 1Z | Nearest -> 0Z)
    && number_at l 5Z (match d.unnamed with Skip -> 1Z | Accept -> 0Z)
    && list_at l 6Z d.rivers n p q j && list_at l canals d.canals n p q j && bodies_at l (after_list l canals) d.t_bodies n p q j
  | Largest d ->
    let second = after_map l 7Z in
    number_at l 0Z 3Z && number_at l 1Z d.l_unit && number_at l 2Z (match d.fineness with Coarse -> 1Z | Fine -> 0Z) && grid_at l 3Z d.small
    && map_at l 7Z d.orders j && map_at l second d.catchments j && pixel_bodies_at l (after_map l second) d.l_bodies n p q j
  | Years d ->
    number_at l 0Z 4Z && number_at l 1Z (match d.score_by with Sum -> 1Z | Lead -> 0Z) && number_at l 2Z (match d.layer with Votes -> 1Z | Top -> 0Z) && shares_at l 3Z d.y_bodies n j
  | Corner d -> number_at l 0Z 5Z && number_at l 1Z d.c_unit && number_at l 2Z (match d.parts with First_part -> 1Z | All -> 0Z) && bodies_at l 3Z d.c_bodies n p q j
  | Water d ->
    number_at l 0Z 6Z && number_at l 1Z d.w_unit && number_at l 2Z d.w_point.x && number_at l 3Z d.w_point.y && number_at l 4Z d.w_limit && number_at l 5Z d.need
    && grid_at l 6Z d.w_grid && code_maps_at l 10Z d.maps n j
  | Watersheds d ->
    number_at l 0Z 7Z && number_at l 1Z d.s_unit && number_at l 2Z d.s_point.x && number_at l 3Z d.s_point.y && number_at l 4Z d.s_limit && bodies_at l 5Z d.watersheds n p q j
