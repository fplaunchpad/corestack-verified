(* What the words of a file mean.

   A file is a list of whole numbers, its words. A list in it is its length and then its
   things, so a map is a list of rows and a row a list of numbers. [.._end] is the place after
   a thing that begins at [k], or -1 when there is none, and [.._is] says that the words at [k]
   spell a value. [input_is] is the format of the input: its fields in the order of
   [Spec.input]. *)
open Values
open Spec

type words = int iarray

(* {1 Where a thing ends} *)

(* [n] words from place [k] on. *)
let[@def] next (w : words @ immutable total) (k : int) (n : int) =
  if 0 <= k && k <= Iarray.length w && 0 <= n && n <= Iarray.length w - k then k + n else -1

(* A word at place [k]. *)
let[@def transparent] there (w : words) (k : int) = 0 <= k && k < Iarray.length w

let[@def] row_end (w : words @ immutable total) (k : int) = if there w k then next w (k + 1) (item w k) else -1

(* [n] things one after another. *)
let[@def] rec things_end (one : (int -> int) @ total) (n : int) (k : int) =
  if k < 0 then -1 else if n <= 0 then k else things_end one (n - 1) (one k)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A list of anything but numbers has at most 1,000,000 things. A map has no more rows. *)

let[@def] list_end (one : (int -> int) @ total) (w : words @ immutable total) (k : int) =
  if there w k && 0 <= item w k && item w k <= 1_000_000 && item w k < Iarray.length w - k
  then things_end one (item w k) (k + 1) else -1

let[@def] rows_end (w : words @ immutable total) (k : int) = list_end (row_end w) w k
let[@def] maps_end (w : words @ immutable total) (k : int) = list_end (rows_end w) w k
let[@def] test_end (w : words @ immutable total) (k : int) = next w k 3
let[@def] table_end (w : words @ immutable total) (k : int) = next w (list_end (test_end w) w k) 1
let[@def] tables_end (w : words @ immutable total) (k : int) = list_end (table_end w) w k
let[@def] line_end (w : words @ immutable total) (k : int) = next w k 2
let[@def] lines_end (w : words @ immutable total) (k : int) = list_end (line_end w) w k
let[@def] code_tables_end (w : words @ immutable total) (k : int) = list_end (lines_end w) w k
let[@def] range_end (w : words @ immutable total) (k : int) =
  if there w k then
    if item w k = 0 then next w k 3 else if item w k = 1 || item w k = 2 then next w k 2 else -1
  else -1
let[@def] ranges_end (w : words @ immutable total) (k : int) = list_end (range_end w) w k
let[@def] wishes_end (w : words @ immutable total) (k : int) = list_end (ranges_end w) w k

let[@def] profile_end (w : words @ immutable total) (k : int) =
  if there w k then
    if item w k = 0 then code_tables_end w (tables_end w (k + 1))
    else if item w k = 1 then rows_end w (wishes_end w (k + 1))
    else -1
  else -1

let[@def] site_end (w : words @ immutable total) (k : int) = next w (rows_end w k) 2
let[@def] sites_end (w : words @ immutable total) (k : int) = list_end (site_end w) w k

(* {1 What the words spell} *)

let[@def] word_is (w : words @ immutable total) (k : int) (j : int) (v : int) = item w (k + j) = v

let[@def] row_is (w : words @ immutable total) (k : int) (r : int iarray) =
  there w k && item w k = Iarray.length r && Fill.every (word_is w (k + 1)) r 0 (Iarray.length r)

(* The things of [a] from the [j]th on begin at [k]. *)
let[@def] rec things_are : ('a : immutable_data). (int -> 'a -> bool) @ total -> (int -> int) @ total -> 'a iarray @ immutable total -> int -> int -> bool =
  fun is one a j k ->
  if 0 <= j && j < Iarray.length a then
    (match Vox_iarray.at a j with Some v -> is k v | None -> false) && things_are is one a (j + 1) (one k)
  else true
[@@decreases let j : int = j in let n : int = Iarray.length a in if 0 <= j && j < n then n - j else 0]

let[@def] list_is : ('a : immutable_data). (int -> 'a -> bool) @ total -> (int -> int) @ total -> words -> int -> 'a iarray @ immutable total -> bool =
  fun is one w k a -> there w k && item w k = Iarray.length a && things_are is one a 0 (k + 1)

let[@def] rows_are (w : words @ immutable total) (k : int) (g : int iarray iarray) = list_is (row_is w) (row_end w) w k g
let[@def] maps_are (w : words @ immutable total) (k : int) (g : grid iarray) = list_is (rows_are w) (rows_end w) w k g

(* 1 for a limit that belongs to the piece before it. *)
let[@def] test_is (w : words @ immutable total) (k : int) (t : test) =
  item w k = t.limit && t.included = (item w (k + 1) = 1) && item w (k + 2) = t.label
let[@def] table_is (w : words @ immutable total) (k : int) (t : table) =
  list_is (test_is w) (test_end w) w k t.tests && item w (list_end (test_end w) w k) = t.otherwise
let[@def] tables_are (w : words @ immutable total) (k : int) (t : table iarray) = list_is (table_is w) (table_end w) w k t
let[@def] line_is (w : words @ immutable total) (k : int) (l : line) = item w k = l.code && item w (k + 1) = l.gives
let[@def] lines_are (w : words @ immutable total) (k : int) (t : line iarray) = list_is (line_is w) (line_end w) w k t
let[@def] code_tables_are (w : words @ immutable total) (k : int) (t : line iarray iarray) = list_is (lines_are w) (lines_end w) w k t
let[@def] range_is (w : words @ immutable total) (k : int) (r : range) =
  match r with
  | From_to (a, b) -> item w k = 0 && item w (k + 1) = a && item w (k + 2) = b
  | Below b -> item w k = 1 && item w (k + 1) = b
  | Above a -> item w k = 2 && item w (k + 1) = a
let[@def] ranges_are (w : words @ immutable total) (k : int) (r : range iarray) = list_is (range_is w) (range_end w) w k r
let[@def] wishes_are (w : words @ immutable total) (k : int) (r : range iarray iarray) = list_is (ranges_are w) (ranges_end w) w k r

let[@def] profile_is (w : words @ immutable total) (k : int) (p : profile) =
  match p with
  | Default d -> item w k = 0 && tables_are w (k + 1) d.tables && code_tables_are w (tables_end w (k + 1)) d.lines
  | Own o -> item w k = 1 && wishes_are w (k + 1) o.ranges && rows_are w (wishes_end w (k + 1)) o.wanted

let[@def] stand_in_word (s : stand_in) = match s with Best -> 0 | Worst -> 1 | No_label -> 2
let[@def] tie_word (t : tie) = match t with Lowest -> 0 | Latest -> 1 | No_class -> 2
let[@def] total_word (t : total) = match t with Accept -> 0 | Refuse -> 1
let[@def] scale_word (s : scale) = match s with Five -> 0 | Two -> 1 | Wanted -> 2
let[@def] other_word (o : other) = match o with Leave -> 0 | Count -> 1

let[@def] choices_are (w : words @ immutable total) (k : int) (c : choices) =
  item w k = stand_in_word c.missing && item w (k + 1) = stand_in_word c.unknown && item w (k + 2) = tie_word c.tie
  && item w (k + 3) = total_word c.total && item w (k + 4) = scale_word c.scale && item w (k + 5) = other_word c.other

(* Six words that each stand for a choice. *)
let[@def] choices_end (w : words @ immutable total) (k : int) =
  if 0 <= k && 0 <= item w k && item w k <= 2 && 0 <= item w (k + 1) && item w (k + 1) <= 2 && 0 <= item w (k + 2) && item w (k + 2) <= 2
    && 0 <= item w (k + 3) && item w (k + 3) <= 1 && 0 <= item w (k + 4) && item w (k + 4) <= 2 && 0 <= item w (k + 5) && item w (k + 5) <= 1
  then next w k 6 else -1

let[@def] site_is (w : words @ immutable total) (k : int) (s : site) =
  rows_are w k s.pixels && item w (rows_end w k) = s.mean_aridity && item w (rows_end w k + 1) = s.mean_aspect
let[@def] sites_are (w : words @ immutable total) (k : int) (s : site iarray) = list_is (site_is w) (site_end w) w k s

(* {1 The input}  Where each field begins. The map of the area begins at 0. *)

type places = {
  p_measured : int; p_codes : int; p_roads : int; p_streams : int; p_years : int; p_areas : int; p_small : int; p_profile : int;
  p_climate : int; p_topsoil : int; p_subsoil : int; p_rooting : int; p_soil : int; p_topography : int; p_ecology : int;
  p_distances : int; p_final : int; p_choices : int; p_sites : int; p_end : int }

let[@def] places (w : words @ immutable total) =
  let p_measured : int = rows_end w 0 in
  let p_codes : int = maps_end w p_measured in
  let p_roads : int = maps_end w p_codes in
  let p_streams : int = rows_end w p_roads in
  let p_years : int = rows_end w p_streams in
  let p_areas : int = maps_end w p_years in
  let p_small : int = row_end w p_areas in
  let p_profile : int = row_end w p_small in
  let p_climate : int = profile_end w p_profile in
  let p_topsoil : int = row_end w p_climate in
  let p_subsoil : int = row_end w p_topsoil in
  let p_rooting : int = row_end w p_subsoil in
  let p_soil : int = row_end w p_rooting in
  let p_topography : int = row_end w p_soil in
  let p_ecology : int = row_end w p_topography in
  let p_distances : int = row_end w p_ecology in
  let p_final : int = row_end w p_distances in
  let p_choices : int = row_end w p_final in
  let p_sites : int = choices_end w p_choices in
  { p_measured; p_codes; p_roads; p_streams; p_years; p_areas; p_small; p_profile; p_climate; p_topsoil; p_subsoil; p_rooting; p_soil;
    p_topography; p_ecology; p_distances; p_final; p_choices; p_sites; p_end = sites_end w p_sites }

(* The words are those of an input, with none left over. *)
let[@def] readable (w : words @ immutable total) = (places w).p_end = Iarray.length w

let[@def] weights_are (w : words @ immutable total) (p : places) (g : weights) =
  row_is w p.p_climate g.climate && row_is w p.p_topsoil g.topsoil && row_is w p.p_subsoil g.subsoil
  && row_is w p.p_rooting g.rooting && row_is w p.p_soil g.soil && row_is w p.p_topography g.topography
  && row_is w p.p_ecology g.ecology && row_is w p.p_distances g.distances && row_is w p.p_final g.final

let[@def] input_is (w : words @ immutable total) (i : input) =
  let p : places = places w in
  rows_are w 0 i.inside && maps_are w p.p_measured i.measured && maps_are w p.p_codes i.codes
  && rows_are w p.p_roads i.roads && rows_are w p.p_streams i.streams && maps_are w p.p_years i.years
  && row_is w p.p_areas i.areas && row_is w p.p_small i.small_areas && profile_is w p.p_profile i.profile
  && weights_are w p i.weights && choices_are w p.p_choices i.choices && sites_are w p.p_sites i.sites
