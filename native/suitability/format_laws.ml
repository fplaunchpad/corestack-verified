(* The format has one reading: words spell at most one input.

   So the format leaves nothing of an input out. A field, a mark or a kind of range that
   [Format] did not look at could have two values for the same words. *)
open Values
open Spec
open Spelled
open Format

(* {1 Each kind of thing} *)

let (rows @ total) (w : words) (k : int) (a : grid) (b : grid) : {u : unit | not (rows_are w k a && rows_are w k b) || a === b} =
  rows_are_def w k a; rows_are_def w k b; list_same (row_is w) (row_end w) (fun k u v -> row_same w k u v) w k a b
let (maps @ total) (w : words) (k : int) (a : grid iarray) (b : grid iarray) : {u : unit | not (maps_are w k a && maps_are w k b) || a === b} =
  maps_are_def w k a; maps_are_def w k b; list_same (rows_are w) (rows_end w) (fun k u v -> rows w k u v) w k a b
let (test @ total) (w : words) (k : int) (a : test) (b : test) : {u : unit | not (test_is w k a && test_is w k b) || a === b} =
  test_is_def w k a; test_is_def w k b
let (table @ total) (w : words) (k : int) (a : table) (b : table) : {u : unit | not (table_is w k a && table_is w k b) || a === b} =
  table_is_def w k a; table_is_def w k b; list_same (test_is w) (test_end w) (fun k u v -> test w k u v) w k a.tests b.tests
let (tables @ total) (w : words) (k : int) (a : table iarray) (b : table iarray) :
    {u : unit | not (tables_are w k a && tables_are w k b) || a === b} =
  tables_are_def w k a; tables_are_def w k b; list_same (table_is w) (table_end w) (fun k u v -> table w k u v) w k a b
let (line @ total) (w : words) (k : int) (a : line) (b : line) : {u : unit | not (line_is w k a && line_is w k b) || a === b} =
  line_is_def w k a; line_is_def w k b
let (lines @ total) (w : words) (k : int) (a : line iarray) (b : line iarray) : {u : unit | not (lines_are w k a && lines_are w k b) || a === b} =
  lines_are_def w k a; lines_are_def w k b; list_same (line_is w) (line_end w) (fun k u v -> line w k u v) w k a b
let (code_tables @ total) (w : words) (k : int) (a : line iarray iarray) (b : line iarray iarray) :
    {u : unit | not (code_tables_are w k a && code_tables_are w k b) || a === b} =
  code_tables_are_def w k a; code_tables_are_def w k b; list_same (lines_are w) (lines_end w) (fun k u v -> lines w k u v) w k a b
let (range @ total) (w : words) (k : int) (a : range) (b : range) : {u : unit | not (range_is w k a && range_is w k b) || a === b} =
  range_is_def w k a; range_is_def w k b
let (ranges @ total) (w : words) (k : int) (a : range iarray) (b : range iarray) :
    {u : unit | not (ranges_are w k a && ranges_are w k b) || a === b} =
  ranges_are_def w k a; ranges_are_def w k b; list_same (range_is w) (range_end w) (fun k u v -> range w k u v) w k a b
let (wishes @ total) (w : words) (k : int) (a : range iarray iarray) (b : range iarray iarray) :
    {u : unit | not (wishes_are w k a && wishes_are w k b) || a === b} =
  wishes_are_def w k a; wishes_are_def w k b; list_same (ranges_are w) (ranges_end w) (fun k u v -> ranges w k u v) w k a b

let (profile @ total) (w : words) (k : int) (a : profile) (b : profile) : {u : unit | not (profile_is w k a && profile_is w k b) || a === b} =
  profile_is_def w k a; profile_is_def w k b;
  match a, b with
  | Default c, Default d -> tables w (k + 1) c.tables d.tables; code_tables w (tables_end w (k + 1)) c.lines d.lines
  | Own c, Own d -> wishes w (k + 1) c.ranges d.ranges; rows w (wishes_end w (k + 1)) c.wanted d.wanted
  | Default _, Own _ -> () | Own _, Default _ -> ()

let (choices @ total) (w : words) (k : int) (a : choices) (b : choices) : {u : unit | not (choices_are w k a && choices_are w k b) || a === b} =
  choices_are_def w k a; choices_are_def w k b;
  stand_in_word_def a.missing; stand_in_word_def b.missing; stand_in_word_def a.unknown; stand_in_word_def b.unknown;
  tie_word_def a.tie; tie_word_def b.tie; total_word_def a.total; total_word_def b.total;
  scale_word_def a.scale; scale_word_def b.scale; other_word_def a.other; other_word_def b.other

let (site @ total) (w : words) (k : int) (a : site) (b : site) : {u : unit | not (site_is w k a && site_is w k b) || a === b} =
  site_is_def w k a; site_is_def w k b; rows w k a.pixels b.pixels
let (sites @ total) (w : words) (k : int) (a : site iarray) (b : site iarray) : {u : unit | not (sites_are w k a && sites_are w k b) || a === b} =
  sites_are_def w k a; sites_are_def w k b; list_same (site_is w) (site_end w) (fun k u v -> site w k u v) w k a b

let (weights @ total) (w : words) (p : places) (a : weights) (b : weights) : {u : unit | not (weights_are w p a && weights_are w p b) || a === b} =
  weights_are_def w p a; weights_are_def w p b;
  row_same w p.p_climate a.climate b.climate; row_same w p.p_topsoil a.topsoil b.topsoil; row_same w p.p_subsoil a.subsoil b.subsoil;
  row_same w p.p_rooting a.rooting b.rooting; row_same w p.p_soil a.soil b.soil; row_same w p.p_topography a.topography b.topography;
  row_same w p.p_ecology a.ecology b.ecology; row_same w p.p_distances a.distances b.distances; row_same w p.p_final a.final b.final

(* {1 The input} *)

let (one_input @ total) (w : words) (a : {a : input | input_is w a}) (b : {b : input | input_is w b}) : {u : unit | a === b} =
  let p = places w in
  input_is_def w a; input_is_def w b;
  rows w 0 a.inside b.inside; maps w p.p_measured a.measured b.measured; maps w p.p_codes a.codes b.codes;
  rows w p.p_roads a.roads b.roads; rows w p.p_streams a.streams b.streams; maps w p.p_years a.years b.years;
  row_same w p.p_areas a.areas b.areas; row_same w p.p_small a.small_areas b.small_areas; profile w p.p_profile a.profile b.profile;
  weights w p a.weights b.weights; choices w p.p_choices a.choices b.choices; sites w p.p_sites a.sites b.sites

(* {1 The order}  Each field begins where the one before it ends. The names of the places in
   [Format.places] play no part here. *)

let (order @ total) (w : words) (i : {i : input | input_is w i}) :
    {u : unit | let a = rows_end w 0 in let b = maps_end w a in let c = maps_end w b in let d = rows_end w c in let e = rows_end w d in
      let f = maps_end w e in let g = row_end w f in let h = row_end w g in
      rows_are w 0 i.inside && maps_are w a i.measured && maps_are w b i.codes && rows_are w c i.roads && rows_are w d i.streams
      && maps_are w e i.years && row_is w f i.areas && row_is w g i.small_areas && profile_is w h i.profile} =
  input_is_def w i; places_def w

(* The nine groups of weights, the choices and the sites, after a profile that ends at [k]. *)
let (order_after @ total) (w : words) (i : {i : input | input_is w i}) (k : {k : int | k = (places w).p_climate}) :
    {u : unit | let b = row_end w k in let c = row_end w b in let d = row_end w c in let e = row_end w d in let f = row_end w e in
      let g = row_end w f in let h = row_end w g in let j = row_end w h in let l = row_end w j in
      row_is w k i.weights.climate && row_is w b i.weights.topsoil && row_is w c i.weights.subsoil && row_is w d i.weights.rooting
      && row_is w e i.weights.soil && row_is w f i.weights.topography && row_is w g i.weights.ecology && row_is w h i.weights.distances
      && row_is w j i.weights.final && choices_are w l i.choices && sites_are w (choices_end w l) i.sites} =
  input_is_def w i; places_def w; weights_are_def w (places w) i.weights

(* The six choices from their words. *)
let (choices_named @ total) (w : words) (k : {k : int | 0 <= choices_end w k}) (c : {c : choices | choices_are w k c}) :
    {u : unit |
      c.missing === (if item w k = 0 then Best else if item w k = 1 then Worst else No_label)
      && c.unknown === (if item w (k + 1) = 0 then Best else if item w (k + 1) = 1 then Worst else No_label)
      && c.tie === (if item w (k + 2) = 0 then Lowest else if item w (k + 2) = 1 then Latest else No_class)
      && c.total === (if item w (k + 3) = 0 then Accept else Refuse)
      && c.scale === (if item w (k + 4) = 0 then Five else if item w (k + 4) = 1 then Two else Wanted)
      && c.other === (if item w (k + 5) = 0 then Leave else Count)} =
  choices_are_def w k c; choices_end_def w k; stand_in_word_def c.missing; stand_in_word_def c.unknown; tie_word_def c.tie;
  total_word_def c.total; scale_word_def c.scale; other_word_def c.other

(* The last two numbers of a site are its mean aridity and then its mean aspect. *)
let (site_named @ total) (w : words) (k : int) (s : {s : site | site_is w k s && 0 <= site_end w k}) :
    {u : unit | item w (site_end w k - 2) = s.mean_aridity && item w (site_end w k - 1) = s.mean_aspect} =
  site_is_def w k s; site_end_def w k; next_def w (rows_end w k) 2

(* {1 The limit of a list}  A map with more than 1,000,000 rows is none, and one with fewer is
   read to the end of its rows. *)

let (most_rows @ total) (w : words) (k : {k : int | there w k && 0 <= item w k && item w k < Iarray.length w - k}) :
    {u : unit | rows_end w k = (if 1_000_000 < item w k then -1 else things_end (row_end w) (item w k) (k + 1))} =
  rows_end_def w k;
  if 1_000_000 < item w k then too_long most (row_end w) w k else not_too_long most (row_end w) w k
