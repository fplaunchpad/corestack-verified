(* How many words an input takes, and that the reader refuses no file that spells an input.

   [Format] says where a thing ends by looking at the words. Here the length comes from the
   thing itself, as in [Spelled]. *)
open Values
open Spec
open Spelled
open Format

(* {1 Sizes} *)

let[@def] rows_size (g : grid) = list_size most row_size g
let[@def] maps_size (g : grid iarray) = list_size most rows_size g
let[@def] test_size (_ : test) = 3
let[@def] table_size (t : table) = plus (list_size most test_size t.tests) 1
let[@def] tables_size (t : table iarray) = list_size most table_size t
let[@def] line_size (_ : line) = 2
let[@def] lines_size (t : line iarray) = list_size most line_size t
let[@def] code_tables_size (t : line iarray iarray) = list_size most lines_size t
let[@def] range_size (r : range) = match r with From_to _ -> 3 | Below _ -> 2 | Above _ -> 2
let[@def] ranges_size (r : range iarray) = list_size most range_size r
let[@def] wishes_size (r : range iarray iarray) = list_size most ranges_size r
let[@def] profile_size (p : profile) =
  match p with
  | Default d -> plus 1 (plus (tables_size d.tables) (code_tables_size d.lines))
  | Own o -> plus 1 (plus (wishes_size o.ranges) (rows_size o.wanted))
let[@def] site_size (s : site) = plus (rows_size s.pixels) 2
let[@def] sites_size (s : site iarray) = list_size most site_size s

let[@def] weights_size (g : weights) =
  plus (row_size g.climate) (plus (row_size g.topsoil) (plus (row_size g.subsoil) (plus (row_size g.rooting) (plus (row_size g.soil)
    (plus (row_size g.topography) (plus (row_size g.ecology) (plus (row_size g.distances) (row_size g.final))))))))

let[@def] input_size (i : input) =
  plus (rows_size i.inside) (plus (maps_size i.measured) (plus (maps_size i.codes) (plus (rows_size i.roads) (plus (rows_size i.streams)
    (plus (maps_size i.years) (plus (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile)
      (plus (weights_size i.weights) (plus 6 (sites_size i.sites)))))))))))

(* {1 Laws} *)

let (row_some @ total) (v : int iarray) : {u : unit | row_size v = -1 || 1 <= row_size v} = let w : words = [: :] in row_ends w 0 v
let (rows @ total) (w : words) (k : int) (v : grid) :
    {u : unit | (not (rows_are w k v && fits w k (rows_size v)) || rows_end w k = k + rows_size v) && (rows_size v = -1 || 1 <= rows_size v)} =
  rows_size_def v; rows_are_def w k v; rows_end_def w k;
  list_ends most (row_is w) (row_end w) row_size (fun v -> row_some v) w (fun k v -> row_ends w k v) k v
let (rows_some @ total) (v : grid) : {u : unit | rows_size v = -1 || 1 <= rows_size v} = let w : words = [: :] in rows w 0 v
let (maps @ total) (w : words) (k : int) (v : grid iarray) :
    {u : unit | (not (maps_are w k v && fits w k (maps_size v)) || maps_end w k = k + maps_size v) && (maps_size v = -1 || 1 <= maps_size v)} =
  maps_size_def v; maps_are_def w k v; maps_end_def w k;
  list_ends most (rows_are w) (rows_end w) rows_size (fun v -> rows_some v) w (fun k v -> rows w k v) k v
let (maps_some @ total) (v : grid iarray) : {u : unit | maps_size v = -1 || 1 <= maps_size v} = let w : words = [: :] in maps w 0 v
let (test_some @ total) (v : test) : {u : unit | test_size v = -1 || 1 <= test_size v} = test_size_def v
let (test @ total) (w : words) (k : int) (v : test) : {u : unit | not (test_is w k v && fits w k (test_size v)) || test_end w k = k + test_size v} =
  test_size_def v; test_end_def w k; next_def w k 3
let (table @ total) (w : words) (k : int) (v : table) :
    {u : unit | (not (table_is w k v && fits w k (table_size v)) || table_end w k = k + table_size v) && (table_size v = -1 || 1 <= table_size v)} =
  table_size_def v; table_is_def w k v; table_end_def w k; plus_def (list_size most test_size v.tests) 1;
  list_ends most (test_is w) (test_end w) test_size (fun v -> test_some v) w (fun k v -> test w k v) k v.tests;
  next_def w (list_end most (test_end w) w k) 1
let (table_some @ total) (v : table) : {u : unit | table_size v = -1 || 1 <= table_size v} = let w : words = [: :] in table w 0 v
let (tables @ total) (w : words) (k : int) (v : table iarray) :
    {u : unit | (not (tables_are w k v && fits w k (tables_size v)) || tables_end w k = k + tables_size v) && (tables_size v = -1 || 1 <= tables_size v)} =
  tables_size_def v; tables_are_def w k v; tables_end_def w k;
  list_ends most (table_is w) (table_end w) table_size (fun v -> table_some v) w (fun k v -> table w k v) k v
let (tables_some @ total) (v : table iarray) : {u : unit | tables_size v = -1 || 1 <= tables_size v} = let w : words = [: :] in tables w 0 v
let (line_some @ total) (v : line) : {u : unit | line_size v = -1 || 1 <= line_size v} = line_size_def v
let (line @ total) (w : words) (k : int) (v : line) : {u : unit | not (line_is w k v && fits w k (line_size v)) || line_end w k = k + line_size v} =
  line_size_def v; line_end_def w k; next_def w k 2
let (lines @ total) (w : words) (k : int) (v : line iarray) :
    {u : unit | (not (lines_are w k v && fits w k (lines_size v)) || lines_end w k = k + lines_size v) && (lines_size v = -1 || 1 <= lines_size v)} =
  lines_size_def v; lines_are_def w k v; lines_end_def w k;
  list_ends most (line_is w) (line_end w) line_size (fun v -> line_some v) w (fun k v -> line w k v) k v
let (lines_some @ total) (v : line iarray) : {u : unit | lines_size v = -1 || 1 <= lines_size v} = let w : words = [: :] in lines w 0 v
let (code_tables @ total) (w : words) (k : int) (v : line iarray iarray) :
    {u : unit | (not (code_tables_are w k v && fits w k (code_tables_size v)) || code_tables_end w k = k + code_tables_size v) && (code_tables_size v = -1 || 1 <= code_tables_size v)} =
  code_tables_size_def v; code_tables_are_def w k v; code_tables_end_def w k;
  list_ends most (lines_are w) (lines_end w) lines_size (fun v -> lines_some v) w (fun k v -> lines w k v) k v
let (code_tables_some @ total) (v : line iarray iarray) : {u : unit | code_tables_size v = -1 || 1 <= code_tables_size v} = let w : words = [: :] in code_tables w 0 v
let (range_some @ total) (v : range) : {u : unit | range_size v = -1 || 1 <= range_size v} = range_size_def v
let (range @ total) (w : words) (k : int) (v : range) : {u : unit | not (range_is w k v && fits w k (range_size v)) || range_end w k = k + range_size v} =
  range_size_def v; range_is_def w k v; range_end_def w k; next_def w k 3; next_def w k 2
let (ranges @ total) (w : words) (k : int) (v : range iarray) :
    {u : unit | (not (ranges_are w k v && fits w k (ranges_size v)) || ranges_end w k = k + ranges_size v) && (ranges_size v = -1 || 1 <= ranges_size v)} =
  ranges_size_def v; ranges_are_def w k v; ranges_end_def w k;
  list_ends most (range_is w) (range_end w) range_size (fun v -> range_some v) w (fun k v -> range w k v) k v
let (ranges_some @ total) (v : range iarray) : {u : unit | ranges_size v = -1 || 1 <= ranges_size v} = let w : words = [: :] in ranges w 0 v
let (wishes @ total) (w : words) (k : int) (v : range iarray iarray) :
    {u : unit | (not (wishes_are w k v && fits w k (wishes_size v)) || wishes_end w k = k + wishes_size v) && (wishes_size v = -1 || 1 <= wishes_size v)} =
  wishes_size_def v; wishes_are_def w k v; wishes_end_def w k;
  list_ends most (ranges_are w) (ranges_end w) ranges_size (fun v -> ranges_some v) w (fun k v -> ranges w k v) k v
let (wishes_some @ total) (v : range iarray iarray) : {u : unit | wishes_size v = -1 || 1 <= wishes_size v} = let w : words = [: :] in wishes w 0 v
let (site @ total) (w : words) (k : int) (v : site) :
    {u : unit | (not (site_is w k v && fits w k (site_size v)) || site_end w k = k + site_size v) && (site_size v = -1 || 1 <= site_size v)} =
  site_size_def v; site_is_def w k v; site_end_def w k; plus_def (rows_size v.pixels) 2; rows w k v.pixels; next_def w (rows_end w k) 2
let (site_some @ total) (v : site) : {u : unit | site_size v = -1 || 1 <= site_size v} = let w : words = [: :] in site w 0 v
let (sites @ total) (w : words) (k : int) (v : site iarray) :
    {u : unit | (not (sites_are w k v && fits w k (sites_size v)) || sites_end w k = k + sites_size v) && (sites_size v = -1 || 1 <= sites_size v)} =
  sites_size_def v; sites_are_def w k v; sites_end_def w k;
  list_ends most (site_is w) (site_end w) site_size (fun v -> site_some v) w (fun k v -> site w k v) k v
let (sites_some @ total) (v : site iarray) : {u : unit | sites_size v = -1 || 1 <= sites_size v} = let w : words = [: :] in sites w 0 v

let (profile @ total) (w : words) (k : int) (v : profile) :
    {u : unit | not (profile_is w k v && fits w k (profile_size v)) || profile_end w k = k + profile_size v} =
  profile_size_def v; profile_is_def w k v; profile_end_def w k;
  match v with
  | Default d -> plus_def (tables_size d.tables) (code_tables_size d.lines); plus_def 1 (plus (tables_size d.tables) (code_tables_size d.lines));
    tables w (k + 1) d.tables; code_tables w (tables_end w (k + 1)) d.lines
  | Own o -> plus_def (wishes_size o.ranges) (rows_size o.wanted); plus_def 1 (plus (wishes_size o.ranges) (rows_size o.wanted));
    wishes w (k + 1) o.ranges; rows w (wishes_end w (k + 1)) o.wanted

let (choices @ total) (w : words) (k : int) (c : choices) :
    {u : unit | not (choices_are w k c && fits w k 6) || choices_end w k = k + 6} =
  choices_are_def w k c; choices_end_def w k; next_def w k 6; stand_in_word_def c.missing; stand_in_word_def c.unknown;
  tie_word_def c.tie; total_word_def c.total; scale_word_def c.scale; other_word_def c.other

(* When the words spell [i] and are as many as [i] takes, the reader accepts them. *)
let (accepted @ total) (w : words) (i : {i : input | input_is w i && input_size i = Iarray.length w}) : {u : unit | readable w} =
  let p = places w in
  readable_def w; input_is_def w i; places_def w; input_size_def i; weights_are_def w p i.weights; weights_size_def i.weights;
  let g = i.weights in
  plus_def (row_size g.distances) (row_size g.final);
  plus_def (row_size g.ecology) (plus (row_size g.distances) (row_size g.final));
  plus_def (row_size g.topography) (plus (row_size g.ecology) (plus (row_size g.distances) (row_size g.final)));
  plus_def (row_size g.soil) (plus (row_size g.topography) (plus (row_size g.ecology) (plus (row_size g.distances) (row_size g.final))));
  plus_def (row_size g.rooting) (plus (row_size g.soil) (plus (row_size g.topography) (plus (row_size g.ecology) (plus (row_size g.distances) (row_size g.final)))));
  plus_def (row_size g.subsoil) (plus (row_size g.rooting) (plus (row_size g.soil) (plus (row_size g.topography) (plus (row_size g.ecology) (plus (row_size g.distances) (row_size g.final))))));
  plus_def (row_size g.topsoil) (plus (row_size g.subsoil) (plus (row_size g.rooting) (plus (row_size g.soil) (plus (row_size g.topography) (plus (row_size g.ecology) (plus (row_size g.distances) (row_size g.final)))))));
  plus_def (row_size g.climate) (plus (row_size g.topsoil) (plus (row_size g.subsoil) (plus (row_size g.rooting) (plus (row_size g.soil) (plus (row_size g.topography) (plus (row_size g.ecology) (plus (row_size g.distances) (row_size g.final))))))));
  plus_def (6) (sites_size i.sites);
  plus_def (weights_size g) (plus (6) (sites_size i.sites));
  plus_def (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites)));
  plus_def (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites))));
  plus_def (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites)))));
  plus_def (maps_size i.years) (plus (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites))))));
  plus_def (rows_size i.streams) (plus (maps_size i.years) (plus (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites)))))));
  plus_def (rows_size i.roads) (plus (rows_size i.streams) (plus (maps_size i.years) (plus (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites))))))));
  plus_def (maps_size i.codes) (plus (rows_size i.roads) (plus (rows_size i.streams) (plus (maps_size i.years) (plus (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites)))))))));
  plus_def (maps_size i.measured) (plus (maps_size i.codes) (plus (rows_size i.roads) (plus (rows_size i.streams) (plus (maps_size i.years) (plus (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites))))))))));
  plus_def (rows_size i.inside) (plus (maps_size i.measured) (plus (maps_size i.codes) (plus (rows_size i.roads) (plus (rows_size i.streams) (plus (maps_size i.years) (plus (row_size i.areas) (plus (row_size i.small_areas) (plus (profile_size i.profile) (plus (weights_size g) (plus (6) (sites_size i.sites)))))))))));
  rows w 0 i.inside; maps w p.p_measured i.measured; maps w p.p_codes i.codes; rows w p.p_roads i.roads; rows w p.p_streams i.streams;
  maps w p.p_years i.years; row_ends w p.p_areas i.areas; row_ends w p.p_small i.small_areas; profile w p.p_profile i.profile;
  row_ends w p.p_climate g.climate;
  row_ends w p.p_topsoil g.topsoil;
  row_ends w p.p_subsoil g.subsoil;
  row_ends w p.p_rooting g.rooting;
  row_ends w p.p_soil g.soil;
  row_ends w p.p_topography g.topography;
  row_ends w p.p_ecology g.ecology;
  row_ends w p.p_distances g.distances;
  row_ends w p.p_final g.final;
  choices w p.p_choices i.choices; sites w p.p_sites i.sites
