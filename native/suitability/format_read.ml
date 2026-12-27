(* From words to an input. It is total: words that are no input give [None]. *)
open Values
open Spec
open Spelled
open Format

(* {1 Each kind of thing} *)

(* Arrays of every kind to start a list from. *)
type pools = {
  rows : int iarray iarray; maps : grid iarray; tests : test iarray; tables : table iarray; lines : line iarray;
  code_tables : line iarray iarray; ranges : range iarray; wishes : range iarray iarray; sites : site iarray }

let[@def transparent] wide_enough (n : int) (size : int) = n <= size || most <= size

let[@def] deep_enough (w : words) (p : pools) =
  let n : int = Iarray.length w in
  wide_enough n (Iarray.length p.rows) && wide_enough n (Iarray.length p.maps) && wide_enough n (Iarray.length p.tests)
  && wide_enough n (Iarray.length p.tables) && wide_enough n (Iarray.length p.lines) && wide_enough n (Iarray.length p.code_tables)
  && wide_enough n (Iarray.length p.ranges) && wide_enough n (Iarray.length p.wishes) && wide_enough n (Iarray.length p.sites)

let (rows @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= rows_end w k}) : {g : grid | rows_are w k g} =
  ghost_ (deep_enough_def w p; rows_end_def w k);
  let g = read_list most (row_is w) (row_end w) (fun k -> read_row w k) w p.rows k in ghost_ (rows_are_def w k g); g

let (maps @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= maps_end w k}) : {g : grid iarray | maps_are w k g} =
  ghost_ (deep_enough_def w p; maps_end_def w k);
  let g = read_list most (rows_are w) (rows_end w) (fun k -> rows w p k) w p.maps k in ghost_ (maps_are_def w k g); g

let (test @ total) (w : words) (k : {k : int | 0 <= k && 0 <= test_end w k}) : {t : test | (test_is w) k t} =
  ghost_ (test_end_def w k; next_def w k 3);
  let t = { limit = get w k; included = (get w (k + 1) = 1); label = get w (k + 2) } in ghost_ (test_is_def w k t); t

let (table @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= k && 0 <= table_end w k}) : {t : table | (table_is w) k t} =
  let e = list_end most (test_end w) w k in
  ghost_ (deep_enough_def w p; table_end_def w k; next_def w e 1);
  let tests = read_list most (test_is w) (test_end w) (fun k -> test w k) w p.tests k in
  let t = { tests; otherwise = get w e } in ghost_ (table_is_def w k t); t

let (tables @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= tables_end w k}) : {t : table iarray | tables_are w k t} =
  ghost_ (deep_enough_def w p; tables_end_def w k);
  let t = read_list most (table_is w) (table_end w) (fun k -> table w p k) w p.tables k in ghost_ (tables_are_def w k t); t

let (line @ total) (w : words) (k : {k : int | 0 <= k && 0 <= line_end w k}) : {l : line | (line_is w) k l} =
  ghost_ (line_end_def w k; next_def w k 2);
  let l = { code = get w k; gives = get w (k + 1) } in ghost_ (line_is_def w k l); l

let (lines @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= lines_end w k}) : {t : line iarray | lines_are w k t} =
  ghost_ (deep_enough_def w p; lines_end_def w k);
  let t = read_list most (line_is w) (line_end w) (fun k -> line w k) w p.lines k in ghost_ (lines_are_def w k t); t

let (code_tables @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= code_tables_end w k}) :
    {t : line iarray iarray | code_tables_are w k t} =
  ghost_ (deep_enough_def w p; code_tables_end_def w k);
  let t = read_list most (lines_are w) (lines_end w) (fun k -> lines w p k) w p.code_tables k in ghost_ (code_tables_are_def w k t); t

let (range @ total) (w : words) (k : {k : int | 0 <= k && 0 <= range_end w k}) : {r : range | (range_is w) k r} =
  ghost_ (range_end_def w k; next_def w k 3; next_def w k 2);
  let kind = get w k in
  let r = if kind = 0 then From_to (get w (k + 1), get w (k + 2)) else if kind = 1 then Below (get w (k + 1)) else Above (get w (k + 1)) in
  ghost_ (range_is_def w k r); r

let (ranges @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= ranges_end w k}) : {r : range iarray | ranges_are w k r} =
  ghost_ (deep_enough_def w p; ranges_end_def w k);
  let r = read_list most (range_is w) (range_end w) (fun k -> range w k) w p.ranges k in ghost_ (ranges_are_def w k r); r

let (wishes @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= wishes_end w k}) :
    {r : range iarray iarray | wishes_are w k r} =
  ghost_ (deep_enough_def w p; wishes_end_def w k);
  let r = read_list most (ranges_are w) (ranges_end w) (fun k -> ranges w p k) w p.wishes k in ghost_ (wishes_are_def w k r); r

let (profile @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= profile_end w k}) : {r : profile | profile_is w k r} =
  ghost_ (profile_end_def w k);
  let r =
    if get w k = 0 then begin
      let e = tables_end w (k + 1) in
      ghost_ (code_tables_end_def w e; from_start most (lines_end w) w e);
      let tables = tables w p (k + 1) in Default { tables; lines = code_tables w p e }
    end else begin
      let e = wishes_end w (k + 1) in
      ghost_ (rows_end_def w e; from_start most (row_end w) w e);
      let ranges = wishes w p (k + 1) in Own { ranges; wanted = rows w p e }
    end in
  ghost_ (profile_is_def w k r); r

let (choices @ total) (w : words) (k : {k : int | 0 <= choices_end w k}) : {c : choices | choices_are w k c} =
  ghost_ (choices_end_def w k; next_def w k 6);
  let (stand_in @ total) (n : {n : int | 0 <= n && n <= 2}) : {s : stand_in | stand_in_word s = n} =
    ghost_ (stand_in_word_def Best; stand_in_word_def Worst; stand_in_word_def No_label);
    if n = 0 then Best else if n = 1 then Worst else No_label in
  let tie = (let n = get w (k + 2) in if n = 0 then Lowest else if n = 1 then Latest else No_class) in
  let total = if get w (k + 3) = 0 then Accept else Refuse in
  let scale = (let n = get w (k + 4) in if n = 0 then Five else if n = 1 then Two else Wanted) in
  let other = if get w (k + 5) = 0 then Leave else Count in
  let c = { missing = stand_in (get w k); unknown = stand_in (get w (k + 1)); tie; total; scale; other } in
  ghost_ (tie_word_def tie; total_word_def total; scale_word_def scale; other_word_def other; choices_are_def w k c);
  c

let (site @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= k && 0 <= site_end w k}) : {s : site | (site_is w) k s} =
  let e = rows_end w k in
  ghost_ (site_end_def w k; next_def w e 2);
  let s = { pixels = rows w p k; mean_aridity = get w e; mean_aspect = get w (e + 1) } in ghost_ (site_is_def w k s); s

let (sites @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= sites_end w k}) : {s : site iarray | sites_are w k s} =
  ghost_ (deep_enough_def w p; sites_end_def w k);
  let s = read_list most (site_is w) (site_end w) (fun k -> site w p k) w p.sites k in ghost_ (sites_are_def w k s); s

(* {1 The input} *)

(* When the last field ends, every field begins and ends. *)
let (all_there @ total) (w : words) (p : {p : places | p === places w && 0 <= p.p_end}) :
    {u : unit | 0 <= rows_end w 0 && 0 <= maps_end w p.p_measured && 0 <= maps_end w p.p_codes && 0 <= rows_end w p.p_roads
      && 0 <= rows_end w p.p_streams && 0 <= maps_end w p.p_years && 0 <= p.p_areas && 0 <= row_end w p.p_areas
      && 0 <= p.p_small && 0 <= row_end w p.p_small && 0 <= profile_end w p.p_profile
      && 0 <= p.p_climate && 0 <= row_end w p.p_climate && 0 <= p.p_topsoil && 0 <= row_end w p.p_topsoil
      && 0 <= p.p_subsoil && 0 <= row_end w p.p_subsoil && 0 <= p.p_rooting && 0 <= row_end w p.p_rooting
      && 0 <= p.p_soil && 0 <= row_end w p.p_soil && 0 <= p.p_topography && 0 <= row_end w p.p_topography
      && 0 <= p.p_ecology && 0 <= row_end w p.p_ecology && 0 <= p.p_distances && 0 <= row_end w p.p_distances
      && 0 <= p.p_final && 0 <= row_end w p.p_final && 0 <= choices_end w p.p_choices && 0 <= sites_end w p.p_sites} =
  places_def w;
  sites_end_def w p.p_sites; from_start most (site_end w) w p.p_sites; choices_end_def w p.p_choices;
  row_end_def w p.p_final; row_end_def w p.p_distances; row_end_def w p.p_ecology; row_end_def w p.p_topography;
  row_end_def w p.p_soil; row_end_def w p.p_rooting; row_end_def w p.p_subsoil; row_end_def w p.p_topsoil; row_end_def w p.p_climate;
  profile_end_def w p.p_profile; row_end_def w p.p_small; row_end_def w p.p_areas;
  maps_end_def w p.p_years; from_start most (rows_end w) w p.p_years; rows_end_def w p.p_streams; from_start most (row_end w) w p.p_streams;
  rows_end_def w p.p_roads; from_start most (row_end w) w p.p_roads; maps_end_def w p.p_codes; from_start most (rows_end w) w p.p_codes;
  maps_end_def w p.p_measured; from_start most (rows_end w) w p.p_measured

let (input @ total) (w : words) (pool : {p : pools | deep_enough w p}) :
    {o : input option | match o with Some i -> readable w && input_is w i | None -> not (readable w)} =
  ghost_ (readable_def w);
  let p = places w in
  if p.p_end <> Iarray.length w then None
  else begin
    ghost_ (all_there w p);
    let weights = { climate = read_row w p.p_climate; topsoil = read_row w p.p_topsoil; subsoil = read_row w p.p_subsoil; rooting = read_row w p.p_rooting;
      soil = read_row w p.p_soil; topography = read_row w p.p_topography; ecology = read_row w p.p_ecology; distances = read_row w p.p_distances;
      final = read_row w p.p_final } in
    ghost_ (weights_are_def w p weights);
    let i = { inside = rows w pool 0; measured = maps w pool p.p_measured; codes = maps w pool p.p_codes; roads = rows w pool p.p_roads;
      streams = rows w pool p.p_streams; years = maps w pool p.p_years; areas = read_row w p.p_areas; small_areas = read_row w p.p_small;
      profile = profile w pool p.p_profile; weights; choices = choices w p.p_choices; sites = sites w pool p.p_sites } in
    ghost_ (input_is_def w i);
    Some i
  end

(* The arrays for [input]. This is not total, as [Fill.blank] is not. *)
let make_pools (w : words) : {p : pools | deep_enough w p} =
  let n = Iarray.length w in
  let n = if n < most then n else most in
  let row : int iarray = [: :] in
  let rows = Fill.blank n row in
  let range = Below 0 in let ranges = Fill.blank n range in
  let line = { code = 0; gives = 0 } in let lines = Fill.blank n line in
  let test = { limit = 0; included = false; label = 0 } in let tests = Fill.blank n test in
  let grid : grid = [: :] in
  let empty : range iarray = [: :] in
  let p = { rows; maps = Fill.blank n grid; tests; tables = Fill.blank n { tests = [: :]; otherwise = 0 }; lines;
    code_tables = Fill.blank n ([: :] : line iarray); ranges; wishes = Fill.blank n empty;
    sites = Fill.blank n { pixels = grid; mean_aridity = 0; mean_aspect = 0 } } in
  ghost_ (deep_enough_def w p); p
