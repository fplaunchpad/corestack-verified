(* From words to an input. It is total: words that are no input give [None]. *)
open Values
open Spec
open Format
open Borrow_iarray

(* {1 A list} *)

(* A thing that is changed before the [j]th leaves the later ones. *)
let rec (keeps @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (a : 'a iarray) @ immutable total -> (j : {j : int | 0 <= j}) -> (k : {k : int | things_are is one a j k}) ->
    (i : {i : int | i < j}) -> (v : 'a) @ immutable total -> {u : unit | things_are is one (Vox_iarray.updated a i v) j k} =
  fun is one a j k i v ->
  things_are_def is one a j k; things_are_def is one (Vox_iarray.updated a i v) j k; Vox_iarray.updated_length a i v;
  if j < Iarray.length a then begin Vox_iarray.updated_read a i v j; keeps is one a (j + 1) (one k) i v end else ()
[@@decreases let j : int = j in let n : int = Iarray.length a in if j < n then n - j else 0]

let (goes_on @ total) (one : (int -> int) @ total) (n : {n : int | 0 < n}) (k : {k : int | 0 <= things_end one n k}) :
    {u : unit | 0 <= k && 0 <= one k && things_end one (n - 1) (one k) = things_end one n k} =
  things_end_def one n k; things_end_def one (n - 1) (one k)

(* Reads the things from the [j]th on, the last of them first into the array. *)
let rec (things @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (read : ((k : {k : int | 0 <= k && 0 <= one k}) -> {v : 'a | is k v})) @ total -> (n : {n : int | 0 <= n}) ->
    (j : {j : int | 0 <= j && j <= n}) -> (k : {k : int | 0 <= things_end one (n - j) k}) ->
    (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n}) @ unique ->
    {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && things_are is one (Owned_array.contents r) j k} @ unique =
  fun is one read n j k a ->
  if j = n then begin
    ghost_ (let c = Owned_array.contents (borrow_ a) in things_are_def is one c j k); a
  end else begin
    ghost_ (goes_on one (n - j) k);
    let v = read k in
    let r = things is one read n (j + 1) (one k) a in
    let before = ghost_ (Owned_array.contents (borrow_ r)) in
    ghost_ (keeps is one before (j + 1) (one k) j v; Vox_iarray.updated_read before j v j; Vox_iarray.updated_length before j v;
            things_are_def is one (Vox_iarray.updated before j v) j k);
    Owned_array.set r j v
  end
[@@decreases let j : int = j in let n : int = n in n - j]

(* [pool] gives the array. *)
let (list_ @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (read : ((k : {k : int | 0 <= k && 0 <= one k}) -> {v : 'a | is k v})) @ total -> (w : words) ->
    (pool : {p : 'a iarray | Iarray.length w <= Iarray.length p || 1_000_000 <= Iarray.length p}) @ immutable total ->
    (k : {k : int | 0 <= list_end one w k}) -> {a : 'a iarray | list_is is one w k a} =
  fun is one read w pool k ->
  ghost_ (list_end_def one w k);
  let n = get w k in
  let t = Vox_iarray.sub pool 0 n in
  let a = Owned_array.into_iarray (things is one read n 0 (k + 1) (Owned_array.of_iarray t)) in
  ghost_ (list_is_def is one w k a);
  a

(* {1 Each kind of thing} *)

let rec (piece @ total) (w : words) (k : {k : int | 0 <= k}) (n : {n : int | 0 <= n && k + n <= Iarray.length w && k + n >= 0})
    (j : {j : int | 0 <= j && j <= n}) :
    {u : unit | Iarray.length (Vox_iarray.slice w k (k + n)) = n && Fill.every (word_is w k) (Vox_iarray.slice w k (k + n)) j n} =
  let r = Vox_iarray.slice w k (k + n) in
  Vox_iarray.slice_length w k (k + n); Fill.every_def (word_is w k) r j n;
  if j < n then begin
    let v = Iarray.Refined.get r j in
    Vox_iarray.slice_read w k (k + n) j; Vox_iarray.at_get r j; Vox_iarray.at_get w (k + j); item_def w (k + j);
    word_is_def w k j v; piece w k n (j + 1)
  end else ()
[@@decreases let j : int = j in let n : int = n in n - j]

let (row @ total) (w : words) (k : {k : int | 0 <= k && 0 <= row_end w k}) : {r : int iarray | row_is w k r} =
  ghost_ (row_end_def w k; next_def w (k + 1) (item w k));
  let n = get w k in
  let r = Vox_iarray.slice w (k + 1) (k + 1 + n) in
  ghost_ (piece w (k + 1) n 0; row_is_def w k r);
  r

(* Arrays of every kind to start a list from. *)
type pools = {
  rows : int iarray iarray; maps : grid iarray; tests : test iarray; tables : table iarray; lines : line iarray;
  code_tables : line iarray iarray; ranges : range iarray; wishes : range iarray iarray; sites : site iarray }

let[@def transparent] wide_enough (n : int) (size : int) = n <= size || 1_000_000 <= size

let[@def] deep_enough (w : words) (p : pools) =
  let n : int = Iarray.length w in
  wide_enough n (Iarray.length p.rows) && wide_enough n (Iarray.length p.maps) && wide_enough n (Iarray.length p.tests)
  && wide_enough n (Iarray.length p.tables) && wide_enough n (Iarray.length p.lines) && wide_enough n (Iarray.length p.code_tables)
  && wide_enough n (Iarray.length p.ranges) && wide_enough n (Iarray.length p.wishes) && wide_enough n (Iarray.length p.sites)

let (rows @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= rows_end w k}) : {g : grid | rows_are w k g} =
  ghost_ (deep_enough_def w p; rows_end_def w k);
  let g = list_ (row_is w) (row_end w) (fun k -> row w k) w p.rows k in ghost_ (rows_are_def w k g); g

let (maps @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= maps_end w k}) : {g : grid iarray | maps_are w k g} =
  ghost_ (deep_enough_def w p; maps_end_def w k);
  let g = list_ (rows_are w) (rows_end w) (fun k -> rows w p k) w p.maps k in ghost_ (maps_are_def w k g); g

let (test @ total) (w : words) (k : {k : int | 0 <= k && 0 <= test_end w k}) : {t : test | (test_is w) k t} =
  ghost_ (test_end_def w k; next_def w k 3);
  let t = { limit = get w k; included = (get w (k + 1) = 1); label = get w (k + 2) } in ghost_ (test_is_def w k t); t

let (table @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= k && 0 <= table_end w k}) : {t : table | (table_is w) k t} =
  let e = list_end (test_end w) w k in
  ghost_ (deep_enough_def w p; table_end_def w k; next_def w e 1);
  let tests = list_ (test_is w) (test_end w) (fun k -> test w k) w p.tests k in
  let t = { tests; otherwise = get w e } in ghost_ (table_is_def w k t); t

let (tables @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= tables_end w k}) : {t : table iarray | tables_are w k t} =
  ghost_ (deep_enough_def w p; tables_end_def w k);
  let t = list_ (table_is w) (table_end w) (fun k -> table w p k) w p.tables k in ghost_ (tables_are_def w k t); t

let (line @ total) (w : words) (k : {k : int | 0 <= k && 0 <= line_end w k}) : {l : line | (line_is w) k l} =
  ghost_ (line_end_def w k; next_def w k 2);
  let l = { code = get w k; gives = get w (k + 1) } in ghost_ (line_is_def w k l); l

let (lines @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= lines_end w k}) : {t : line iarray | lines_are w k t} =
  ghost_ (deep_enough_def w p; lines_end_def w k);
  let t = list_ (line_is w) (line_end w) (fun k -> line w k) w p.lines k in ghost_ (lines_are_def w k t); t

let (code_tables @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= code_tables_end w k}) :
    {t : line iarray iarray | code_tables_are w k t} =
  ghost_ (deep_enough_def w p; code_tables_end_def w k);
  let t = list_ (lines_are w) (lines_end w) (fun k -> lines w p k) w p.code_tables k in ghost_ (code_tables_are_def w k t); t

let (range @ total) (w : words) (k : {k : int | 0 <= k && 0 <= range_end w k}) : {r : range | (range_is w) k r} =
  ghost_ (range_end_def w k; next_def w k 3; next_def w k 2);
  let kind = get w k in
  let r = if kind = 0 then From_to (get w (k + 1), get w (k + 2)) else if kind = 1 then Below (get w (k + 1)) else Above (get w (k + 1)) in
  ghost_ (range_is_def w k r); r

let (ranges @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= ranges_end w k}) : {r : range iarray | ranges_are w k r} =
  ghost_ (deep_enough_def w p; ranges_end_def w k);
  let r = list_ (range_is w) (range_end w) (fun k -> range w k) w p.ranges k in ghost_ (ranges_are_def w k r); r

let (wishes @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= wishes_end w k}) :
    {r : range iarray iarray | wishes_are w k r} =
  ghost_ (deep_enough_def w p; wishes_end_def w k);
  let r = list_ (ranges_are w) (ranges_end w) (fun k -> ranges w p k) w p.wishes k in ghost_ (wishes_are_def w k r); r

(* No list begins at a place before the first. *)
let (from_start @ total) (one : (int -> int) @ total) (w : words) (k : {k : int | 0 <= list_end one w k}) : {u : unit | 0 <= k} =
  list_end_def one w k

let (profile @ total) (w : words) (p : {p : pools | deep_enough w p}) (k : {k : int | 0 <= profile_end w k}) : {r : profile | profile_is w k r} =
  ghost_ (profile_end_def w k);
  let r =
    if get w k = 0 then begin
      let e = tables_end w (k + 1) in
      ghost_ (code_tables_end_def w e; from_start (lines_end w) w e);
      let tables = tables w p (k + 1) in Default { tables; lines = code_tables w p e }
    end else begin
      let e = wishes_end w (k + 1) in
      ghost_ (rows_end_def w e; from_start (row_end w) w e);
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
  let s = list_ (site_is w) (site_end w) (fun k -> site w p k) w p.sites k in ghost_ (sites_are_def w k s); s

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
  sites_end_def w p.p_sites; from_start (site_end w) w p.p_sites; choices_end_def w p.p_choices;
  row_end_def w p.p_final; row_end_def w p.p_distances; row_end_def w p.p_ecology; row_end_def w p.p_topography;
  row_end_def w p.p_soil; row_end_def w p.p_rooting; row_end_def w p.p_subsoil; row_end_def w p.p_topsoil; row_end_def w p.p_climate;
  profile_end_def w p.p_profile; row_end_def w p.p_small; row_end_def w p.p_areas;
  maps_end_def w p.p_years; from_start (rows_end w) w p.p_years; rows_end_def w p.p_streams; from_start (row_end w) w p.p_streams;
  rows_end_def w p.p_roads; from_start (row_end w) w p.p_roads; maps_end_def w p.p_codes; from_start (rows_end w) w p.p_codes;
  maps_end_def w p.p_measured; from_start (rows_end w) w p.p_measured

let (input @ total) (w : words) (pool : {p : pools | deep_enough w p}) :
    {o : input option | match o with Some i -> readable w && input_is w i | None -> not (readable w)} =
  ghost_ (readable_def w);
  let p = places w in
  if p.p_end <> Iarray.length w then None
  else begin
    ghost_ (all_there w p);
    let weights = { climate = row w p.p_climate; topsoil = row w p.p_topsoil; subsoil = row w p.p_subsoil; rooting = row w p.p_rooting;
      soil = row w p.p_soil; topography = row w p.p_topography; ecology = row w p.p_ecology; distances = row w p.p_distances;
      final = row w p.p_final } in
    ghost_ (weights_are_def w p weights);
    let i = { inside = rows w pool 0; measured = maps w pool p.p_measured; codes = maps w pool p.p_codes; roads = rows w pool p.p_roads;
      streams = rows w pool p.p_streams; years = maps w pool p.p_years; areas = row w p.p_areas; small_areas = row w p.p_small;
      profile = profile w pool p.p_profile; weights; choices = choices w p.p_choices; sites = sites w pool p.p_sites } in
    ghost_ (input_is_def w i);
    Some i
  end

(* The arrays for [input]. This is not total, as [Fill.blank] is not. *)
let make_pools (w : words) : {p : pools | deep_enough w p} =
  let n = Iarray.length w in
  let n = if n < 1_000_000 then n else 1_000_000 in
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
