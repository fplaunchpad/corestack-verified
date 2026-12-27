(* The worked examples of the rule, section 11, run through the whole program. *)
open Spec

type ints = int iarray
let make n (f : int -> int) : ints = (Iarray.init : int -> local_ (int -> int) -> int iarray) n (fun i -> f i)
let grid w h (f : int -> int -> int) : grid =
  (Iarray.init : int -> local_ (int -> ints) -> ints iarray) h (fun y -> make w (fun x -> f x y))
let grids n (f : int -> grid) : grid iarray = (Iarray.init : int -> local_ (int -> grid) -> grid iarray) n (fun k -> f k)

(* A map of 12 by 6 pixels of 30 m, all alike. The pixel asked for is the first. A "yes" for
   roads, drainage lines and houses is one pixel, or none. *)
type pixel = {
  values : int list; soil : int list; cover : int * int * int;
  road : (int * int) option; stream : (int * int) option; house : (int * int) option;
  area : int; small : int }

let p = {
  values = [6_000_000; 240_000; 30_000_000; 20_000_000; 64_000; 8_600; 120_000; 15_400; 63_000; 3_800; 150_000; 15_200;
            8_500_000; 30_000; 1_800_000; 3_000];
  soil = [2; 5; 4; 1]; cover = (8, 8, 8);
  road = Some (4, 2); stream = Some (8, 3); house = Some (8, 1); area = 9_000_000; small = 1_000_000 }

let choices = { missing = Best; unknown = Best; tie = Lowest; total = Accept; scale = Five; other = Leave }
let w = 12 and h = 6

let mark o w h = grid w h (fun x y -> if o = Some (x, y) then 1 else 0)

let input ?(profile = Default.profile) ?(weights = Default.weights) ?(sites = [: :]) c p =
  let a, b, d = p.cover in
  let year k = grid (3 * w) (3 * h) (fun x y -> if p.house = Some (x, y) then 1 else List.nth [a; b; d] k) in
  { inside = grid w h (fun _ _ -> 1);
    measured = grids 16 (fun k -> grid w h (fun _ _ -> List.nth p.values k));
    codes = grids 4 (fun k -> grid w h (fun _ _ -> List.nth p.soil k));
    roads = mark p.road w h; streams = mark p.stream w h; years = grids 3 year;
    areas = make h (fun _ -> p.area); small_areas = make (3 * h) (fun _ -> p.small);
    profile; weights; choices = c; sites }

let failures = ref 0 and checks = ref 0
let check name got want =
  incr checks;
  if got <> want then begin
    incr failures;
    let show l = String.concat " " (List.map string_of_int l) in
    Printf.printf "%s: %s, and not %s\n" name (show got) (show want)
  end

let run i = Whole.run i (Whole.room i)
let first (i : input) : figures =
  let r = run i in
  if not r.accepted then nothing else Iarray.get (Iarray.get r.pixels 0) 0

let with_ k v p = { p with values = List.mapi (fun i x -> if i = k then v else x) p.values }
let with_soil k v p = { p with soil = List.mapi (fun i x -> if i = k then v else x) p.soil }
let figures ?profile ?weights ?(c = choices) p = first (input ?profile ?weights c p)
let final ?c p = let f = figures ?c p in [f.final_score; f.suits]

let () =
  let f = figures p in
  check "1 P" [f.state; f.land_class; f.climate_score; f.soil_score; f.topography_score; f.ecology_score; f.distances_score; f.final_score; f.suits]
    [4; 8; 30_000; 15_500; 10_000; 40_000; 33_300; 2_343_000; 2];
  check "1 P, a site" (final ~c:{ choices with scale = Two } p) [2_343_000; 1];
  let f = figures (with_ slope 50_000 p) in
  check "2 slope 5" [f.topography_score; f.final_score; f.suits] [14_000; 2_443_000; 2];
  check "2 slope 4.9999" (final (with_ slope 49_999 p)) [2_343_000; 2];
  check "3 rain 1000" (final (with_ rain 10_000_000 p)) [2_343_000; 2];
  check "3 rain 1000.0001" (final (with_ rain 10_000_001 p)) [2_343_000 - 35 * 35 * 100; 2];
  check "4 carbon 0.4000" (final (with_ subsoil_carbon 4_000 p)) [2_343_000; 2];
  check "4 carbon 0.4001" (final (with_ subsoil_carbon 4_001 p)) [2_333_000; 2];
  let q = { (with_ slope 120_000 (with_ topsoil_carbon 15_000 p)) with stream = Some (6, 3) } in
  let f = figures q in
  check "5 at the limit of a class" [f.topography_score; f.distances_score; f.soil_score; f.final_score; f.suits]
    [18_000; 30_000; 15_000; 2_500_000; 3];
  let q = with_ ndvi no_value p in
  let f = figures q in check "6 best" [f.ecology_score; f.final_score] [30_000; 2_243_000];
  let f = figures ~c:{ choices with missing = Worst } q in check "6 worst" [f.ecology_score; f.final_score] [50_000; 2_443_000];
  let f = figures ~c:{ choices with missing = No_label } q in
  check "6 none" [f.state; f.suits; f.ecology_score; f.final_score; f.climate_score] [3; -1; -1; -1; 30_000];
  let q = with_ rain no_value p in
  let f = figures q in check "7 best" [f.climate_score; f.final_score] [16_000; 1_853_000];
  check "7 worst" (final ~c:{ choices with missing = Worst } q) [2_343_000; 2];
  let q = { p with cover = (13, 13, 13) } in
  check "8 class 13, best" (final q) [2_143_000; 2];
  check "8 class 13, worst" (final ~c:{ choices with unknown = Worst } q) [2_343_000; 2];
  check "8 drainage 7, best" (final (with_soil drainage 7 p)) [2_343_000; 2];
  check "8 drainage 7, worst" (final ~c:{ choices with unknown = Worst } (with_soil drainage 7 p)) [2_343_000 + 20 * 100 * 20 * 3; 2];
  List.iter (fun missing ->
    check "9 texture 0" (final ~c:{ choices with missing } (with_soil topsoil_texture 0 p)) [2_373_000; 2])
    [Best; Worst; No_label];
  let usual_class tie cover = (figures ~c:{ choices with tie } { p with cover }).land_class in
  let ties cover = List.map (fun t -> usual_class t cover) [Lowest; Latest; No_class] in
  check "10 8 8 10" (ties (8, 8, 10)) [8; 8; 8];
  check "10 0 12 12" (ties (0, 12, 12)) [12; 12; 12];
  check "10 6 8 10" (ties (6, 8, 10)) [6; 10; 0];
  check "10 0 0 9" (ties (0, 0, 9)) [9; 9; 9];
  check "10 0 0 0" (ties (0, 0, 0)) [0; 0; 0];
  check "10 class 6, default" [(figures { p with cover = (6, 6, 6) }).state] [2];
  let away area road =
    let f = figures { p with road; area } in (f.distances_score - 100 * 33 * (5 + 2)) / 3_400 in
  check "11 2 columns" [away 8_700_000 (Some (2, 0))] [1];
  check "11 2 columns, 1 row" [away 8_700_000 (Some (2, 1))] [2];
  check "11 exactly 60 m" [away 9_000_000 (Some (2, 0))] [2];
  check "11 on the road" [away 8_700_000 (Some (0, 0))] [1];
  check "11 no road" [away 8_700_000 None] [5]

(* {1 An own profile} *)

let every_range : range iarray = [: Above (-1_000_000_000) :]
let far_range : range iarray = [: Above 0 :]
let own ?(change = fun _ r -> r) () =
  Own { ranges = (Iarray.init : int -> local_ (int -> range iarray) -> range iarray iarray) 19 (fun k ->
          change k (if k < 16 then every_range else far_range));
        wanted = (Iarray.init : int -> local_ (int -> ints) -> ints iarray) 5 (fun k ->
          if k = 0 then make 3 (fun i -> i + 1) else if k = 1 then make 13 (fun i -> i + 1)
          else if k = land_cover then make 8 (fun i -> i + 5) else make 7 (fun i -> i + 1)) }
let wish = { choices with scale = Wanted }
let only k (r : range iarray) = own ~change:(fun j old -> if j = k then r else old) ()

let () =
  (* A label of topsoil pH moves nutrients and rooting: 20 x 25 each of the soil. *)
  let ph ?(c = wish) r v = (figures ~profile:(only topsoil_ph r) ~c (with_ topsoil_ph v p)).soil_score - 9_000 in
  let wanted : range iarray = [: From_to (55_000, 72_000) :] in
  check "12 a range" (List.map (ph wanted) [55_000; 71_999; 72_000; no_value]) [1_000; 1_000; 0; 1_000];
  check "12 a missing value, worst" [ph ~c:{ wish with missing = Worst } wanted no_value] [0];
  let apart : range iarray = [: Below 500_000; Above 1_000_000 :] in
  check "12 below and above" (List.map (ph apart) [490_000; 500_000; 990_000; 1_000_000]) [1_000; 0; 0; 1_000];
  let turned : range iarray = [: From_to (75_000, 55_000) :] in
  check "12 a turned range" [(figures ~profile:(only topsoil_ph turned) ~c:wish p).state] [-1];
  let dry : range iarray = [: Above 10_000_000 :] in
  let f = figures ~profile:(only rain dry) ~c:wish p in
  check "13 all but the rain" [f.climate_score; f.final_score; f.suits] [6_500; 877_500; 1];
  let never : range iarray = [: Above 1_000_000_000 :] in
  let themes n : weights = { Default.weights with final = n } in
  let some = own ~change:(fun k r -> if 4 <= k && k <= 15 then never else r) () in
  let f = figures ~profile:some ~c:wish ~weights:(themes [: 40; 0; 50; 0; 10 :]) p in
  check "13 exactly half" [f.climate_score; f.topography_score; f.distances_score; f.final_score; f.suits] [10_000; 0; 10_000; 500_000; 0];
  check "10 class 6, own" [(figures ~profile:(own ()) ~c:wish { p with cover = (6, 6, 6) }).state] [4];
  let tens = themes [: 10; 10; 10; 10; 10 :] in
  let f = figures ~profile:(own ()) ~c:wish ~weights:tens p in
  check "14 accept" [f.final_score; f.suits] [500_000; 0];
  check "14 refuse" [(figures ~profile:(own ()) ~c:{ wish with total = Refuse } ~weights:tens p).state] [-1]

(* {1 Sites}  A row of 100 pixels: the first [plain] have class 8 and a good score, the next
   [poor] class 8 and a bad one, and the others are forest. *)

let () =
  let answer ?(aridity = no_value) ?(aspect = no_value) ?(inside = 1) other n plain poor =
    let w = 100 in
    let i = input { choices with scale = Two; other } p in
    let value k x = if k < 4 && plain <= x then 0 else List.nth p.values k in
    let site = { pixels = grid w 1 (fun x _ -> if x < n then 1 else 0); mean_aridity = aridity; mean_aspect = aspect } in
    let i = { i with inside = grid w 1 (fun _ _ -> inside);
      measured = grids 16 (fun k -> grid w 1 (fun x _ -> value k x));
      codes = grids 4 (fun k -> grid w 1 (fun x _ -> if plain <= x then 0 else List.nth p.soil k));
      roads = grid w 1 (fun _ _ -> 0); streams = grid w 1 (fun _ _ -> 0);
      years = grids 3 (fun _ -> grid (3 * w) 3 (fun x _ -> if x / 3 < plain + poor then 8 else 6));
      areas = make 1 (fun _ -> p.area); small_areas = make 3 (fun _ -> p.small); sites = [: site :] } in
    let r = run i in
    if not r.accepted then [-9]
    else let a = Iarray.get r.answers 0 in [a.suitable; a.confidence; a.aridity_name; a.aspect_name] in
  let two l = match l with a :: b :: _ -> [a; b] | _ -> l in
  check "15 leave" (two (answer Leave 100 3 0)) [1; 10_000];
  check "15 count" (two (answer Count 100 3 0)) [0; 9_700];
  check "16 half" (two (answer Leave 4 2 2)) [1; 5_000];
  check "16 a third" (two (answer Leave 3 1 2)) [0; 6_666];
  check "17 no class, leave" (two (answer Leave 5 0 0)) [-1; -1];
  check "17 no class, count" (two (answer Count 5 0 0)) [0; 10_000];
  check "17 no pixel" (two (answer Leave 0 3 0) @ two (answer Count 0 3 0)) [-1; -1; -1; -1];
  let r = run { (input choices p) with inside = grid 12 6 (fun _ _ -> 0) } in
  check "17 nothing inside" [Bool.to_int r.accepted; Iarray.length r.pixels;
    Bool.to_int (Iarray.for_all (fun (row : Spec.figures iarray) -> Iarray.for_all (fun f -> f = outside) row) r.pixels)] [1; 6; 1];
  let names a d = match answer ~aridity:a ~aspect:d Leave 1 1 0 with [_; _; a; d] -> [a; d] | l -> l in
  check "18 semi-arid, north" (names 20_000_000 3_375_000) [2; 0];
  check "18 arid, north-west" (names 19_999_999 3_374_999) [1; 7];
  check "18 an aspect of 0, none missing" (names no_value 0) [-1; 0]

(* {1 Files}  Each number and each choice of an input stands where the README says. *)

let () =
  let ints l : ints = let a = Array.of_list l in make (Array.length a) (fun k -> a.(k)) in
  let one v : grid = [: ints [v] :] in
  let read l = let w = ints l in Format_read.input w (Format_read.make_pools w) in
  let maps l = List.length l :: List.concat_map (fun v -> [1; 1; v]) l in
  let expect name l (want : input option) =
    check name [Bool.to_int (read l = want)] [1] in
  let start = [1; 1; 101] @ maps [102; 103] @ maps [104] @ [1; 1; 105; 1; 1; 106] @ maps [107; 108; 109] @ [1; 110; 2; 111; 112] in
  let weights = [1; 201; 1; 202; 1; 203; 1; 204; 1; 205; 1; 206; 1; 207; 1; 208; 2; 209; 210] in
  let site = [1; 1; 2; 301; 302; 303; 304] in
  let i = { inside = one 101; measured = [: one 102; one 103 :]; codes = [: one 104 :]; roads = one 105; streams = one 106;
    years = [: one 107; one 108; one 109 :]; areas = ints [110]; small_areas = ints [111; 112];
    profile = Default { tables = [: { tests = [: { limit = 401; included = true; label = 402 }; { limit = 403; included = false; label = 404 } :]; otherwise = 405 } :];
      lines = [: [: { code = 406; gives = 407 } :] :] };
    weights = { climate = ints [201]; topsoil = ints [202]; subsoil = ints [203]; rooting = ints [204]; soil = ints [205];
      topography = ints [206]; ecology = ints [207]; distances = ints [208]; final = ints [209; 210] };
    choices = { missing = Best; unknown = Worst; tie = Latest; total = Accept; scale = Two; other = Leave };
    sites = [: { pixels = [: ints [301; 302] :]; mean_aridity = 303; mean_aspect = 304 } :] } in
  let tables = [0; 1; 2; 401; 1; 402; 403; 0; 404; 405; 1; 1; 406; 407] in
  let words = start @ tables @ weights @ [0; 1; 1; 0; 1; 0] @ site in
  expect "a file, default profile" words (Some i);
  expect "a file that goes on" (words @ [0]) None;
  expect "a file that stops" (List.filteri (fun k _ -> k < List.length words - 1) words) None;
  let ranges = [1; 1; 3; 0; 501; 502; 1; 503; 2; 504; 1; 2; 505; 506] in
  let own = Own { ranges = [: [: From_to (501, 502); Below 503; Above 504 :] :]; wanted = [: ints [505; 506] :] } in
  expect "a file, own profile" (start @ ranges @ weights @ [2; 0; 2; 1; 2; 1] @ site)
    (Some { i with profile = own; choices = { missing = No_label; unknown = Best; tie = No_class; total = Refuse; scale = Wanted; other = Count } });
  expect "a file, the other choices" (start @ ranges @ weights @ [1; 2; 0; 1; 0; 1] @ site)
    (Some { i with profile = own; choices = { missing = Worst; unknown = No_label; tie = Lowest; total = Refuse; scale = Five; other = Count } });
  let out = match (let w = ints words in Program.run w (Program.store w)) with None -> [] | Some o -> List.concat_map Iarray.to_list (Iarray.to_list o.lines) in
  check "a refused input" out [0];
  let bytes = "\x01\x02\x03\x04\xff\xff\xff\xff\x00\x6c\xca\x88\x00\x00\x00\x00\x00\xca\x9a\x3b" in
  let numbers = [0x04030201; -1; -2_000_000_000; 0; 1_000_000_000] in
  check "bytes to numbers" (Iarray.to_list (Words.of_bytes bytes)) numbers;
  let b = Buffer.create 20 in
  Words.add b (ints numbers); check "numbers to bytes" [Bool.to_int (Buffer.contents b = bytes)] [1];
  let f = { state = 1; suits = 2; land_class = 3; climate_score = 4; soil_score = 5; topography_score = 6; ecology_score = 7;
    distances_score = 8; final_score = 9 } in
  let r = { accepted = true; pixels = [: [: f; { f with state = 11; final_score = 19 } :] :];
    answers = [: { suitable = 21; confidence = 22; aridity_name = 23; aspect_name = 24 } :] } in
  let pool = make 18 (fun _ -> 0) in
  let line : ints = [: :] in
  match Written.fits r pool [: line; line; line :] with
  | true ->
    let l = Written.write r pool [: line; line; line :] in
    check "the words of a result" (List.concat_map Iarray.to_list (Iarray.to_list l))
      ([1] @ [1; 2; 3; 4; 5; 6; 7; 8; 9] @ [11; 2; 3; 4; 5; 6; 7; 8; 19] @ [21; 22; 23; 24])
  | false -> check "the words of a result" [0] [1]

(* {1 Doubts} *)

let () =
  let look i = let d = Doubts.look i in List.map Bool.to_int Doubts.[d.areas_differ; d.weights_differ; d.map_ends] in
  let i = input choices p in
  let inner w h = { i with inside = grid 25 25 (fun x y -> if x = w && y = h then 1 else 0); areas = make 25 (fun _ -> 9_000_000);
    small_areas = make 75 (fun _ -> 1_000_000) } in
  check "no doubt" (look (inner 8 8)) [0; 0; 0];
  check "240 m on the left" (look (inner 7 8)) [0; 0; 1];
  check "240 m on the right" (look (inner 17 8)) [0; 0; 1];
  check "240 m above" (look (inner 12 7)) [0; 0; 1];
  let far = inner 12 12 in
  check "areas 5 apart" (look { far with areas = make 25 (fun _ -> 9_000_005) }) [0; 0; 0];
  check "areas 6 apart" (look { far with areas = make 25 (fun y -> if y = 24 then 8_999_994 else 9_000_000) }) [1; 0; 0];
  let w = { Default.weights with soil = [: 20; 20; 20; 21; 19 :] } in
  check "own weights inside a theme" (look { far with profile = own (); weights = w }) [0; 1; 0];
  check "own weights of the themes" (look { far with profile = own (); weights = { Default.weights with final = [: 100; 0; 0; 0; 0 :] } }) [0; 0; 0]

let () =
  Printf.printf "%d of %d examples as in the rule\n" (!checks - !failures) !checks;
  exit (min 1 !failures)
