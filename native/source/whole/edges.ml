(* Input that has to be refused, and what is still answered beside it. *)
open Stages
open Shared_whole
open Source_spec

let ints l : int iarray = Iarray.of_list l
let per n v = ints (List.init n (fun _ -> v))
let at x = Fraction (x, 10)
let box (w, n, e, s) = [at w, at n; at e, at n; at e, at s; at w, at s]
(* Degrees times ten. The maps have 6 columns and 5 rows of one degree, from 10 east and 20 north. *)
let maps : frame = { left = at 100; top = at 200; wide = at 10; high = Fraction (1, 1) }
let coarse : frame = { left = Fraction (0, 1); top = Binary (5, 3); wide = Binary (3, -1); high = Binary (3, -1) }
let cells v h w : int iarray iarray = (Iarray.of_list : int iarray list -> int iarray iarray) (List.init h (fun _ -> per w v))
let sheet ?(frame = coarse) ?(row = 10) ?(col = 5) ?(across = 9) ?(cells = cells 2 9 9) () : sheet = { frame; row; col; across;
  cells }
let cover ?(frame = maps) ?(size = 30) ?(across = 6) ?(down = 5) year : cover =
  { year; frame; raster = { across; down; bytes = String.init size (fun i -> Char.chr (8 + i mod 3)) } }
let years ?(first = 2017) n = List.init n (fun j -> cover (first + j))
let bins = { starts = ints [0; 500; 1_000]; middles = ints [10_000; 60_000; 200_000] }
let ground ?(frame = maps) ?(first = 0) ?(cm2 = per 5 1_000_000) () : ground = { frame; first; cm2 }
let climate ?(name = "a") ?(onset = 25) ?(rain = 14 * 26 * 3 + 5) ?(et = 26 * 3) ?(years = 9) () : climate =
  let week v = per (52 * years) v and window v = per (22 * years) v in
  { name; rain = ints (List.init rain (fun d -> if d mod 3 = 0 then 40_000 else 0)); et = per et 30_000;
    weather = { rain = week 5_000; normal = week 5_000; spi = window 0; spi_known = window 1; vci = window 5_000; mai =
      window 5_000; onset = per years onset } }
let run ?(name = "a") ?(outline = [[box (112, 188, 148, 162)]]) ?(covers = years 9) ?(soil = sheet ()) ?(slope =
  sheet ~cells:(cells 700 9 9) ())
    ?(bins = bins) ?(ground = ground ()) ?(climate = climate ()) () =
  Source_kernel.run { name; outline; covers; soil; slope; bins; ground; climate }

let changed_rain d v = let c = climate () in { c with rain = ints (List.mapi (fun i p -> if i = d
  then v else p) (Iarray.to_list c.rain)) }

(* 80 x 80 pixels of a tenth of a degree and 2 * 10^9 cm2, so that 1,000 of them are 200 km2. *)
let tenth outline =
  let grid : frame = { maps with wide = at 1; high = at 1 } in
  run ~outline ~covers:(List.init 9 (fun j -> cover ~frame:grid ~size:6_400 ~across:80 ~down:80 (2017 + j)))
    ~ground:(ground ~frame:grid ~cm2:(per 80 2_000_000_000) ()) ()

(* 81,225 pixels, with each of 9 soils in each of 9,001 bins, and each of these with each class in one of 13 years. These are
   all of the 1,053,117 kinds of land that there can be. *)
let many () =
  let n = 285 in let grid : frame = { left = at 0; top = at 100; wide = Fraction (1, 1000); high = Fraction (1, 1000) } in
  let side = Fraction (n, 1_000) and low = Fraction (10_000 - n, 1_000) in
  let mixed r c = (r * n + c) * 7_919 mod (9 * 9_001) in
  let codes = [| 0; 1; 2; 3; 4; 11; 12; 13; 14 |] in
  let layer f : sheet = { frame = grid; row = 0; col = 0; across = n; cells =
    (Iarray.of_list : int iarray list -> int iarray iarray) (List.init n (fun r -> ints (List.init n (fun c -> f
      (mixed r c))))) } in
  let map j : cover = { year = 2017 + j; frame = grid; raster = { across = n; down = n;
    bytes = String.init (n * n) (fun k -> Char.chr (1 + (mixed (k / n) (k mod n) / 7 + j) mod 13)) } } in
  Source_kernel.run { name = "a"; outline = [[[at 0, at 100; side, at 100; side, low; at 0, low]]]; covers = List.init 13 map;
    soil = layer (fun k -> codes.(k mod 9)); slope = layer (fun k -> k / 9);
    bins = { starts = ints (List.init 9_001 Fun.id); middles = ints (List.init 9_001 (fun k -> 1_000 * k)) };
    ground = { frame = grid; first = 0; cm2 = per n 1_000_000 }; climate = climate ~years:13 () }

let bad = ref 0
let say name ok got = if not ok then incr bad; Printf.printf "%s %s: %s\n" (if ok then "right" else "WRONG") name got
let show : answer -> string = function
  | Refused (Not Names) -> "names" | Refused (Not Numbers) -> "numbers" | Refused (Not Years) -> "years" | Refused
    (Not Frames) -> "frames"
  | Refused (Not Bytes) -> "bytes" | Refused (Not Cells) -> "cells" | Refused (Not Bins) -> "bins"
  | Refused (No_window a) ->
    (match a with Too_wide _ -> "too wide" | Too_high _ -> "too high" | Too_far _ -> "too far" | Outline _ -> "WRONG")
  | Refused (No_area (_, r)) -> Printf.sprintf "no area %d" r
  | Figures f ->
    let crops = match f.dry, f.no_dry with
      | Some _, None -> "given" | None, Some Weather -> "weather" | None, Some (Zone j) -> Printf.sprintf "zone %d" j
        | _ -> "WRONG" in
    let water = match f.on, f.off, f.no_water with
      | Some _, Some _, None -> "given" | None, None, Some l ->
        (match l with Days -> "days" | Rain -> "rain" | Evaporation -> "evaporation"
          | No_soil (r, c) -> Printf.sprintf "soil %d %d" r c
         | No_slope (r, c) -> Printf.sprintf "slope %d %d" r c | Land j -> Printf.sprintf "land %d" j | Kinds _ -> "kinds")
      | _ -> "WRONG" in
    Printf.sprintf "crops %s, water %s" crops water
let check name a want = let got = show a in say name (got = want) got
let all = "crops given, water given" and dry why = "crops given, water " ^ why and wet = "crops weather, water given"

let () =
  check "good input" (run ()) all;
  (match run () with
   | Figures { dry = Some { years = y :: _; _ }; extent = e; _ } ->
     (* Columns 1 to 4 of rows 1 to 3 are inside, and the value in row r and column c is 8 + (6 r + c) mod 3. *)
     say "the areas of 2017" ((y.kharif, y.other, y.double, y.gap, y.zone) = (3_000_000, 6_000_000, 3_000_000, 0, 12_000_000))
       (Printf.sprintf "%d %d %d %d %d" y.kharif y.other y.double y.gap y.zone);
     say "the extent" ((e.row, e.col, e.height, e.width) =
       (1, 1, 3, 4)) (Printf.sprintf "%d %d %d %d" e.row e.col e.height e.width)
   | _ -> say "the areas of 2017" false "none");
  (match run ~outline:[[box (102, 198, 148, 162); box (112, 188, 138, 172)]; [box (152, 198, 158, 192)]] () with
   | Figures { dry = Some { years = y :: _; _ }; _ } -> let y : Crops_spec.year = y in say "a hole and a second part" (y.zone =
     15_000_000) (string_of_int y.zone)
   | _ -> say "a hole and a second part" false "none");
  (* two inputs that do not belong together *)
  check "the climate of another watershed" (run ~climate:(climate ~name:"b" ()) ()) "names";
  check "a watershed and a climate without a name" (run ~name:"" ~climate:(climate ~name:"" ()) ()) "names";
  check "a name that begins the same" (run ~climate:(climate ~name:"ab" ()) ()) "names";
  check "one map on a grid that is moved" (run ~covers:(years 8 @ [cover ~frame:{ maps with left =
    Fraction (1001, 100) } 2025]) ()) "frames";
  check "one map of another size" (run ~covers:(years 8 @ [cover ~across:5 ~down:6 2025]) ()) "frames";
  check "areas of a grid that is moved" (run ~ground:(ground ~frame:{ maps with top = at 210 } ()) ()) "frames";
  check "the grid in another form of the same numbers" (run ~ground:(ground ~frame:{ left = Binary (5, 1); top =
    Fraction (60, 3); wide = Fraction (7, 7); high = Binary (1, 0) } ()) ()) all;
  (* years *)
  check "no map" (run ~covers:[] ()) "years";
  check "maps that begin in 2018" (run ~covers:(years ~first:2018 9) ()) "years";
  check "two years exchanged" (run ~covers:(cover 2018 :: cover 2017 :: List.tl (List.tl (years 9))) ()) "years";
  check "a year left out" (run ~covers:(List.filter (fun (t : cover) -> t.year <> 2020) (years 10)) ()) "years";
  check "81 years" (run ~covers:(years 81) ()) "years";
  check "7 years, weather of 7" (run ~covers:(years 7) ~climate:(climate ~years:7 ()) ()) wet;
  check "9 years, weather of 8" (run ~climate:(climate ~years:8 ()) ()) wet;
  check "fewer years of maps than of days" (run ~covers:(years 2) ()) "crops weather, water days";
  (* numbers *)
  check "a third of a degree and a bit, not a whole number of units"
    (run ~outline:[[(Fraction (1, 11), at 1) :: box (112, 188, 148, 162)]] ()) "numbers";
  check "an exponent that is too small" (run ~outline:[[(Binary (1, -101), at 1) :: box (112, 188, 148, 162)]] ()) "numbers";
  check "a divisor of 0" (run ~outline:[[(Fraction (1, 0), at 1) :: box (112, 188, 148, 162)]] ()) "numbers";
  check "a pixel without width" (run ~ground:(ground ~frame:{ maps with wide = Fraction (0, 1) } ()) ()) "numbers";
  check "a grid that goes north" (run ~soil:(sheet ~frame:{ coarse with high = Binary (-3, -1) } ()) ()) "numbers";
  (* maps and sheets *)
  check "a map with a byte too few" (run ~covers:(years 8 @ [cover ~size:29 2025]) ()) "bytes";
  check "a map with a byte too many" (run ~covers:(years 8 @ [cover ~size:31 2025]) ()) "bytes";
  check "soil with a short row" (run ~soil:(sheet ~across:10 ()) ()) "cells";
  check "soil without cells" (run ~soil:(sheet ~cells:(cells 2 0 9) ()) ()) (dry "soil 3 4");
  check "soil that begins south of the first row of the outline" (run ~soil:(sheet ~row:15 ()) ()) (dry "soil 1 4");
  check "slope that begins east of the first column" (run ~slope:(sheet ~col:8 ~cells:(cells 700 9 9) ()) ()) (dry "slope 3 1");
  check "a soil code that is not known" (run ~soil:(sheet ~cells:(cells 99 9 9) ()) ()) (dry "soil 3 4");
  check "a missing slope" (run ~slope:(sheet ~cells:(cells (-1) 9 9) ()) ()) (dry "slope 3 4");
  check "a slope above 90 degrees" (run ~slope:(sheet ~cells:(cells 9_001 9 9) ()) ()) (dry "slope 3 4");
  check "soil and slope exchanged" (run ~soil:(sheet ~cells:(cells 700 9 9) ()) ~slope:(sheet ()) ()) (dry "soil 3 4");
  (* bins *)
  check "bins out of order" (run ~bins:{ bins with starts = ints [0; 1_000; 500] } ()) "bins";
  check "bins that begin above 0" (run ~bins:{ bins with starts = ints [1; 500; 1_000] } ()) "bins";
  check "a bin without a gradient" (run ~bins:{ bins with middles = ints [10_000; 60_000] } ()) "bins";
  check "no bins" (run ~bins:{ starts = ints []; middles = ints [] } ()) "bins";
  (* areas *)
  check "no area for the last row" (run ~ground:(ground ~cm2:(per 3 1_000_000) ()) ()) "no area 3";
  check "no area for a row without a pixel" (run ~ground:(ground ~cm2:(per 4 1_000_000) ()) ()) all;
  check "areas that begin a row late" (run ~ground:(ground ~first:2 ()) ()) "no area 1";
  check "an area of 0" (run ~ground:(ground ~cm2:(per 5 0) ()) ()) "no area 3";
  check "an area that is too large" (run ~ground:(ground ~cm2:(per 5 2_000_000_001) ()) ()) "no area 3";
  (* outlines *)
  check "too wide" (run ~outline:[[box (0, 188, 400_100, 162)]] ()) "too wide";
  check "too high" (run ~outline:[[box (0, 400_100, 100, 0)]] ()) "too high";
  check "too far" (run ~outline:[[box (10_000_000_000_200, 188, 10_000_000_000_300, 162)]] ()) "too far";
  check "no part" (run ~outline:[] ()) all;
  check "beside the maps" (run ~outline:[[box (412, 188, 448, 162)]] ()) (dry "soil 3 34");
  (* climate *)
  check "an onset that is no week" (run ~climate:(climate ~onset:54 ()) ()) wet;
  check "rain that ends before the fortnights" (run ~climate:(climate ~rain:(14 * 26 * 3 + 4) ()) ()) (dry "days");
  check "no fortnight" (run ~climate:(climate ~et:0 ()) ()) all;
  (* what runoff and balance need *)
  check "a day with 2.5 m of rain" (run ~climate:(changed_rain 20 2_500_000) ()) (dry "rain");
  check "a day with 2 m of rain" (run ~climate:(changed_rain 20 2_000_000) ()) all;
  check "a day with rain below -1" (run ~climate:(changed_rain 20 (-2)) ()) (dry "rain");
  check "a fortnight below -1" (run ~climate:{ (climate ()) with et = ints [-2] } ()) (dry "evaporation");
  check "2,801 fortnights" (run ~covers:(years 80) ~climate:{ (climate ~rain:40_000 ~et:2_801 ~years:80 ()) with weather =
    (climate ()).weather } ())
    "crops weather, water days";
  check "980 km2 with data" (tenth [[box (100, 200, 170, 130)]]) (dry "land 8");
  check "200 km2 with data" (tenth [[box (100, 200, 140, 175)]]) all;
  check "one pixel more" (tenth [[box (100, 200, 140, 175)]; [box (150, 200, 151, 199)]]) (dry "land 8");
  (* conditions that are met by all but one number *)
  check "one map with pixels of half a degree" (run ~covers:(years 4 @ cover ~frame:{ maps with wide = Fraction (1, 2) } 2021 ::
    List.init 4 (fun j -> cover (2022 + j))) ()) "frames";
  check "ground areas of pixels that are twice as high" (run ~ground:(ground ~frame:{ maps with high = Fraction (2, 1) } ())
    ()) "frames";
  check "names that differ in the last letter" (run ~name:"MWS_1" ~climate:(climate ~name:"MWS_2" ()) ()) "names";
  check "names that differ in the middle" (run ~name:"MWS_1_a" ~climate:(climate ~name:"MWS_2_a" ()) ()) "names";
  check "the maps of 2022 and 2023 exchanged" (run ~covers:(years 5 @ [cover 2023; cover 2022; cover 2024; cover 2025]) ()) "years";
  check "two bins that begin at 500" (run ~bins:{ bins with starts = ints [0; 500; 500] } ()) "bins";
  check "a bin with the gradient -1" (run ~bins:{ bins with middles = ints [10_000; -1; 200_000] } ()) "bins";
  check "a short row of slope" (run ~slope:(sheet ~cells:(Iarray.append (cells 700 8 9) (cells 700 1 8)) ()) ()) "cells";
  check "one row with the area 0" (run ~ground:(ground ~cm2:(ints [1_000_000; 0; 1_000_000; 1_000_000;
    1_000_000]) ()) ()) "no area 1";
  (match run () with
   | Figures { dry = Some { drought; _ }; _ } -> say "each drought is marked as worked out"
       (List.length drought = 9 && List.for_all (fun (d : Season_join.drought) -> d.ok) drought) "9"
   | _ -> say "each drought is marked as worked out" false "none");
  (* The area sown and the usual area, the common land and all land, in square metres and both sides 8 times. Of the 12 pixels
     inside, 3 have class 8 and 3 have class 10 in each year. Byte 9 of a map is one of class 8. *)
  let sown name covers want =
    match run ~covers ~climate:(climate ~years:(List.length covers) ()) () with
    | Figures { dry = Some d; _ } ->
      let got = List.map2 (fun (d : Season_join.drought) (a : Pixel_spec.compared) ->
        [d.season.sown; d.season.usual; a.common; a.land_]) d.drought d.compared in
      let show l = String.concat " " (List.map string_of_int l) in
      say name (got = List.map (List.map (fun v -> if v < 0 then v else v * 1_000_000)) want) (String.concat ", " (List.map show got))
    | _ -> say name false "none" in
  let missing ?(n = 9) j which value = List.mapi (fun k (t : cover) -> if k <> j then t else { t with raster = { t.raster with bytes =
    String.mapi (fun i c -> if which i then Char.chr value else c) t.raster.bytes } }) (years n) in
  let same n v = List.init n (fun _ -> v) in
  sown "sown land without a gap" (years 9) (same 9 [48; 48; 12; 12]);
  sown "a pixel without data in 2019 leaves both sides of all seasons" (missing 2 (fun i -> i = 9) 255) (same 9 [40; 40; 11; 12]);
  sown "one without data in 2025 leaves both sides of 2025" (missing 8 (fun i -> i = 9) 14) (same 8 [48; 48; 12; 12] @ [[40; 40; 11; 12]]);
  sown "a pixel without data in 2025 outside the outline" (missing 8 (fun i -> i = 0) 0) (same 9 [48; 48; 12; 12]);
  sown "no common land" (missing 0 (fun _ -> true) 0) (same 9 [-1; -1; 0; 12]);
  sown "nothing sown in 2025" (missing 8 (fun _ -> true) 13) (same 8 [48; 48; 12; 12] @ [[0; 48; 12; 12]]);
  let full = [48; 48; 12; 12] and less = [40; 40; 11; 12] in
  sown "16 maps without a gap" (years 16) (same 16 full);
  sown "one without data in 2025 leaves the season of 2025 and no later one" (missing ~n:16 8 (fun i -> i = 9) 14) (same 8 full @ [less] @ same 7 full);
  sown "one without data in 2032 leaves the season of 2032" (missing ~n:16 15 (fun i -> i = 9) 0) (same 15 full @ [less]);
  sown "nothing sown in 2028" (missing ~n:16 11 (fun _ -> true) 9) (same 11 full @ [[0; 48; 12; 12]] @ same 4 full);
  sown "nothing sown in 2024 lowers the usual area" (missing 7 (fun _ -> true) 1) (same 7 [48; 42; 12; 12] @ [[0; 42; 12; 12]; [48; 42; 12; 12]]);
  sown "80 maps, the most, and nothing sown in the last year" (missing ~n:80 79 (fun _ -> true) 9) (same 79 full @ [[0; 48; 12; 12]]);
  (* 250 pixels in each of 200 rows, all with class 8 and 2 * 10^9 cm2, are 10,000 km2, the most of a year. 159 x 159 are 5,056.2 km2. One more
     row with pixels of 1 cm2 is too much. The water is
     refused from 200 km2 on and is not looked at. *)
  let wide_land h w last = let grid : frame = { left = at 0; top = at 100; wide = Fraction (1, 1000); high = Fraction (1, 1000) } in
    let east = Fraction (w, 1_000) and south = Fraction (10_000 - h, 1_000) in
    run ~outline:[[[at 0, at 100; east, at 100; east, south; at 0, south]]] ~climate:(climate ~years:8 ())
      ~covers:(List.init 8 (fun j : cover -> { year = 2017 + j; frame = grid; raster = { across = w; down = h; bytes = String.make (h * w) '\008' } }))
      ~ground:{ frame = grid; first = 0; cm2 = ints (List.init h (fun r -> if r = h - 1 then last else 2_000_000_000)) } () in
  let given name h w cm2 = match wide_land h w 2_000_000_000 with
    | Figures { dry = Some d; no_dry = None; _ } ->
      say name (List.length d.drought = 8 && List.for_all (fun (d : Season_join.drought) -> d.season.sown = 8 * cm2 && d.season.usual = 8 * cm2) d.drought
        && List.length d.compared = 8 && List.for_all (fun (c : Pixel_spec.compared) -> c.common = cm2 && c.land_ = cm2) d.compared) (string_of_int cm2)
    | a -> say name false (show a) in
  given "drought of 5,056.2 km2" 159 159 50_562_000_000_000; given "drought of 10,000 km2" 200 250 100_000_000_000_000;
  (match wide_land 201 250 1 with
   | Figures { dry = None; no_dry = Some (Zone 7); _ } -> say "250 cm2 more is refused" true "zone 7" | a -> say "250 cm2 more is refused" false (show a));
  if Array.length Sys.argv > 1 then check "a million kinds of land" (many ()) (dry "kinds");
  exit (min !bad 1)
