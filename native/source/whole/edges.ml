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

let bad = ref 0
let say name ok got = if not ok then incr bad; Printf.printf "%s %s: %s\n" (if ok then "right" else "WRONG") name got
let show : answer -> string = function
  | Refused (Not Names) -> "names" | Refused (Not Numbers) -> "numbers" | Refused (Not Years) -> "years" | Refused
    (Not Frames) -> "frames"
  | Refused (Not Bytes) -> "bytes" | Refused (Not Cells) -> "cells" | Refused (Not Bins) -> "bins"
  | Refused (No_window a) ->
    (match a with Too_wide _ -> "too wide" | Too_high _ -> "too high" | Too_far _ -> "too far" | Outline _ -> "WRONG")
  | Refused (No_area (_, r)) -> Printf.sprintf "no area %d" r
  | Figures f -> Printf.sprintf "crops %b, water %b and %b" (Option.is_some f.dry) (Option.is_some f.on) (Option.is_some f.off)
let check name a want = let got = show a in say name (got = want) got
let all = "crops true, water true and true" and dry = "crops true, water false and false" and wet =
  "crops false, water true and true"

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
  check "fewer years of maps than of days" (run ~covers:(years 2) ()) "crops false, water false and false";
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
  check "soil without cells" (run ~soil:(sheet ~cells:(cells 2 0 9) ()) ()) dry;
  check "soil that begins south of the first row of the outline" (run ~soil:(sheet ~row:15 ()) ()) dry;
  check "slope that begins east of the first column" (run ~slope:(sheet ~col:8 ~cells:(cells 700 9 9) ()) ()) dry;
  check "a soil code that is not known" (run ~soil:(sheet ~cells:(cells 99 9 9) ()) ()) dry;
  check "a missing slope" (run ~slope:(sheet ~cells:(cells (-1) 9 9) ()) ()) dry;
  check "a slope above 90 degrees" (run ~slope:(sheet ~cells:(cells 9_001 9 9) ()) ()) dry;
  check "soil and slope exchanged" (run ~soil:(sheet ~cells:(cells 700 9 9) ()) ~slope:(sheet ()) ()) dry;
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
  check "beside the maps" (run ~outline:[[box (412, 188, 448, 162)]] ()) dry;
  (* climate *)
  check "an onset that is no week" (run ~climate:(climate ~onset:54 ()) ()) wet;
  check "rain that ends before the fortnights" (run ~climate:(climate ~rain:(14 * 26 * 3 + 4) ()) ()) dry;
  check "no fortnight" (run ~climate:(climate ~et:0 ()) ()) all;
  exit (min !bad 1)
