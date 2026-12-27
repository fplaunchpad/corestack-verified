(* Input that has to be refused, with the reason, and what is answered beside it. No case has a ground area in it. *)
open Stages
open Parts
open Shared_whole
open Grounded_spec
module S = Source_spec

let ints l : int iarray = Iarray.of_list l
let per n v = ints (List.init n (fun _ -> v))
(* The maps have 6 columns and 5 rows of a thousandth of a degree, from 10 east. [at] is in ten thousandths. *)
let f n d = Fraction (n, d)
let at x = f x 10_000
let grid ?(top = 100_000) ?(wide = f 1 1000) ?(high = f 1 1000) () : frame = { left = at 100_000; top = at top; wide; high }
let box top (w, n, e, s) = [at (100_000 + w), at (top - n); at (100_000 + e), at (top - n); at (100_000 + e), at (top - s);
  at (100_000 + w), at (top - s)]
let cells v h w : int iarray iarray = (Iarray.of_list : int iarray list -> int iarray iarray) (List.init h (fun _ -> per w v))
let sheet top v : sheet = { frame = { left = f 9 1; top = at (top + 10_000); wide = f 1 10; high = f 1 10 }; row = 0; col = 0;
  across = 21; cells = cells v 21 21 }
let cover frame year : S.cover =
  { year; frame; raster = { across = 6; down = 5; bytes = String.init 30 (fun i -> Char.chr (8 + i mod 3)) } }
let climate : S.climate =
  let week v = per (52 * 9) v and window v = per (22 * 9) v in
  { name = "a"; rain = per (14 * 26 * 9 + 5) 20_000; et = per (26 * 9) 30_000;
    weather = { rain = week 5_000; normal = week 5_000; spi = window 0; spi_known = window 1; vci = window 5_000; mai =
      window 5_000; onset = per 9 25 } }
let run ?(name = "a") ?(top = 100_000) ?(frame = grid ~top ()) ?(outline = [[box top (12, 12, 48, 38)]]) ?(years = 9)
    ?(other = frame) () =
  let covers = List.init years (fun j -> cover (if j = 1 then other else frame) (2017 + j)) in
  Grounded_kernel.run { name; outline; covers; soil = sheet top 2; slope = sheet top 700; climate;
    bins = { starts = ints [0; 500; 1_000]; middles = ints [10_000; 60_000; 200_000] } }

let show : answer -> string = function
  | Refused (Not c) -> (match c with Names -> "names" | Numbers -> "numbers" | Years -> "years" | Frames -> "frames"
    | Bytes -> "bytes" | Cells -> "cells" | Bins -> "bins")
  | Refused (No_window a) ->
    (match a with Too_wide _ -> "too wide" | Too_high _ -> "too high" | Too_far _ -> "too far" | Outline _ -> "WRONG")
  | Refused (No_area (_, Beyond r)) -> Printf.sprintf "no pixel %d" r
  | Refused (No_area (_, Size r)) -> Printf.sprintf "no area %d" r
  | Figures { dry = Some { years = y :: _; _ }; on; off; _ } -> let y : Crops_spec.year = y in
    Printf.sprintf "%d %d %d %d %d%s" y.kharif y.other y.double y.gap y.zone
      (if Option.is_some on && Option.is_some off then "" else ", no water")
  | Figures f -> Printf.sprintf "no crops, rows %d and %d" f.extent.row f.extent.height

let bad = ref 0 and all = ref 0
let is name want a = incr all; let got = show a in
  if got <> want then (incr bad; Printf.printf "WRONG %s: %s and not %s\n" name got want)
let () =
  (* Columns 1 to 4 of rows 1 to 3 are inside. The numbers are those of test.py's calculation with 60 digits. *)
  is "good input" "363811676 727623352 363811676 0 1455246704" (run ());
  is "as far south" "363806224 727612448 363806224 0 1455224896" (run ~top:(-100_000) ());
  is "an outline of one pixel" "0 121270195 0 0 121270195" (run ~outline:[[box 100_000 (12, 12, 18, 18)]] ());
  is "an outline that begins north and west of the maps" "242540027 242540027 0 1455234350 1940314404"
      (run ~outline:[[box 100_000 (-18, -18, 18, 18)]] ());
  is "an outline without a part" "0 0 0 0 0" (run ~outline:[] ());
  is "the row at the pole" "8710 8710 8710 0 26130" (run ~top:900_000 ~outline:[[box 900_000 (2, 2, 58, 18)]] ());
  is "an outline north of the pole" "no pixel -1" (run ~top:900_000 ~outline:[[box 900_000 (2, -8, 58, 18)]] ());
  is "maps that pass the south pole" "no pixel 3" (run ~top:(-899_970) ());
  is "maps that pass the south pole below the outline" "9798 19596 9798 0 39192" (run ~top:(-899_960) ());
  is "pixels wider than a degree" "no pixel 0" (run ~frame:(grid ~wide:(f 11 10) ~high:(f 1 1_000) ())
    ~outline:[[box 100_000 (2, 2, 58_000, 8)]] ());
  is "pixels that are too large" "no area 0" (run ~frame:(grid ~wide:(f 1 100) ~high:(f 1 100) ())
    ~outline:[[box 100_000 (2, 2, 598, 98)]] ());
  is "pixels of less than a square centimetre" "no area 1" (run ~frame:(grid ~wide:(f 1 100_000_000) ~high:(f 1 100_000_000) ())
    ~outline:[[[f 1_000_000_001 100_000_000, f 999_999_998 100_000_000; f 1_000_000_004 100_000_000, f 999_999_998 100_000_000;
      f 1_000_000_004 100_000_000, f 999_999_999 100_000_000; f 1_000_000_001 100_000_000, f 999_999_999 100_000_000]]] ());
  (* The reasons of native/source/whole come first. *)
  is "no map" "years" (run ~years:0 ());
  is "a map on another grid" "frames" (run ~other:(grid ~top:100_010 ()) ());
  is "no pixel height" "numbers" (run ~frame:(grid ~high:(f 0 1) ()) ());
  is "a name that differs, and maps beyond the pole" "names" (run ~name:"b" ~top:950_000 ());
  is "a watershed that is too high" "too high" (run ~outline:[[box 100_000 (12, 12, 48, 500_000)]] ());
  Printf.printf "%d of %d edge cases as expected\n" (!all - !bad) !all; exit (min !bad 1)
