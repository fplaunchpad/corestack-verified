(* Input that has to be answered, with literal figures for eight maps, input that has to be refused, what is accepted beside it, and the area
   sown in seasons to 2096. build.sh runs this, because the contract of [Whole.run] allows any refusal. *)
let ints l : int iarray = Iarray.of_list l
let rows f h w = (Iarray.of_list : int iarray list -> int iarray iarray) (List.init h (fun r -> ints (List.init w (f r))))
let run ?(h = 2) ?(w = 2) ?(years = 9) ?(area = 1_000_000) ?(ground = h) ?(soil = rows (fun _ _ -> 2) h w)
    ?(slope = rows (fun _ _ -> 10_000) h w) ?(onset = 3) ?(value = fun _ i -> 8 + i mod 3) ?(rain = 14 * 26 * 3 + 5) () =
  let map j = ints (List.init (h * w) (value j)) in
  let per n v = ints (List.init (n * years) (fun _ -> v)) in
  Whole.run (List.init years map) w (ints (List.init ground (fun _ -> area))) soil slope
    (ints (List.init rain (fun d -> if d mod 3 = 0 then 40_000 else 0))) (ints (List.init (26 * 3) (fun _ -> 30_000)))
    { rain = per 52 5_000; normal = per 52 5_000; spi = per 22 0; spi_known = per 22 1; vci = per 22 5_000;
      mai = per 22 5_000; onset = per 1 onset }
let bad = ref 0
let check name (a : Whole.answer) dry wet =
  let ok = a.dry.accepted = dry && a.on.accepted = wet && a.off.accepted = wet in
  if not ok then incr bad;
  Printf.printf "%s %s: crops %b, water %b and %b\n" (if ok then "right" else "WRONG") name a.dry.accepted a.on.accepted a.off.accepted
(* The area sown and the usual area, both 8 times, the common land and all land, in square metres, of each season. The map has
   four pixels, with the classes 8, 9, 10 and 8. *)
let sown name value want =
  let a = run ~years:(List.length want) ~value () in
  let got = List.map2 (fun (d : Season_join.drought) (c : Pixel_spec.compared) -> [d.season.sown; d.season.usual; c.common; c.land_])
    a.dry.drought a.dry.compared in
  let ok = got = List.map (List.map (fun v -> if v < 0 then v else v * 1_000_000)) want in
  if not ok then incr bad;
  Printf.printf "%s %s%s\n" (if ok then "right" else "WRONG") name (if ok then "" else ": " ^ String.concat ", " (List.map (fun l -> String.concat " " (List.map string_of_int l)) got))
(* Eight maps of two rows with pixels of 100 and 10 cm2, and every figure of the answer worked out by hand. The last pixel is outside. The
   second one has no data in 2019, so the common land is 220 of 320 cm2 in each season, and 210 of it are sown, but in 2024 only 110.
   There is no rain, VCI is severe and MAI moderate, so each week is of class 2, and of class 3 where the sown land is severe too. *)
let eight () =
  let usual = [8; 9; 10; 11; 6; -1] in
  let maps = [usual; usual; [8; 0; 10; 11; 6; -1]; usual; usual; usual; usual; [9; 9; 10; 11; 6; -1]] in
  let per n v = ints (List.init (8 * n) (fun _ -> v)) and layer v = rows (fun _ _ -> v) 2 3 in
  let a = Whole.run (List.map ints maps) 3 (ints [100; 10]) (layer 2) (layer 10_000) (ints (List.init 1_097 (fun _ -> 40_000))) (ints (List.init 78 (fun _ -> 30_000)))
    { rain = per 52 0; normal = per 52 5_000; spi = per 22 0; spi_known = per 22 1; vci = per 22 0; mai = per 22 6_000; onset = per 1 19 } in
  let say name ok = if not ok then incr bad; Printf.printf "%s eight maps, %s\n" (if ok then "right" else "WRONG") name in
  let years f = List.init 8 (fun j -> f (2017 + j)) and weeks n v = List.init n (fun _ -> v) in
  say "are answered" (a.dry.read && a.dry.accepted && a.dry.crops.accepted && a.on.accepted && a.off.accepted);
  say "the crops" (List.map (fun (f : Crops_spec.figures) -> [f.sown_area; f.kharif_area; f.crop_area; f.per_sown; f.share; f.per_largest]) a.dry.crops.figures
    = years (function 2019 -> [-1; -1; -1; -1; -1; -1] | 2024 -> [310; 110; 430; 13_870; 10_000; 13_870] | _ -> [310; 210; 430; 13_870; 10_000; 13_870]));
  say "the area sown and the usual area" (List.map (fun (d : Season_join.drought) -> d.season.sown, d.season.usual) a.dry.drought
    = years (function 2024 -> 880, 1_580 | _ -> 1_680, 1_580));
  say "the common land and all land" (List.map (fun (c : Pixel_spec.compared) -> c.common, c.land_) a.dry.compared = years (fun _ -> 220, 320));
  say "the classes" (List.map (fun (d : Season_join.drought) -> d.labels, d.windows, d.dry_spell) a.dry.drought
    = years (fun y -> let c = if y = 2024 then 3 else 2 in weeks 25 c, weeks 22 c, 25));
  say "the land without data" (List.for_all (fun (w : Land_kernel.answer) -> w.balance.no_data = years (function 2019 -> 100 | _ -> 0)) [a.on; a.off])
(* Good input at the ends of its ranges is answered, for each number of maps from 8 to 80 and each size of a map. *)
let answered () =
  let say name ok = if not ok then incr bad; Printf.printf "%s %s\n" (if ok then "right" else "WRONG") name in
  let good ?(n = 8) ?(h = 2) ?(w = 3) ?(area = 1) ?(rain = 0) ?(normal = 5_000) ?(spi = 0) ?(known = 1) ?(vci = 0) ?(mai = 0) ?(onset = 19) value =
    let per k v = ints (List.init (k * n) (fun _ -> v)) in let layer v = rows (fun _ _ -> v) h w in
    let a = Whole.run (List.init n (fun j -> ints (List.init (h * w) (value j)))) w (ints (List.init h (fun _ -> area))) (layer 2) (layer 10_000) (ints (List.init 19 (fun _ -> 0)))
      (ints [0]) { rain = per 52 rain; normal = per 52 normal; spi = per 22 spi; spi_known = per 22 known; vci = per 22 vci; mai = per 22 mai; onset = per 1 onset } in
    a.dry.accepted && List.length a.dry.crops.figures = n && List.length a.dry.drought = n && List.length a.dry.compared = n && a.on.accepted && a.off.accepted in
  let kinds = [| 8; 9; 10; 11; 6; 13; 1; 0; 14; 255; max_int; -1; min_int |] in let mixed j i = kinds.((j + i) mod 13) and crop _ _ = 8 in
  say "each number of maps from 8 to 80 is answered" (List.for_all (fun k -> good ~n:(8 + k) mixed && good ~n:(8 + k) crop) (List.init 73 Fun.id));
  say "maps of each size are answered" (List.for_all (fun (h, w) -> good ~h ~w mixed) [0, 0; 1, 1; 1, 2; 2, 1; 3, 3; 7, 5; 1, 40_000; 40_000, 1]);
  say "a map of one value is answered" (List.for_all (fun v -> good (fun _ _ -> v)) (Array.to_list kinds));
  say "the largest pixel is answered" (good ~area:2_000_000_000 mixed);
  say "missing weather is answered" (good ~rain:(-1) ~normal:(-1) ~spi:(-1_000_000) ~known:0 ~vci:(-1) ~mai:(-1) ~onset:(-1) mixed);
  say "the largest weather is answered" (good ~rain:1_000_000_000 ~normal:1_000_000_000 ~spi:1_000_000 ~vci:10_000 ~mai:100_000 ~onset:53 mixed)
let usual i = 8 + i mod 3
let same n v = List.init n (fun _ -> v)
let full = [24; 24; 4; 4] and less = [16; 16; 3; 4]
let () =
  eight (); answered ();
  check "good input" (run ()) true true;
  check "weather that is not valid" (run ~onset:99 ()) false true;
  check "7 years" (run ~years:7 ()) false true;
  check "an area for one row of two" (run ~ground:1 ()) false false;
  check "a pixel area of 0" (run ~area:0 ()) false false;
  check "a negative pixel area" (run ~area:(-5) ()) false false;
  check "a pixel area that is too large" (run ~area:2_000_000_001 ()) false false;
  check "soil of another shape" (run ~soil:(rows (fun _ _ -> 2) 3 3) ()) true false;
  check "slope of another shape" (run ~slope:(rows (fun _ _ -> 10_000) 2 3) ()) true false;
  check "a soil code that is not known" (run ~soil:(rows (fun _ _ -> 99) 2 2) ()) true false;
  check "no rain" (run ~rain:0 ()) true false;
  check "no pixel inside" (run ~value:(fun _ _ -> -1) ()) true true;
  sown "16 maps without a gap" (fun _ i -> usual i) (same 16 full);
  sown "a pixel without data in 2019 leaves both sides of all seasons" (fun j i -> if j = 2 && i = 0 then 0 else usual i) (same 16 less);
  sown "one without data in 2025 leaves the season of 2025 and no later one" (fun j i -> if j = 8 && i = 0 then 14 else usual i) (same 8 full @ [less] @ same 7 full);
  sown "one without data in 2032 leaves the season of 2032" (fun j i -> if j = 15 && i = 0 then 0 else usual i) (same 15 full @ [less]);
  sown "nothing sown in 2028" (fun j i -> if j = 11 then 9 else usual i) (same 11 full @ [[0; 24; 4; 4]] @ same 4 full);
  sown "no common land in any season" (fun j i -> if j = i then 0 else usual i) (same 16 [-1; -1; 0; 4]);
  sown "80 maps, the most, and nothing sown in the last year" (fun j i -> if j = 79 then 9 else usual i) (same 79 full @ [[0; 24; 4; 4]]);
  (* 50,000 pixels of the largest area, all with class 8, are 10,000 km2, the most of a year. *)
  let most = 100_000_000_000_000 in let a = run ~h:2 ~w:25_000 ~years:8 ~area:2_000_000_000 ~value:(fun _ _ -> 8) () in
  let ok = List.length a.dry.drought = 8 && List.for_all (fun (d : Season_join.drought) -> d.season.sown = 8 * most && d.season.usual = 8 * most) a.dry.drought
    && List.for_all (fun (c : Pixel_spec.compared) -> c.common = most && c.land_ = most) a.dry.compared in
  if not ok then incr bad; print_endline (if ok then "right 10,000 km2 of common land" else "WRONG 10,000 km2 of common land");
  exit (min !bad 1)
