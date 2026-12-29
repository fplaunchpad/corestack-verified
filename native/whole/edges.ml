(* Input that has to be refused, what is still accepted beside it, and the area sown in seasons to 2032. *)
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
let usual i = 8 + i mod 3
let same n v = List.init n (fun _ -> v)
let full = [24; 24; 4; 4] and less = [16; 16; 3; 4]
let () =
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
  exit (min !bad 1)
