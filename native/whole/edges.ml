(* Input that has to be refused, and what is still accepted beside it. *)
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
  exit !bad
