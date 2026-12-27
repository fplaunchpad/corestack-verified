(* Known answers. Ends with an error at the first that is wrong. *)
open Landforms_spec
open Landforms

let count = ref 0
let say name ok = if ok then incr count else (prerr_endline ("WRONG: " ^ name); exit 1)

let of_rows (a : int array array) : grid =
  let cell v : cell = if v = -1_000_000_000_000 || (-20_000_000_000 <= v && v <= 20_000_000_000) then v else failwith "number out of range" in
  let line r : line = let l = Iarray.of_array (Array.map cell r) in if Iarray.length l <= 40_000 then l else failwith "row too long" in
  let g = Iarray.of_array (Array.map line a) in
  if Iarray.length g <= 40_000 then g else failwith "too many rows"
let flat m n v : int array array = Array.make_matrix m n v
let near : annulus = { inner = 0; outer = 1 }
let far : annulus = { inner = 1; outer = 2 }
let fixed k = { small = near; large = far; clip = true; limit = Fixed k }
let get g r i = Ring.value g r i
let all_ones m n : grid = of_rows (flat m n 1)
let sizes m v : int iarray = Iarray.of_array (Array.make m v)

let ring_cells (k : annulus) =
  let g : grid = of_rows (flat 201 201 5) in
  ring_sum Cells g k 100 100

let run rule heights zone slopes =
  let heights : grid = of_rows heights in let zone : grid = of_rows zone in let slopes : grid = of_rows slopes in
  landforms rule { heights; zone; slopes }

let () =
  (* rings: the number of places *)
  say "ring 5 to 10" (ring_cells { inner = 5; outer = 10 } = 236);
  say "ring 62 to 67" (ring_cells { inner = 62; outer = 67 } = 2012);
  say "ring 0 to 1" (ring_cells near = 4); say "ring 1 to 2" (ring_cells far = 8);
  (* 5 is at a distance of exactly 5 in twelve places: they are in the inner circle *)
  say "on the circle" (Exact.within 5 3 4 && Exact.within 5 0 5 && not (Exact.within 5 1 5));

  (* a hill of 1 m on level ground: 100 cm above four neighbours at 0 *)
  let hill = flat 9 9 0 in hill.(4).(4) <- 100;
  let ones = flat 9 9 1 in
  let o = run (fixed 1000) hill ones (flat 9 9 0) in
  say "answered" (o.status = 0);
  say "the hill is 1 m above" (get o.small_position 4 4 = 1_000_000);
  say "beside the hill" (get o.small_position 4 3 = -250_000);
  say "the corner" (get o.small_position 0 0 = 0);
  say "a mountain" (get o.classes 4 4 = 11);

  (* level ground: every index is 0 *)
  let o = run (fixed 1000) (flat 9 9 700) ones (flat 9 9 0) in
  say "level ground is a plain" (get o.classes 4 4 = 5 && get o.small_position 4 4 = 0);
  let o = run { (fixed 300) with limit = Relief } (flat 9 9 700) ones (flat 9 9 2) in
  say "level ground: the limit is 3" (o.limit_used = 3000 && get o.classes 0 0 = 6);

  (* a missing height, a missing slope, outside *)
  let hole = flat 9 9 0 in hole.(4).(4) <- none (); let zone = flat 9 9 1 in zone.(0).(0) <- 0;
  let slopes = flat 9 9 0 in slopes.(8).(8) <- none (); slopes.(8).(0) <- 4; slopes.(8).(4) <- 3;
  let o = run (fixed 1000) hole zone slopes in
  say "no height" (get o.classes 4 4 = 14); say "outside" (get o.classes 0 0 = 15); say "no slope" (get o.classes 8 8 = 14);
  say "a slope that cannot be told" (get o.classes 8 0 = 13); say "steep" (get o.classes 8 4 = 8);

  (* rounding: a third of a centimetre, and halves *)
  let line h = run { (fixed 1000) with small = near } [| h |] [| Array.map (fun _ -> 1) h |] [| Array.map (fun _ -> 0) h |] in
  let o = line [| 0; 0; 1 |] in
  say "a half centimetre below" (get o.small_position 0 1 = -5_000);
  say "one place alone has no ring" (get (line [| 7 |]).small_position 0 0 = none () && get (line [| 7 |]).classes 0 0 = 14);
  say "-1/2 goes up" (Exact.is_above_mean 0 20_000 1 0 && not (Exact.is_above_mean 0 20_000 1 (-1)));

  (* only what is inside counts, unless the rings may see all *)
  let tall = [| [| 0; 0; 100_000 |] |] and zone = [| [| 1; 1; 0 |] |] and flat_ = [| [| 0; 0; 0 |] |] in
  say "clipped" (get (run (fixed 1000) tall zone flat_).small_position 0 1 = 0);
  say "seen" (get (run { (fixed 1000) with clip = false } tall zone flat_).small_position 0 1 = -500_000_000);

  (* the limit: 1 + deviation in metres = 10 gives 2, heights 0 and 18 m *)
  let relief a = (run { (fixed 300) with limit = Relief } [| a |] [| Array.map (fun _ -> 1) a |] [| Array.map (fun _ -> 0) a |]).limit_used in
  say "deviation 9 m" (relief [| 0; 1800 |] = 2000); say "a little more" (relief [| 0; 1802 |] = 1999);
  say "deviation 99 m" (relief [| 0; 19_800 |] = 1000); say "very high mountains" (relief [| 0; 1_000_000 |] = 300);

  (* slope: 1 in 1 is 45 degrees; the limits lie at 8.7488, 10.5104 and 36.3970 percent *)
  let slope rise ground = let g : grid = of_rows [| [| 0; 0; 0 |]; [| 0; 0; 2 * rise |]; [| 0; 0; 0 |] |] in
    let v = slope_level g (sizes 3 ground) (sizes 3 ground) 1 1 in v in
  say "45 degrees" (slope 3000 30_000 = 3); say "level" (slope 0 30_000 = 0);
  say "just below 5" (slope 87_488 10_000_000 = 0); say "just above 5" (slope 87_489 10_000_000 = 1);
  say "just below 6" (slope 105_104 10_000_000 = 1); say "just above 6" (slope 105_105 10_000_000 = 2);
  say "just below 20" (slope 363_970 10_000_000 = 2); say "just above 20" (slope 363_971 10_000_000 = 3);
  say "no neighbour" (let g : grid = all_ones 3 3 in slope_level g (sizes 3 1) (sizes 3 1) 0 1 = none ());

  (* refused: shapes, and pixels without a size *)
  say "another shape" ((run (fixed 1000) hill (flat 9 8 1) (flat 9 9 0)).status = 1);
  say "fewer rows" ((run (fixed 1000) hill (flat 8 9 1) (flat 9 9 0)).status = 1);
  let from h east south zone = from_elevation (fixed 1000) { ground = h; area = zone; east; south } in
  let h : grid = of_rows hill in let z : grid = all_ones 9 9 in
  let a = from h (sizes 9 30_000) (sizes 9 30_000) z in
  say "from elevation" (a.found.status = 0 && get a.found.classes 4 4 = 11 && get a.found.classes 0 0 = 14 && get a.slope_map 4 5 = 0);
  say "a pixel without a size" ((from h (sizes 9 0) (sizes 9 30_000) z).found.status = 1);
  say "a row without a size" ((from h (sizes 8 30_000) (sizes 9 30_000) z).found.status = 1);
  say "nothing at all" ((run (fixed 1000) [||] [||] [||]).status = 0);

  (* what is outside the zone and beyond its rings counts nowhere *)
  let small_zone = flat 15 15 0 in for r = 5 to 9 do for i = 5 to 9 do small_zone.(r).(i) <- 1 done done;
  let hills = Array.init 15 (fun r -> Array.init 15 (fun i -> (r * 7 + i * i * 3) mod 40)) in
  let far = Array.map Array.copy hills in
  for r = 0 to 14 do for i = 0 to 14 do if r < 3 || r > 11 || i < 3 || i > 11 then far.(r).(i) <- 1000 * ((r * 31 + i * 17) mod 7) done done;
  let near_edge = Array.map Array.copy hills in near_edge.(5).(4) <- 5000;
  let see clip h = let o = run { (fixed 1000) with clip } h small_zone (flat 15 15 0) in
    List.init 225 (fun k -> get o.classes (k / 15) (k mod 15)), Bigint.to_string o.small_sums.n, get o.small_position 4 5 in
  let a, n, beside = see false hills in
  say "mean and deviation are over the zone" (n = "25" && beside = none ());
  say "beyond the rings" (see false far = (a, n, beside)); say "on a ring" (see false near_edge <> (a, n, beside));
  say "with clip nothing outside counts" (see true near_edge = see true hills);

  (* what is accepted *)
  let h : grid = of_rows hill in
  say "the zone is 1 and no other number" (get (run (fixed 1000) hill (Array.map Array.copy (flat 9 9 2)) (flat 9 9 0)).classes 4 4 = 15);
  say "south of size 0" ((from h (sizes 9 30_000) (sizes 9 0) z).found.status = 1);
  say "a row too many" ((from h (sizes 10 30_000) (sizes 9 30_000) z).found.status = 1 && (from h (sizes 9 30_000) (sizes 10 30_000) z).found.status = 1);
  let refused = from h (sizes 9 30_000) (sizes 8 30_000) z in
  say "refused: no map" (Iarray.length refused.slope_map = 0 && Iarray.length refused.found.classes = 0 && Iarray.length refused.found.clipped = 0);
  say "slopes of another shape" ((run (fixed 1000) hill (flat 9 9 1) (flat 9 8 0)).status = 1 && (run (fixed 1000) hill (flat 9 9 1) (flat 8 9 0)).status = 1);
  let tall : grid = of_rows (flat 2_100 3 7) in let all : grid = all_ones 2_100 3 in
  say "2,100 rows" ((from tall (sizes 2_100 30_000) (sizes 2_100 30_000) all).found.status = 0);
  say "a zone without a pixel" ((run (fixed 1000) hill (flat 9 9 0) (flat 9 9 0)).status = 0);
  let low = flat 9 9 (-43_000) in low.(4).(4) <- -42_900;
  say "430 m below the sea" (get (run (fixed 1000) low (flat 9 9 1) (flat 9 9 0)).small_position 4 4 = 1_000_000);
  say "-1 km and 10 km" (is_height (-100_000) && not (is_height (-100_001)) && is_height 1_000_000 && not (is_height 1_000_001));

  (* two heights, 2 m apart, are one deviation below and above the mean *)
  let pair k = let o = run { (fixed k) with small = near; large = near } [| [| 0; 200 |] |] [| [| 1; 1 |] |] [| [| 0; 0 |] |] in
    get o.classes 0 0, get o.classes 0 1 in
  say "at the low limit" (pair 995 = (1, 11)); say "not at it" (pair 996 = (5, 11));
  say "at the high limit" (pair 1005 = (5, 11)); say "below it" (pair 1006 = (5, 5));

  (* slopes close to the angles *)
  let tilt dx e = slope_level (of_rows [| [| 0; 0; 0 |]; [| 0; 0; dx |]; [| 0; 0; 0 |] |]) (sizes 3 e) (sizes 3 e) 1 1 in
  say "4.99999 degrees" (tilt 1_000_000 57_150_384 = 0);
  say "undecided at 5" (tilt 25_429 1_453_274 = 4); say "undecided at 6" (tilt 17_780 845_827 = 4); say "undecided at 20" (tilt 260_844 3_583_315 = 4);

  (* the table of rule.md *)
  let row s l = List.map (landform s l) [0; 1; 2; 3; 4; none ()] in
  let same n = [n; n; n; n; n; n] in
  say "classes, low" (row Low Low = same 1 && row Low Middle = same 2 && row Low High = same 3);
  say "classes, middle" (row Middle Low = same 4 && row Middle Middle = [5; 6; 6; 8; 13; 14] && row Middle High = [7; 7; 8; 8; 13; 14]);
  say "classes, high" (row High Low = same 9 && row High Middle = same 10 && row High High = same 11);

  let l = { ground = h; area = z; east = sizes 9 30_000; south = sizes 9 30_000 } in
  let a = from_elevation (fixed 1000) l in
  (if a.found.status = 0 then
    let f = Handover.hand_over_from (fixed 1000) l a in
    say "handed over" (Terrain_zone.at f 4 4 = 11 && Terrain_zone.at f 0 0 = 14 && Terrain_zone.at f 9 0 = 15)
  else say "an answer" false);
  Printf.printf "%d checks\n" !count
