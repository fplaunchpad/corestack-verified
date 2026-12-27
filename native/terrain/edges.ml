(* Small and large made-up watersheds with a known answer: limits, ties, refusals, empty input and
   sizes that would show a stack overflow. Each check prints a line when it is wrong. *)
open Terrain_spec
open Terrain_zone
open Terrain_labels

let bad = ref 0 and done_ = ref 0
let check name ok = incr done_; if not ok then begin incr bad; Printf.printf "WRONG %s\n" name end

let grid h w (f : int -> int -> int) : Zone.rows =
  Input.rows h (fun r -> Input.row w (fun i -> f r i <> 15) (fun i -> f r i))
let same_area h a : Zone.areas = Input.areas h (fun _ -> a)
let list l = Iarray.of_list l
let table l : points = Iarray.of_list (List.map Iarray.of_list l)

(* All pixels of [h] rows of [w] have the landform [l] and the classes [a], [b] and [c]. *)
let plain ?(l = 5) ?(px = 1_000_000_000) h w (a, b, c) : maps =
  let forms : Zone.rows = grid h w (fun _ _ -> l) in
  let ground : Zone.areas = same_area h px in
  let one v : Zone.rows = grid h w (fun _ _ -> v) in
  { forms; forms_ground = ground; relief = forms; a = one a; b = one b; c = one c; ground }

let centres = { of_terrain = table [[0; 10_000; 0; 0; 0]; [10_000; 0; 0; 0; 0]];
  of_plains = table [[10_000; 0; 0; 0; 0; 0; 0]; [0; 10_000; 0; 0; 0; 0; 0]];
  of_slopes = table [[10_000; 0; 0]; [0; 0; 10_000]]; with_plains = list [0]; with_slopes = list [1] }
let rule = { tie = Lowest; own = false; empty = true; least = 0 }
let go ?(r = rule) ?(c = centres) ?(size = 1) m = terrain_labels r c m size

let all_minus a n = Iarray.length a = n && List.for_all (( = ) (-1)) (Iarray.to_list a)
let empty_figures n (f : figures) = all_minus f.parts n && all_minus f.shares n
  && f.whole = -1 && f.total = -1 && f.label = -1 && f.gap = -1 && f.slack = -1 && not f.safe
let refused name o =
  check name (o.status = 1 && empty_figures 5 o.terrain && empty_figures 7 o.plains && empty_figures 7 o.slopes
    && Iarray.length o.plains_zone = 0 && Iarray.length o.slopes_zone = 0)
let labels o = o.status, o.terrain.label, o.plains.label, o.slopes.label
let share f i = List.nth (Iarray.to_list f.shares) i

let () =
  let m = plain 2 3 (10, 10, 7) in
  let o = go m in
  check "plains with two crops" (labels o = (0, 0, 1, -1) && share o.plains 1 = 10_000
    && o.plains.total = 6_000_000_000);
  check "far from the other centre" (o.plains.gap = 200_000_000 && o.plains.safe);
  let o = go (plain ~l:6 2 3 (6, 6, 7)) in
  check "slopes with trees" (labels o = (0, 1, -1, 1) && share o.slopes 5 = 10_000);
  (* The least area *)
  let r = { rule with least = 1_000 } in
  check "at the least area" (labels (go ~r ~size:1_000 m) = (0, 0, -1, -1)
    && share (go ~r ~size:1_000 m).plains 1 = 10_000);
  check "just above it" (labels (go ~r ~size:1_001 m) = (0, 0, 1, -1));
  (* A tie of three years: 7 barren, 10 two crops, 12 shrub *)
  let three = plain 2 3 (10, 12, 7) in
  let last = go ~r:{ rule with tie = Latest } (plain 2 3 (7, 10, 12)) in
  check "the latest, not the smallest" (share last.plains 2 = 10_000 && share last.plains 0 = 0);
  let kind tie = let o = go ~r:{ rule with tie } three in List.map (share o.plains) [0; 1; 2], o.plains.whole in
  check "the smallest" (kind Lowest = ([10_000; 0; 0], 6_000_000_000));
  check "the latest" (kind Latest = ([10_000; 0; 0], 6_000_000_000));
  check "none, and in the divisor" (kind Nothing = ([0; 0; 0], 6_000_000_000));
  let early = go ~r:{ rule with tie = Latest } (plain 2 3 (10, 12, 255)) in
  check "the latest with data" (share early.plains 2 = 10_000);
  (* No class in any year *)
  let gaps empty = labels (go ~r:{ rule with empty } (plain 2 3 (255, 0, 14))) and w empty = (go ~r:{ rule with empty } (plain 2 3 (255, 0, 14))).plains.whole in
  check "no class, counted" (gaps true = (0, 0, 0, -1) && w true = 6_000_000_000);
  check "no class, left out" (gaps false = (0, 0, -1, -1) && w false = 0);
  let half = { m with relief = grid 2 3 (fun r _ -> if r = 0 then 5 else 6); a = grid 2 3 (fun r _
    -> if r = 0 then 10 else 255);
    b = grid 2 3 (fun r _ -> if r = 0 then 10 else 255); c = grid 2 3 (fun r _ -> if r = 0 then 10 else 255) } in
  let s own empty = let o = go ~r:{ rule with own; empty } half in o.plains.whole, share o.plains 1 in
  check "the other side without a class" (s false true = (6_000_000_000, 5_000)
    && s false false = (3_000_000_000, 10_000)
    && s true true = (3_000_000_000, 10_000));
  (* Equally near centres, one centre, a hundred *)
  let equal = { centres with of_plains = table [[0; 0; 0; 0; 0; 0; 10_000]; [0; 10_000; 0; 0; 0; 0; 0]; [0; 10_000;
    0; 0; 0; 0; 0]] } in
  let o = go ~c:equal m in
  check "the first of equals" (o.plains.label = 1 && o.plains.gap = 0 && not o.plains.safe);
  let one = { centres with of_plains = table [[0; 0; 0; 0; 0; 0; 10_000]] } in
  let o = go ~c:one m in
  check "one centre" (o.plains.label = 0 && o.plains.gap = -1 && o.plains.slack = -1 && o.plains.safe);
  let many n = { centres with of_plains = table (List.init n (fun k -> [0; 9_000 + k; 0; 0; 0; 0; 0])) } in
  check "a hundred centres" ((go ~c:(many 100) m).plains.label = 99);
  (* A terrain label that rounding can change decides whether a side gets a label. *)
  let near = [| 6; 6; 6; 6; 6; 6; 5; 5; 7; 7; 7; 7; 7; 7; 7; 7; 7; 4; 4; 4; 4; 4; 4; 8; 8; 8 |] in
  let forms : Zone.rows = grid 26 1 (fun r _ -> near.(r)) and trees : Zone.rows = grid 26 1 (fun _ _ -> 6) in
  let ground : Zone.areas = same_area 26 9_000_000 in
  let close = { forms; forms_ground = ground; relief = forms; a = trees; b = trees; c = trees; ground } in
  let real = { of_terrain = table [[3626; 2104; 1216; 1739; 1315]; [917; 8430; 352; 217; 83]; [850; 105; 2376; 3799; 2869];
      [2230; 5612; 851; 731; 575]]; of_plains = table [[214; 754; 947; 3572; 939; 2153; 411]; [69; 1416; 254; 673; 90; 4746; 867];
      [79; 3987; 244; 758; 44; 2431; 1148]]; of_slopes = table [[17; 78; 1824]; [0; 0; 5614]];
    with_plains = list [0; 1; 3]; with_slopes = list [0; 3] } in
  let flags o = o.terrain.safe, o.plains.safe, o.slopes.safe in
  let o = go ~c:real close in
  check "nothing is safe when the terrain is not" (o.status = 0 && o.terrain.gap < o.terrain.slack && flags o = (false, false, false)
    && (o.plains.label < 0) = (o.terrain.label = 2));
  let o = go ~c:{ real with with_plains = list []; with_slopes = list [0; 1; 2; 3] } close in
  check "no label is not safe either" (o.plains.label = -1 && o.slopes.label >= 0 && flags o = (false, false, false));
  let o = go ~r:{ rule with least = 1 } ~c:real close in
  check "too small is safe" (o.plains.label = -1 && o.slopes.label = -1 && flags o = (false, true, true));
  check "no label is safe with a safe terrain" (let o = go m in o.slopes.label = -1 && flags o = (true, true, true));
  (* A zone with a wrong code *)
  let p : Zone.rows = fill Plains Lowest m and s : Zone.rows = fill Slopes Lowest m in
  let wrong : Zone.rows = grid 2 3 (fun r i -> if r = 1 && i = 2 then 7 else 2) in
  check "zones that are right" ((labels_from rule centres m 1 p s).status = 0);
  check "a zone that is wrong" (let o = labels_from rule centres m 1 wrong s in o.status = 2 && empty_figures 5 o.terrain
    && empty_figures 7 o.plains && empty_figures 7 o.slopes);
  check "a zone with a row less" ((labels_from rule centres m 1 p (grid 1 3 (fun _ _ -> 9))).status = 2);
  (* Refusals *)
  refused "-1 on a list" (go ~c:{ centres with with_plains = list [0; -1] } m);
  refused "a label that is not in the table" (go ~c:{ centres with with_slopes = list [2; 0] } m);
  refused "101 centres" (go ~c:(many 101) m);
  refused "no centre" (go ~c:{ centres with of_terrain = table [] } m);
  refused "a coordinate too few" (go ~c:{ centres with of_slopes = table [[0; 0; 0]; [0; 0]] } m);
  refused "a coordinate above 10,000" (go ~c:{ centres with of_slopes = table [[0; 0; 0]; [0; 0; 10_001]] } m);
  refused "a coordinate below 0" (go ~c:{ centres with of_terrain = table [[0; 0; 0; 0; -1]] } m);
  refused "a year with a row less" (go { m with b = grid 1 3 (fun _ _ -> 10) });
  refused "a year with a longer row" (go { m with c = grid 2 4 (fun _ _ -> 10) });
  refused "a year with another outline" (go { m with a = grid 2 3 (fun r i -> if r = 1 && i = 2 then 15 else 10) });
  refused "landforms with another outline" (go { m with relief = grid 2 3 (fun r i -> if r = 0 && i = 0 then 15
    else 5) });
  refused "an area less than rows" (go { m with ground = same_area 1 5 });
  refused "an area more than rows of landforms" (go { m with forms_ground = same_area 3 5 });
  (* Empty input *)
  let nothing = plain 0 0 (1, 1, 1) in
  let o = go nothing in
  check "no rows" (labels o = (0, -1, -1, -1) && o.terrain.whole = 0 && o.terrain.total = 0
    && all_minus o.terrain.shares 5 && all_minus o.plains.shares 7);
  check "rows without pixels" (labels (go (plain 5 0 (1, 1, 1))) = (0, -1, -1, -1));
  let o = go (plain ~l:15 3 3 (15, 15, 15)) in
  check "all outside" (labels o = (0, -1, -1, -1) && o.plains.total = 0);
  let o = go (plain ~l:255 3 3 (10, 10, 10)) in
  check "no landform" (labels o = (0, -1, -1, -1) && o.terrain.whole = 0 && o.terrain.total = 9_000_000_000);
  check "pixels without ground" (labels (go (plain ~px:0 3 3 (10, 10, 10))) = (0, -1, -1, -1));
  (* The maps of the terrain and of the land cover are separate. *)
  let o = go { m with forms = grid 1 1 (fun _ _ -> 6); forms_ground = same_area 1 7 } in
  check "terrain from another map" (labels o = (0, 1, -1, 0) && o.terrain.total = 7 && share o.plains 1 = 10_000);
  (* The largest sizes *)
  let o = go (plain ~px:2_000_000_000 5 40_000 (10, 10, 10)) in
  check "40,000 square kilometres, in the longest rows" (labels o = (0, 0, 1, -1)
    && o.plains.total = 400_000_000_000_000 && share o.plains 1 = 10_000);
  let row : Zone.row = Input.row 40_000 (fun _ -> true) (fun _ -> 5) in
  let over = plain ~px:2_000_000_000 5 40_000 (10, 10, 10) in
  refused "a square centimetre more, landforms" (go { over with forms = Input.rows 6 (fun r -> if r < 5 then row
    else Input.row 1 (fun _ -> true) (fun _ -> 5));
    forms_ground = Input.areas 6 (fun r -> if r < 5 then 2_000_000_000 else 1) });
  refused "too much ground, land cover" (go { (plain ~px:2_000_000_000 6 40_000 (10, 10, 10)) with forms = grid 1 1 (fun _ _ -> 5); forms_ground = same_area 1 1 });
  let o = go (plain ~px:1_000_000_000 40_000 10 (10, 10, 10)) in
  check "the most rows" (labels o = (0, 0, 1, -1) && o.plains.total = 400_000_000_000_000);
  let o = go (plain ~px:1_000_000 4_000 4_000 (10, 10, 10)) in
  check "16 million pixels" (labels o = (0, 0, 1, -1));
  let fails f = match f () with exception Failure _ -> true | _ -> false in
  check "a row too long" (fails (fun () -> Input.row 40_001 (fun _ -> true) (fun _ -> 5)));
  check "too many rows" (fails (fun () -> grid 40_001 1 (fun _ _ -> 5)));
  check "a pixel too large" (fails (fun () -> same_area 1 2_000_000_001));
  Printf.printf "%d of %d checks right\n" (!done_ - !bad) !done_;
  exit (min 1 !bad)
