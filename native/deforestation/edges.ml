(* The 30 examples of section 9 the points that were left open, and the
   ends of the ranges of section 2, run by the proved code. *)
open Risk_spec

let failed = ref 0
let check name ok = if not ok then begin incr failed; print_endline ("WRONG  " ^ name) end

let array l : int iarray =
  let a = Array.of_list l in
  (Iarray.init : int -> local_ (int -> int) -> int iarray) (Array.length a) (fun i -> a.(i))

(* A pixel is [inside; division; s1; s2; s3; d1; d2; d3]. *)
let map ?(years = (2005, 2010, 2015)) ?(gap = 0) ?(ahead = 1) pixels : maps =
  let col k = array (List.map (fun p -> List.nth p k) pixels) in
  let year1, year2, year3 = years in
  { inside = col 0; division = col 1; s1 = col 2; s2 = col 3; s3 = col 4; d1 = col 5; d2 = col 6; d3 = col 7; year1; year2; year3; gap; ahead }

let risk (m : maps) : result =
  let n = Iarray.length m.inside in
  if Iarray.length m.division = n && Iarray.length m.s1 = n && Iarray.length m.s2 = n && Iarray.length m.s3 = n
     && Iarray.length m.d1 = n && Iarray.length m.d2 = n && Iarray.length m.d3 = n then Risk.risk m
  else failwith "columns"

let times n x = List.init n (fun _ -> x)
let whole m = match risk m with Risk w -> w | _ -> failwith "refused"
let spread (r : stage_result) = match r.answer with Spread p -> p | _ -> failwith "stage refused"
let numbers a = List.init (Iarray.length a) (fun i -> Values.get a i)

(* 1 to 5 *)
let () =
  List.iteri (fun k (s1, s3, was, gone) ->
    let one x = array [x] in
    check (Printf.sprintf "%d" (k + 1)) (counted (one 1) (one s1) (one s3) 0 = was && lost (one 1) (one s1) (one s3) 0 = gone))
    [1, 0, true, true; 1, 1, true, false; 1, -1, false, false; -1, 0, false, false; 0, 1, false, false]

(* 6 to 11 *)
let lost_at d = [1; 1; 1; -1; 0; d; 0; 0]
let () =
  check "6" (match risk (map [[1; 1; 1; 1; 1; 25; 25; 25]]) with No_loss -> true | _ -> false);
  List.iter (fun (name, l, far) ->
    check name ((whole (map (List.concat_map (fun (n, d) -> times n (lost_at d)) l))).threshold.far = far))
    ["7", [3, 40], 52; "8", [199, 25; 1, 50], 37; "9", [198, 25; 2, 50], 62; "10", [90, 25; 9, 50; 1, 100], 112; "11", [35, 25; 164, 50; 1, 80], 62]

(* 12 to 14, and the 29 limits for N = 137 *)
let () =
  List.iter (fun (name, far, l) -> List.iter (fun (d, c) -> check (Printf.sprintf "%s: %d" name d) (class_of far d = c)) l)
    ["12", 137, [25, 30; 26, 30; 35, 25; 50, 19; 55, 17; 100, 7; 129, 3; 130, 2; 136, 2; 137, 1; 138, 1];
     "13", 1000, [25, 30; 35, 28; 50, 25; 55, 24; 70, 22; 100, 20; 125, 18; 999, 2; 1000, 1; 5000, 1];
     "14", 37, [25, 30; 26, 28; 30, 17; 35, 6; 36, 4; 37, 1]];
  let limits = [130; 122; 115; 109; 103; 97; 91; 86; 81; 77; 72; 68; 64; 61; 57; 54; 51; 48; 45; 43; 40; 38; 36; 34; 32; 30; 29; 27; 25] in
  List.iteri (fun k d -> check (Printf.sprintf "limit %d" (k + 1)) (reaches 137 (k + 1) d && not (reaches 137 (k + 1) (d - 1)))) limits

(* 15 to 19: the test stage of a map with N = 137, no loss after the second year, and one more pixel in the region asked for *)
let rates gap cls_distance division =
  let fit n l d g = times l [1; g; 1; 0; -1; d; 0; 0] @ times (n - l) [1; g; 1; 1; -1; d; d; 0] in
  let m = map ~gap (lost_at 25 :: times 199 (lost_at 130) @ fit 10 1 110 1 @ fit 30 3 110 2 @ fit 10 8 86 1 @ [[1; division; 0; 1; -1; 0; cls_distance; 0]]) in
  let w = whole m in
  check "N of 15 to 19" (w.threshold.far = 137);
  check "table of 15 to 19" (List.map (fun (e : entry) -> e.cls, e.div, e.losses, e.counted) w.test.fitted = [5, 1, 1, 10; 5, 2, 3, 30; 9, 1, 8, 10]);
  match w.test.answer with
  | No_rate -> None
  | No_room -> failwith "no room"
  | Spread p ->
    let c = class_of 137 cls_distance in
    Some (List.concat_map (fun o -> if o.o_class = c && o.o_division = division then [o.o_origin; o.o_lost; o.o_counted] else []) p.outcomes)
let () =
  List.iter (fun (name, d, c, g, a0, a1, a2) ->
    check (name ^ " class") (class_of 137 d = c);
    check (name ^ " gap 0") (rates 0 d g = a0); check (name ^ " gap 1") (rates 1 d g = a1); check (name ^ " gap 2") (rates 2 d g = a2))
    [ "15", 110, 5, 3, Some [5; 4; 40], Some [5; 4; 40], Some [5; 4; 40];
      "16", 105, 6, 1, None, Some [5; 4; 40], Some [9; 8; 10];
      "17", 100, 7, 1, None, Some [9; 8; 10], Some [9; 8; 10];
      "18", 125, 3, 1, None, Some [5; 4; 40], Some [5; 4; 40];
      "19", 75, 12, 1, None, Some [9; 8; 10], Some [9; 8; 10] ]

(* 20 to 28: the densities of a list of regions, or nothing when there is no room *)
let spread_over (p : share list) t =
  if 0 <= t && Spreading.fair p && Bigint.compare (Bigint.of_int t) (room p) <= 0 then begin
    let x = Spreading.level p t in
    let d = List.map (fun (h : share) -> let l = h.l in if 0 <= l then Spreading.density x l h.a else -1) p in
    Some (d, t - List.fold_left2 (fun s (h : share) d -> s + h.n * d) 0 p d)
  end else None
let () =
  let full = 625_000_000 in
  let two = [{ n = 10; l = 1; a = 10 }; { n = 10; l = 5; a = 10 }] in
  List.iter (fun (name, p, t, answer) -> check name (spread_over p t = answer))
    [ "20", two, 2_000_000_000, Some ([33_333_333; 166_666_666], 10);
      "21", two, 7_500_000_000, Some ([125_000_000; full], 0);
      "22", two, 8_000_000_000, Some ([175_000_000; full], 0);
      "23", two, 12_500_000_000, Some ([full; full], 0);
      "24", two, 12_500_000_001, None;
      "25", [{ n = 10; l = 0; a = 10 }; { n = 10; l = 5; a = 10 }], 7_000_000_000, None;
      "26", [{ n = 10; l = 0; a = 10 }; { n = 10; l = 0; a = 10 }], 0, Some ([0; 0], 0);
      "27", [{ n = 10; l = 1; a = 100 }; { n = 10; l = 3; a = 100 }; { n = 10; l = 1; a = 10 }; { n = 10; l = 5; a = 10 }], 22_000_000_000,
        Some ([325_000_000; full; full; full], 0);
      "28", [{ n = 3; l = 1; a = 3 }; { n = 4; l = 2; a = 7 }], 1_000_000_000, Some ([155_555_555; 133_333_333], 3) ]

(* 29 *)
let () = check "29" ((whole (map ~years:(2000, 2001, 2003) (times 7 (lost_at 25)))).application.total = 1_458_333_333)

(* 30, with pixel 9 as given and not known *)
let small s9 =
  let s1 = [1; 1; 1; 1; 1; 1; 1; 1; 1; 1; 0; 0] and d1 = [25; 25; 25; 25; 50; 50; 50; 50; 100; 100; 0; 0] in
  let s3 = [0; 0; 1; 1; 0; 1; 1; 1; s9; 1; 0; 1] and d3 = [0; 0; 25; 25; 0; 25; 50; 50; 75; 100; 0; 25] in
  whole (map (List.init 12 (fun i -> [1; 1; List.nth s1 i; -1; List.nth s3 i; List.nth d1 i; -7; List.nth d3 i])))
let () =
  let a = 37_500_000 and b = 18_750_000 in
  List.iter (fun (name, s9, d9, n1) ->
    let w = small s9 in
    let p = spread w.application in
    check (name ^ " N") (w.threshold.far = 62);
    check (name ^ " table") (List.map (fun (e : entry) -> e.cls, e.div, e.losses, e.counted) w.application.fitted = [1, 1, 0, n1; 8, 1, 1, 4; 30, 1, 2, 4]);
    check (name ^ " T") (w.application.total = 187_500_000 && p.rest = 0);
    check (name ^ " densities") (numbers p.densities = [0; 0; a; a; 0; a; b; b; d9; 0; 0; a]))
    ["30", 1, 0, 2; "30, pixel 9 not known", -1, -1, 1]

(* The points that were left open *)
let () =
  let status (r : stage_result) = match r.answer with No_rate -> 3 | No_room -> 4 | Spread _ -> 0 in
  (* 1: T = 0 and a region without a rate. Nothing is counted from the first year to the second. *)
  let w = whole (map ~gap:1 [lost_at 25; [1; 1; 0; 1; 1; 0; 25; 25]]) in
  check "point 1" (w.test.total = 0 && status w.test = 3);
  (* 2: no region, with T = 0 and with T above 0 *)
  let w = whole (map [lost_at 25]) in
  check "point 2" (status w.test = 0 && status w.application = 4 && w.application.asked = []);
  check "point 3" (match risk (map [[0; 1; 1; 1; 0; 25; 25; 0]]) with No_loss -> true | _ -> false);
  check "point 4" (match risk (map ~years:(min_int, min_int + 1, min_int + 100) [lost_at 25]) with Risk _ -> true | _ -> false);
  check "years too far" (match risk (map ~years:(min_int, 0, max_int) [lost_at 25]) with Bad_input -> true | _ -> false);
  check "point 5" (match risk (map [[1; 1; 1; -1; 0; 25; 123_456_789; 0]; [0; -5; 9; 9; 9; -1; -1; -1]]) with Risk _ -> true | _ -> false);
  check "no pixel" (match risk (map []) with Bad_input -> true | _ -> false)

(* Section 2: both ends of every range, and the first number beyond. No law can say that these
   numbers are the right ones. *)
let () =
  let status m = match risk m with Bad_input -> 1 | No_loss -> 2 | Risk _ -> 0 in
  let lost = lost_at 25 in
  let expect name good l = List.iter (fun (v, m) -> check (Printf.sprintf "%s %d" name v) (status m = if good then 0 else 1)) l in
  let each values f = List.map (fun v -> v, f v) values in
  let with_place k v = map [lost; List.mapi (fun j x -> if j = k then v else x) [1; 7; 1; 1; 1; 30; 30; 30]] in
  let without_forest k v = map [lost; List.mapi (fun j x -> if j = k then v else if j = k - 3 then 0 else x) [1; 7; 1; 1; 1; 30; 30; 30]] in
  expect "gap" true (each [0; 1; 2] (fun gap -> map ~gap [lost])); expect "gap" false (each [-1; 3] (fun gap -> map ~gap [lost]));
  expect "ahead" true (each [1; 100] (fun ahead -> map ~ahead [lost])); expect "ahead" false (each [-1; 0; 101] (fun ahead -> map ~ahead [lost]));
  expect "third year" true (each [2002; 2100] (fun y -> map ~years:(2000, 2001, y) [lost])); expect "third year" false (each [2001; 2101] (fun y -> map ~years:(2000, 2001, y) [lost]));
  expect "second year" false (each [1999; 2000] (fun y -> map ~years:(2000, y, 2010) [lost]));
  expect "division" true (each [0; 999] (with_place 1)); expect "division" false (each [-1; 1000] (with_place 1));
  expect "inside" false (each [-1; 2] (with_place 0));
  List.iter (fun k ->
    expect (Printf.sprintf "distance %d" (k - 4)) true (each [25; 100_000] (with_place k)); expect (Printf.sprintf "distance %d" (k - 4)) false (each [0; 24; 100_001] (with_place k));
    expect (Printf.sprintf "distance %d without forest" (k - 4)) true (each [0] (without_forest k));
    expect (Printf.sprintf "distance %d without forest" (k - 4)) false (each [-1; 25] (without_forest k))) [5; 6; 7];
  List.iter (fun k -> expect (Printf.sprintf "state %d" (k - 1)) true (each [-1] (with_place k)); expect (Printf.sprintf "state %d" (k - 1)) false (each [-2; 2] (with_place k))) [2; 3; 4];
  (* The most pixels, all outside, so that there is no loss. *)
  let many n =
    let a = (Iarray.init : int -> local_ (int -> int) -> int iarray) n (fun _ -> 0) in
    { inside = a; division = a; s1 = a; s2 = a; s3 = a; d1 = a; d2 = a; d3 = a; year1 = 1; year2 = 2; year3 = 3; gap = 0; ahead = 1 } in
  check "most pixels" (status (many 16_777_216) = 2); check "one pixel too many" (status (many 16_777_217) = 1)

let () = if !failed > 0 then exit 1 else print_endline "edges: the 30 examples, the open points and the ends of the ranges agree"
