(* The 30 examples of section 9 and the points that were left open, run by the proved code. *)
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
  { inside = col 0; division = col 1; s1 = col 2; s2 = col 3; s3 = col 4; d1 = col 5; d2 = col 6; d3 = col 7; year1 = Bigint.of_int year1; year2 = Bigint.of_int year2; year3 = Bigint.of_int year3; gap; ahead }

let risk (m : maps) : result =
  let n = Iarray.length m.inside in
  if Iarray.length m.division = n && Iarray.length m.s1 = n && Iarray.length m.s2 = n && Iarray.length m.s3 = n
     && Iarray.length m.d1 = n && Iarray.length m.d2 = n && Iarray.length m.d3 = n then Risk.risk (Program.space ()) m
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

(* {1 The limits of section 2}  Both sides of each. *)
let () =
  let given ?years ?gap ?ahead name pixels right = check name ((match risk (map ?years ?gap ?ahead pixels) with Bad_input -> false | _ -> true) = right) in
  let pixel ?(inside = 1) ?(division = 1) s d k =
    (* year [k] has the state and distance asked for, the others have forest at 25 m *)
    let at j = if j = k then s, d else 1, 25 in
    [[inside; division; fst (at 1); fst (at 2); fst (at 3); snd (at 1); snd (at 2); snd (at 3)]] in
  List.iter (fun k ->
    List.iter (fun (s, d, right) -> given (Printf.sprintf "year %d: state %d at %d" k s d) (pixel s d k) right)
      [1, 24, false; 1, 25, true; 1, 100_000, true; 1, 100_001, false; 1, 0, false; 0, 0, true; 0, 1, false; 0, -1, false; 0, 25, false;
       -1, 0, true; -1, 7, true; -1, -7, true; -2, 0, false; 2, 25, false]) [1; 2; 3];
  List.iter (fun (g, right) -> given (Printf.sprintf "division %d" g) (pixel ~division:g 1 25 1) right) [-1, false; 0, true; 999, true; 1000, false];
  List.iter (fun (v, right) -> given (Printf.sprintf "inside %d" v) (pixel ~inside:v 1 25 1) right) [-1, false; 0, true; 1, true; 2, false];
  List.iter (fun (a, b, c, right) -> given ~years:(a, b, c) (Printf.sprintf "years %d %d %d" a b c) (pixel 1 25 1) right)
    [2000, 2001, 2100, true; 2000, 2099, 2100, true; 2000, 2001, 2101, false; 2000, 2000, 2001, false; 2000, 2001, 2001, false; 2001, 2000, 2002, false; 0, 1, 2, true];
  List.iter (fun (gap, right) -> given ~gap (Printf.sprintf "gap %d" gap) (pixel 1 25 1) right) [-1, false; 0, true; 1, true; 2, true; 3, false];
  List.iter (fun (ahead, right) -> given ~ahead (Printf.sprintf "ahead %d" ahead) (pixel 1 25 1) right) [0, false; 1, true; 51, true; 100, true; 101, false];
  (* 16,777,216 pixels, all outside, and one more. All columns are the same array. *)
  let outside n =
    let c = Fill.blank n 0 in
    let y = Bigint.of_int in
    risk { inside = c; division = c; s1 = c; s2 = c; s3 = c; d1 = c; d2 = c; d3 = c; year1 = y 1; year2 = y 2; year3 = y 3; gap = 0; ahead = 1 } in
  check "16,777,216 pixels" (match outside 16_777_216 with No_loss -> true | _ -> false);
  check "16,777,217 pixels" (match outside 16_777_217 with Bad_input -> true | _ -> false)

(* {1 More of the numbers that both descriptions have} *)

(* 99.5% of 1,000 losses are 995; a bin is 25 m wide, and N lies 12 m above its lower end *)
let () =
  List.iter (fun (name, l, far) ->
    check name ((whole (map (List.concat_map (fun (n, d) -> times n (lost_at d)) l))).threshold.far = far))
    ["995 of 1,000", [995, 25; 5, 50], 37; "994 of 1,000", [994, 25; 6, 50], 62; "25 m further", [9, 40; 1, 64], 52; "a bin further", [9, 40; 1, 65], 77;
     "far away", [1, 25; 1, 50_000], 50_012; "at the end", [1, 25; 1, 100_000], 100_012]

(* 625,000,000 = 25,000 * 25,000 for one pixel, and [ahead] = 6 of 10 years *)
let () =
  let w = whole (map ~ahead:6 [lost_at 25; [1; 1; 1; 1; 0; 25; 25; 0]]) in
  check "one pixel in the second period" (w.test.total = 625_000_000);
  check "two pixels, 6 of 10 years" (w.application.total = 750_000_000);
  let w = whole (map ~years:(2000, 2001, 2007) ~ahead:3 [lost_at 25]) in
  check "3 of 7 years, rounded down at the end" (w.application.total = 267_857_142)

let () = if !failed > 0 then exit 1 else print_endline "edges: the 30 examples, the open points and the limits agree"
