(* The 47 examples of section 15 of the rule, and the edges of what is accepted. Each is a text for the proved program and
   the lines that it has to give. The unit is 10^-12 degree, so [u] is 10^10. Tests, not proofs. *)
let u = 10_000_000_000
let failed = ref 0 and done_ = ref 0
let run text =
  let back = ref [] in String.iter (fun c -> back := Char.code c :: !back) text;
  let out = String.concat "" (List.map (fun c -> String.make 1 (Char.chr c)) (Program.run !back).written_text) in
  match List.rev (String.split_on_char '\n' out) with "" :: l -> List.rev l | _ -> ["no line feed at the end"]
(* The lines that are wanted are among those that are given, or with [all] they are all. *)
let check ?(all = false) name text wanted =
  incr done_; let got = run text in
  if not (if all then got = wanted else List.for_all (fun w -> List.mem w got) wanted) then begin
    incr failed; Printf.printf "example %s: wanted\n  %s\ngot\n  %s\n" name (String.concat "\n  " wanted) (String.concat "\n  " got) end
let absent name text word =
  incr done_; if List.exists (fun l -> List.mem word (String.split_on_char ' ' l)) (run text) then begin incr failed; Printf.printf "example %s: %s is there\n" name word end

(* {1 Shapes}  In 10^-12 degrees; [w a b] is the part from a to b of the width of W, in 10^-10 of it. *)
let ring l = "ring " ^ String.concat " " (List.map (fun (x, y) -> Printf.sprintf "%d %d" x y) l)
let box x0 y0 x1 y1 = ring [(x0, y0); (x1, y0); (x1, y1); (x0, y1)]
let d n thousandth = n * 1_000_000_000_000 + thousandth * 1_000_000_000
let x0 = d 78 0 and x1 = d 78 10 and y0 = d 13 1 and y1 = d 13 9
let width a = x0 + a
let one = 10_000_000_000
let w a b = box (width a) y0 (width b) y1
let whole = w 0 one
let part l = "part " ^ String.concat " " l
let polygon k parts = Printf.sprintf "polygon %d %s" k (String.concat " " parts)
let shape parts = "shape " ^ String.concat " " parts
let ask ?(surface = "steps") name layer shapes maps = String.concat " " ([name; surface; string_of_int u] @ layer @ shapes @ maps)
let the_w = [shape [part [whole]]]
let p k a b = polygon k [part [w a b]]
let shares ?surface layer = ask ?surface "shares" layer the_w []
let key ?(n = 1) k a s = Printf.sprintf "%d key %d %d %d" n k a s
let a_w = 9_601_188_456

let () =
  let meets_not name l = absent name (shares l) "key" in
  check "1" (shares [p 1 0 one]) ["1 area 9601188456"; key 1 a_w 1_000_000; "1 open 0"; "1 double 0"] ~all:true;
  check "2" (shares [p 1 0 (one / 2)]) [key 1 4_800_594_228 500_000];
  meets_not "3" [p 1 one (2 * one)];
  meets_not "4" [polygon 1 [part [box x1 y1 (d 78 20) (d 13 20)]]];
  check "5" (shares [polygon 1 [part [whole; w (one / 4) (3 * one / 4)]]]) [key 1 4_800_594_228 500_000];
  meets_not "6" [polygon 1 [part [box (d 77 0) (d 12 0) (d 79 0) (d 14 0); whole]]];
  check "7" (shares [polygon 1 [part [w 0 (one / 2)]; part [w (one / 4) (3 * one / 4)]]]) [key 1 7_200_891_342 750_000];
  check "8" (shares [polygon 1 [part [ring [(x0, y0); (x1, y1); (x1, y0); (x0, y1)]]]]) [key 1 4_800_594_228 500_000];
  let half = [(x0, y0); (width (one / 2), y0); (width (one / 2), y1); (x0, y1)] in
  meets_not "9" [polygon 1 [part [ring (half @ half)]]];
  check "10" (shares [polygon 1 [part [ring [(x0, y0); (x1, y0); (x1, y1)]]]]) [key 1 4_800_594_228 500_000];
  meets_not "11" [polygon 1 [part [ring [(x0, y0); (x1, y1)]]]];
  let m = width (one / 2) in
  check "12" (ask "shares" [polygon 1 [part [ring [(x0, y1); (x1, y1); (m, y0)]]]] [shape [part [ring [(x0, y0); (x1, y0); (m, y1)]]]] [])
    ["1 area 4800594228"; key 1 2_400_297_114 500_000];
  let y a b = box x0 (d 12 a) x1 (d 13 b) in
  let halves = [polygon 1 [part [box x0 (d 12 995) x1 (d 13 0)]]; polygon 2 [part [box x0 (d 13 0) x1 (d 13 5)]]] in
  check "13" (ask "shares" halves [shape [part [y 995 5]]] []) ["1 area 12001721220"; key 1 6_000_978_435 500_010; key 2 6_000_742_785 499_990];
  check "13, degrees" (ask ~surface:"degrees" "shares" halves [shape [part [y 995 5]]] []) ["1 area -"; "1 key 1 - 500000"; "1 key 2 - 500000"];
  let t n = n * (one / 10) in
  check "14" (shares [p 1 0 (t 5); p 2 (t 5) (t 9)]) ["1 open 100000"; "1 key 1 4800594228 500000"; "1 key 2 3840475382 400000"];
  check "15" (shares [p 1 0 (t 6); p 2 (t 4) one]) ["1 key 1 5760713074 600000"; "1 key 2 5760713074 600000"; "1 open 0"; "1 double 200000"];
  let l16 = [p 7 0 (t 3); p 7 (t 7) one; p 3 (t 4) (t 6)] in
  check "16" (shares l16) ["1 key 3 1920237691 200000"; "1 key 7 5760713074 600000"; "1 open 200000"];
  let largest ?(enough = "0 1") l = ask ("largest " ^ enough) l the_w [] in
  check "16, largest" (largest l16) ["1 largest 7 5760713074 600000"; "1 tie no"; "1 enough yes"] ~all:true;
  check "17" (largest [p 9 0 (t 5); p 4 (t 5) one]) ["1 largest 4 4800594228 500000"; "1 tie yes"];
  check "18" (largest [p 4 0 4_999_999_999; p 9 4_999_999_999 one]) ["1 largest 9 4800594229 500000"; "1 tie no"];
  check "19" (largest ~enough:"1 2" [p 5 (one * 97 / 100) (2 * one)]) ["1 largest 5 288035654 30000"; "1 enough no"];
  check "20" (largest [p 5 one (2 * one)]) ["1 none"] ~all:true;
  let l21 = [p 4 0 (one / 10_000 * 9_984); p 6 (one / 10_000 * 9_984) (one / 10_000 * 9_994); p 2 (one / 10_000 * 9_994) one] in
  let keys text = List.filter_map (fun l -> match String.split_on_char ' ' l with [_; "key"; k; _; _] -> Some k | _ -> None) (run text) in
  let same name a b = incr done_; if a <> b then begin incr failed; Printf.printf "example %s: %s\n" name (String.concat " " a) end in
  same "21" (keys (ask "list 1 1000" l21 the_w [])) ["4"; "6"];
  same "21, least 0" (keys (ask "list 0 1" l21 the_w [])) ["4"; "6"; "2"];

  let yields name l whole known over double =
    check name (ask "yield 1 2" l the_w []) [Printf.sprintf "1 whole %d" whole; Printf.sprintf "1 known %d" known; "1 over-known " ^ over; Printf.sprintf "1 double %d" double] ~all:true in
  yields "22" [p 300 0 (t 6); p 200 (t 6) one] 26_000 1_000_000 "26000" 0;
  yields "23" [p 300 0 (t 6); p (-1) (t 6) one] 18_000 600_000 "30000" 0;
  yields "24" [p 300 0 (t 5)] 15_000 500_000 "30000" 0;
  yields "25" [p 300 0 4_999_999_000; p (-1) 4_999_999_000 one] 15_000 500_000 "-" 0;
  yields "26" [p (-1) 0 one] 0 0 "-" 0;
  yields "27" [p 300 0 (t 4); p 100 0 (t 4)] 16_000 400_000 "-" 400_000;
  yields "28" [p 0 0 (t 5); p 100 (t 5) one] 5_000 1_000_000 "5000" 0;

  let rocks by l = ask ("rocks 14 by-" ^ by) l the_w [] in
  let l29 = [p 2 0 (t 3); p 2 (t 3) (t 6); p 14 (t 6) one] in
  check "29, rock" (rocks "rock" l29) ["1 rock 2 5760713074 600000"; "1 rock 14 3840475382 400000"; "1 none 0"; "1 double 0"; "1 dominant 2 5760713074 600000"; "1 tie no"; "1 class hard-rock"] ~all:true;
  check "29, polygon" (rocks "polygon" l29) ["1 dominant 14 3840475382 400000"; "1 class alluvium"];
  List.iter (fun by ->
    check ("30, " ^ by) (rocks by [p 0 0 (t 7); p 14 (t 7) (t 9)]) ["1 rock 14 1920237691 200000"; "1 none 800000"; "1 class alluvium"];
    check ("31, " ^ by) (rocks by [p 0 0 one]) ["1 none 1000000"; "1 double 0"; "1 class no-data"] ~all:true) ["rock"; "polygon"];
  check "32" (rocks "rock" [p 2 0 (t 6); p 2 0 (t 6); p 14 (t 6) one]) ["1 rock 2 5760713074 600000"; "1 rock 14 3840475382 400000"; "1 none 0"; "1 double 0"; "1 class hard-rock"];
  check "rocks that overlap" (rocks "rock" [p 2 0 (t 6); p 14 (t 4) one]) ["1 none 0"; "1 double 200000"; "1 tie yes"];

  let half x = 500_000_000 + (d 0 x) in
  let map rows = Printf.sprintf "map %d %d %d %d 2 3 1 %s" x0 (d 13 3) (d 0 1) (d 0 1) (String.concat " " (List.map (fun r -> "row " ^ r) rows)) in
  let farm = shape [part [box (x0 + half 0) (d 13 0 + half 1) (x0 + half 2) (d 13 0 + half 2)]] in
  let pixel = shape [part [box (d 78 1) (d 13 2) (d 78 2) (d 13 3)]] in
  let mean ?(enough = "0 1") rows farm = ask ("mean " ^ enough) [] [farm] [map rows] in
  let a = ["2 3 4"; "5 6 7"] and b = ["2 -1 4"; "-1 6 7"] in
  let known k m = [Printf.sprintf "1 known %d" k; "1 mean " ^ m] in
  check "33" (mean a farm) (known 1_000_000 "45000") ~all:true;
  check "34" (mean b farm) (known 625_000 "50000") ~all:true;
  check "35" (mean a pixel) (known 1_000_000 "30000") ~all:true;
  check "36" (mean b pixel) (known 0 "-") ~all:true;
  let far = shape [part [box (d 78 2) (d 13 2) (d 78 6) (d 13 3)]] in
  check "37" (mean a far) (known 250_000 "40000") ~all:true;
  check "37, 1/2" (mean ~enough:"1 2" a far) (known 250_000 "-") ~all:true;
  check "38" (mean ["0 0 0"; "0 0 0"] farm) (known 1_000_000 "0") ~all:true;

  let crops ?(gap = "known") maps = ask ("intensity 0 1 gap-" ^ gap) [] [farm] (List.map map maps) in
  let three = crops [["8 10 6"; "6 6 6"]; ["6 11 6"; "9 6 6"]; ["6 6 6"; "6 0 0"]] in
  check "39 to 41" three ["1 year 1 1000000 500000 12500"; "1 year 2 1000000 500000 17500"; "1 year 3 625000 500000 0"] ~all:true;
  check "42" (crops [["8 10 6"; "6 6 6"]]) ["1 year 1 1000000 375000 16667"] ~all:true;
  let two = [["8 8 8"; "8 8 8"]; ["8 0 0"; "8 0 0"]] in
  check "43" (crops two) ["1 year 2 250000 250000 10000"];
  check "44" (crops ~gap:"zero" two) ["1 year 2 250000 1000000 2500"];
  check "45" (crops [["6 6 6"; "6 6 6"]]) ["1 year 1 1000000 0 0"] ~all:true;
  List.iter (fun gap -> check ("46, " ^ gap) (crops ~gap [["0 0 0"; "0 0 0"]]) ["1 year 1 0 - -"] ~all:true) ["known"; "zero"];
  check "47" (crops [["11 11 11"; "11 11 11"]]) ["1 year 1 1000000 1000000 30000"] ~all:true;

  (* {1 The table of section 3}  A box of 1/1000 by 1/100 degree in the strip has K_j. *)
  List.iter (fun (j, k) ->
    let y = j * one in
    check (Printf.sprintf "K %d" j) (ask "shares" [] [shape [part [box x0 y (x0 + d 0 1) (y + one)]]] []) [Printf.sprintf "1 area %d" k])
    [(0, 1_230_907_202); (-1, 1_230_907_202); (1300, 1_200_148_557); (1349, 1_197_795_383); (1350, 1_197_746_466); (2860, 1_083_988_314); (3699, 987_894_388); (5999, 621_773_913)];

  (* {1 Stage and villages} *)
  let stage ?(enough = "0 1") l = ask ("stage " ^ enough) l the_w [] in
  check "stage" (stage [p 3 0 (t 3); p 2 (t 3) one]) ["1 polygon 2 6720831919 700000"; "1 tie no"; "1 class 2"] ~all:true;
  check "stage without a class" (stage [p 3 0 (t 3); p 0 (t 3) one]) ["1 polygon 2 6720831919 700000"; "1 class 0"];
  check "stage, enough" (stage ~enough:"7 10" [p 3 0 (t 3); p 2 (t 3) one]) ["1 class 2"];
  check "stage, not enough" (stage ~enough:"7000001 10000000" [p 3 0 (t 3); p 2 (t 3) one]) ["1 class 0"] ~all:true;
  check "villages" (ask "villages" [p 0 0 (t 1); p 621738 (t 1) (t 5); p 621739 (t 1) (t 5); p 5 (t 9) (t 9 + 1)] the_w [])
    ["1 area 960119"; "1 village 621738 384048 400000"; "1 village 621739 384048 400000"; "1 double 400000"] ~all:true;

  (* {1 Refusals, and both sides of each limit} *)
  let refused name why text = check name text ["refused " ^ why] ~all:true in
  let at x y = polygon 1 [part [box x y (x + 1) (y + 1)]] in
  let end_x = d 180 0 and end_y = d 90 0 in
  check "layer at its ends" (shares [at (end_x - 1) (end_y - 1); at (- end_x) (- end_y)]) ["1 open 1000000"];
  List.iter (fun (x, y) -> refused "layer beyond" "layer-corner" (shares [at x y])) [(end_x, 0); (- end_x - 1, 0); (0, end_y); (0, - end_y - 1)];
  let s x y = shape [part [box x y (x + one) (y + one)]] in
  check "shapes at their ends" (ask "shares" [] [s (end_x - one) (d 60 0 - one); s (- end_x) (- d 60 0)] []) ["1 open 1000000"; "2 open 1000000"];
  List.iter (fun (x, y) -> check "shape beyond" (ask "shares" [] [s x y; s 0 0] []) ["1 refused corner"; "2 open 1000000"])
    [(end_x - one + 1, 0); (- end_x - 1, 0); (0, d 60 0 - one + 1); (0, - (d 60 0) - 1)];
  check "no area" (ask "shares" [] [shape []; shape [part [ring [(0, 0); (1, 1)]]]; s 0 0] []) ["1 refused no-area"; "2 refused no-area"; "3 open 1000000"];
  check "out of range before no area" (ask "shares" [] [shape [part [ring [(0, 0); (0, d 61 0)]]]] []) ["1 refused corner"] ~all:true;
  check "largest key" (shares [p 1_000_000_000 0 one]) [key 1_000_000_000 a_w 1_000_000];
  List.iter (fun k -> refused "key" "number" (shares [p k 0 one])) [-1; 1_000_000_001];
  check "greatest yield" (ask "yield 1 2" [p 10_000 0 one] the_w []) ["1 whole 1000000"];
  List.iter (fun k -> refused "yield" "number" (ask "yield 1 2" [p k 0 one] the_w [])) [-2; 10_001];
  List.iter (fun k -> refused "alluvium" "number" (ask (Printf.sprintf "rocks %d by-rock" k) [] the_w [])) [0; 1_000_000_001];
  List.iter (fun f -> refused "limit" "limit" (largest ~enough:f [])) ["-1 2"; "3 2"; "1 0"; "0 0"; "-1 -2"];
  check "limit of 1" (largest ~enough:"1 1" [p 1 0 one]) ["1 enough yes"];
  refused "unit" "unit" "shares steps 0 shape"; refused "unit" "unit" "shares steps -5";
  refused "villages in degrees" "degrees" (ask ~surface:"degrees" "villages" [] the_w []);
  let grid ?(rows = "row 1") l t w h r c per = Printf.sprintf "map %d %d %d %d %d %d %d %s" l t w h r c per rows in
  let g m = ask "mean 0 1" [] [farm] [m] in
  check "grid at its ends" (g (grid (- end_x) (d 60 0) (2 * end_x) (d 120 0) 1 1 1)) ["1 known 1000000"; "1 mean 10000"];
  List.iter (fun m -> refused "grid beyond" "grid-range" (g m))
    [grid (- end_x - 1) 1 1 1 1 1 1; grid (- end_x) (d 60 0) (2 * end_x + 1) 1 1 1 1; grid 0 (d 60 0 + 1) 1 1 1 1 1; grid 0 (d 60 0) 1 (d 120 0 + 1) 1 1 1];
  List.iter (fun m -> refused "no pixel" "no-pixel" (g m))
    [grid 0 0 0 1 1 1 1; grid 0 0 1 0 1 1 1; grid 0 0 1 1 0 1 1 ~rows:""; grid 0 0 1 1 1 0 1 ~rows:"row"; grid 0 0 1 1 1 1 0; grid 0 0 1 1 1 2 1; grid 0 0 1 1 2 1 1; grid 0 0 1 1 1 1 1 ~rows:"row 1 2"];
  refused "mean without a map" "no-map" (ask "mean 0 1" [] [farm] []); refused "intensity without a map" "no-map" (ask "intensity 0 1 gap-known" [] [farm] []);
  let same = grid 0 1 1 1 1 1 1 in
  List.iter (fun m -> refused "other grid" "other-grid" (ask "intensity 0 1 gap-known" [] [farm] [same; m]))
    [grid 1 1 1 1 1 1 1; grid 0 0 1 1 1 1 1; grid 0 1 2 1 1 1 1; grid 0 1 1 2 1 1 1; grid 0 1 1 1 2 1 1 ~rows:"row 1 row 1"; grid 0 1 1 1 1 2 1 ~rows:"row 1 2"];
  check "codes" (crops [["1 13 14"; "-5 12 7"]]) ["1 year 1 750000 0 0"] ~all:true;

  (* {1 Texts that say nothing} *)
  List.iter (fun t -> refused ("the text " ^ t) "unreadable" t)
    [""; "shares"; "shares steps"; "shares 1 steps 1"; "shares steps 1 1"; "shares steps 1 shape 1"; "steps 1"; "shares steps 1 ring 1"; "shares steps 1 polygon part"; "shares steps 1 ring 1 2";
     "shares steps 1 shares"; "shares shares steps 1"; "largest 1 steps 1"; "rocks 1 steps 1"; "mean 0 1 steps 1 map 1 2 3"; "shares steps 1 shape part ring 1 2 x"; "shares steps 1-"; "shares steps -";
     "shares steps 1.5"; "Shares steps 1"; "shares steps 1 map 0 0 1 1 1 1 1 row 1"; "shares steps 1 row 1"; "intensity 0 1 steps 1"; "shares by-rock steps 1"];
  check "blanks and signs" "\tshares \r\n steps\n00100  shape part ring 0 0 +" ["refused unreadable"];
  check "blanks" "\tshares \r\n steps\n00100  shape part ring -0 0 1 0 1 1\n" ["1 open 1000000"];
  (* {1 Ties, limits and texts on a plain square} *)
  let u2 = 1_000_000 in let bx a b = Printf.sprintf "ring %d 0 %d 0 %d 1000000 %d 1000000" a b b a in
  let sh = "shape part " ^ bx 0 u2 in let pl k a b = Printf.sprintf " polygon %d part %s " k (bx (a * 10_000) (b * 10_000)) in
  let mp per v = Printf.sprintf " map 0 1000000 500000 1000000 1 2 %d row %s" per v in
  let two = pl 2 0 50 ^ pl 14 50 100 in
  check "tie of rocks" ("rocks 14 by-rock steps 1000000" ^ two ^ sh) ["1 tie yes"]; check "tie of polygons" ("rocks 14 by-polygon steps 1000000" ^ two ^ sh) ["1 tie yes"];
  check "tie of a stage" ("stage 0 1 steps 1000000" ^ two ^ sh) ["1 tie yes"];
  List.iter (fun c -> refused ("limit of " ^ c) "limit" (Printf.sprintf "%s steps 1000000 %s %s" c sh (if String.length c > 8 && c.[0] <> 'y' && c.[0] <> 's' || c.[0] = 'm' then mp 1 "1 1" else "")))
    ["list 3 2"; "yield 3 2"; "stage 3 2"; "mean 3 2"; "intensity 3 2 gap-known"];
  List.iter (fun c -> refused ("key of " ^ c) "number" (Printf.sprintf "%s steps 1000000 %s %s" c (pl 1_000_000_001 0 50) sh)) ["rocks 14 by-rock"; "stage 0 1"; "villages"; "list 0 1"];
  check "rock 1000000000" ("rocks 14 by-polygon steps 1000000" ^ pl 1_000_000_000 0 80 ^ pl 14 80 100 ^ sh) ["1 class hard-rock"];
  check "enough of a year" ("intensity 1 2 gap-known steps 1000000 " ^ sh ^ mp 1 "8 0") ["1 year 1 500000 500000 10000"];
  List.iter (fun g -> check "not enough of a year" (Printf.sprintf "intensity 500001 1000000 gap-%s steps 1000000 %s %s" g sh (mp 1 "8 0")) ["1 year 1 500000 - -"]) ["known"; "zero"];
  check "mean with exactly enough" ("mean 1 2 steps 1000000 " ^ sh ^ mp 1 "4 -1") ["1 known 500000"; "1 mean 40000"];
  check "values in tenths" ("mean 0 1 steps 1000000 " ^ sh ^ mp 10 "25 25") ["1 mean 25000"];
  check "a village of 1 m2" ("villages steps 1000000 polygon 7 part ring 0 0 900 0 900 900 0 900 " ^ sh) ["1 village 7 1 1"];
  check "yield, overlap in the known part" ("yield 1 2 steps 1000000" ^ pl 300 0 60 ^ pl 300 0 60 ^ sh) ["1 over-known 30000"];
  check "degrees at 20" "shares degrees 100 polygon 1 part ring 0 199900 1 199900 1 200000 0 200000 shape part ring 0 199900 1 199900 1 200100 0 200100" ["1 open 500000"];
  List.iter (fun t -> refused ("the text " ^ t) "unreadable" t)
    ["shares steps 10:"; "shares steps 1,0"; "shares steps 1 polygon 1 2 part"; "shares steps 1 shape part ring 0 0 1 0 1 1 7"; "shares steps 1 shape part 7 ring 0 0"; "shares steps 1 shape ring 0 0 1 0 1 1"];
  (* {1 Halves, places in several regions, and conventions with an example on each side} *)
  let part a b = Printf.sprintf "part %s " (bx a b) in let sq2 = "shape " ^ part 0 2_000_000 in
  check "half of a share" ("shares degrees 1000000 polygon 1 " ^ part 0 1 ^ sq2) ["1 area -"; "1 key 1 - 1"; "1 open 1000000"; "1 double 0"] ~all:true;
  check "half of a mean" ("mean 0 1 steps 1000000 " ^ sh ^ mp 10_000 "0 1") ["1 mean 1"];
  check "less than half of a mean" ("mean 0 1 steps 1000000 " ^ sh ^ mp 10_001 "0 1") ["1 mean 0"];
  check "half of a yield" ("yield 0 1 steps 1000000 polygon 1 " ^ part 0 5_000 ^ "polygon 0 " ^ part 5_000 u2 ^ sh) ["1 whole 1"; "1 over-known 1"];
  check "half of a cm2" "shares steps 10000000000 shape part ring 0 13000000000000 500000000 13000000000000 500000000 13010000000000 0 13010000000000" ["1 area 600074279"];
  let forty k = pl k 0 40 in
  check "open beside double" ("shares steps 1000000" ^ forty 1 ^ forty 2 ^ sh) ["1 open 600000"; "1 double 400000"];
  check "none beside double" ("rocks 1 by-rock steps 1000000" ^ forty 1 ^ forty 2 ^ sh) ["1 none 600000"; "1 double 400000"];
  check "three regions" ("shares steps 1000000" ^ forty 1 ^ forty 2 ^ forty 3 ^ sh) ["1 open 600000"; "1 double 800000"];
  check "share of a small village" "villages steps 1000000 polygon 7 part ring 0 0 900 0 900 1300 0 1300 shape part ring 0 0 2600 0 2600 1300 0 1300"
    ["1 area 4"; "1 village 7 1 346154"; "1 double 0"] ~all:true;
  check "a rock of two polygons" ("rocks 14 by-polygon degrees 1000000" ^ pl 2 0 50 ^ pl 2 50 60 ^ pl 14 60 100 ^ sh) ["1 dominant 2 - 600000"; "1 tie no"];
  check "strip 516, which GRS 80 has otherwise" "shares steps 1000 shape part ring 0 516000 100 516000 100 517000 0 517000" ["1 area 1226042234"];
  List.iter (fun (v, k, m) -> check ("value " ^ v) ("mean 0 1 steps 1000000 " ^ sh ^ mp 1 (v ^ " 4")) [Printf.sprintf "1 known %d" k; Printf.sprintf "1 mean %d" m]) [("0", 1_000_000, 20_000); ("-1", 500_000, 40_000)];
  List.iter (fun (c, k) -> check ("code " ^ c) ("intensity 0 1 gap-known steps 1000000 " ^ sh ^ mp 1 (c ^ " 8")) [Printf.sprintf "1 year 1 %d 500000 10000" k])
    [("0", 500_000); ("1", 1_000_000); ("2", 1_000_000); ("3", 1_000_000); ("13", 1_000_000); ("14", 500_000)];
  let half_of name x y = "shape part ring " ^ Printf.sprintf "0 %d %d %d %d %d 0 %d " y x y x (y + 500_000) (y + 500_000), name in
  List.iter (fun ((s, name), m) -> check name ("mean 0 1 degrees 1000000 " ^ s ^ " map 0 1000000 1000000 500000 2 1 1 row 1 row 3") [Printf.sprintf "1 mean %d" m])
    [(half_of "the northern row is first" 1_000_000 500_000, 10_000); (half_of "the southern row is last" 1_000_000 0, 30_000)];
  List.iter (fun (t, wide, high, k) -> check t (Printf.sprintf "mean 0 1 degrees 1000000 %s map 0 1000000 %d %d 1 1 1 row 5" sh wide high) [Printf.sprintf "1 known %d" k])
    [("width before height", 1_000_000, 250_000, 250_000); ("a narrow pixel", 100_000, 1_000_000, 100_000); ("a pixel wider than the shape", 2_000_000, 500_000, 500_000)];
  let year gap = "intensity 0 1 gap-" ^ gap ^ " steps 1000000 " ^ sh in
  check "a gap is no farm" (year "known" ^ mp 1 "8 0" ^ mp 1 "8 8") ["1 year 1 500000 500000 10000"; "1 year 2 1000000 1000000 10000"] ~all:true;
  check "a gap is a farm without a crop" (year "zero" ^ mp 1 "8 0" ^ mp 1 "8 8") ["1 year 1 500000 1000000 5000"; "1 year 2 1000000 1000000 10000"] ~all:true;
  check "a crop in another year" (year "known" ^ mp 1 "8 6" ^ mp 1 "8 8") ["1 year 1 1000000 1000000 5000"; "1 year 2 1000000 1000000 10000"] ~all:true;
  List.iter (fun t -> refused "no blank" "unreadable" t) ["shares\x0csteps 1"; "shares steps 1\x0c"; "shares\x00steps 1"; "shares steps 1\xc2\xa0000"; "SHARES steps 1"];
  List.iter (fun b -> check "a blank" ("shares" ^ b ^ "steps 1000000 " ^ sh) ["1 open 1000000"]) [" "; "\t"; "\n"; "\r"];
  (* {1 The order of a text}  Nothing that is read stands in a wrong place. *)
  List.iter (fun t -> refused ("the text " ^ t) "unreadable" t)
    ["shares ring 1 2 steps 1"; "shares part ring 1 2 steps 1"; "shares shape steps 1"; "shares steps 1 polygon 1 shape polygon 2"; "shares steps 1 shape polygon 2"; "mean 0 1 steps 1 map 0 1 1 1 1 1 1 row 1 shape";
     "mean 0 1 steps 1 shape map 0 1 1 1 1 1 1 row 1 polygon 1"; "mean 0 1 steps 1 row 1 shape"; "mean 0 1 steps 1 map 0 1 1 1 1 1 1 ring 1 2 row 1"; "mean 0 1 steps 1 shape part map 0 1 1 1 1 1 1 ring 0 0 row 1";
     "mean 0 1 map 0 1 1 1 1 1 1 row 1 steps 1"; "shares steps 1 gap-known"; "mean 0 1 gap-zero steps 1"; "shares\xa0steps 1"; "shares\x0bsteps 1"; "shares steps \xb1"; "shares steps 1\x00"];
  refused "two maps for a mean" "unreadable" (ask "mean 0 1" [] [farm] [grid 0 1 1 1 1 1 1; grid 0 1 1 1 1 1 1]);
  (* {1 The surface, the range and the refusals for each calculation} *)
  let high y0 y1 = Printf.sprintf "part ring 0 %d 1000000 %d 1000000 %d 0 %d " y0 y0 y1 y1 in let wide = "shape " ^ high 4_500_000_000 4_600_000_000 in
  check "yield over many strips" ("yield 0 1 steps 1000000 polygon 10000 " ^ high 4_500_000_000 4_550_000_000 ^ wide) ["1 whole 502191"; "1 known 502191"];
  check "mean over many strips" ("mean 0 1 steps 1000000 " ^ wide ^ "map 0 4600000000 1000000 50000000 2 1 1 row 0 row 1") ["1 mean 5022"];
  check "shape beyond 60 in degrees" ("shares degrees 1000000 shape " ^ high 7_000_000_000 7_001_000_000) ["1 refused corner"];
  refused "a polygon without a key beyond 90" "layer-corner" ("shares steps 1000000 polygon 0 " ^ high 9_000_000_000 9_000_000_001 ^ sh);
  check "a unit of 2^50" "shares steps 1125899906842624 shape part ring 0 0 1125899906842624 0 1125899906842624 1125899906842624 0 1125899906842624" ["1 area 12309072020"];
  check "three regions of the whole" ("shares steps 1000000" ^ pl 1 0 100 ^ pl 2 0 100 ^ pl 3 0 100 ^ sh) ["1 double 2000000"];
  check "a shape below half a cm2" "shares steps 1000000 polygon 1 part ring 0 0 1 0 1 1 0 1 shape part ring 0 0 1 0 1 1 0 1" ["1 area 0"; "1 key 1 0 1000000"];
  refused "grids less than a pixel apart" "other-grid" ("intensity 0 1 gap-known steps 1000000 " ^ sh ^ mp 1 "8 6" ^ " map 400000 1000000 500000 1000000 1 2 1 row 8 6");
  check "shape at 60 in degrees" ("shares degrees 1000000 shape " ^ high 5_999_000_000 6_000_000_000) ["1 open 1000000"];
  check "a polygon without a key at 90" ("shares steps 1000000 polygon 0 " ^ high 8_999_000_000 9_000_000_000 ^ sh) ["1 open 1000000"];
  check "a unit of 10^12" "shares steps 1000000000000 shape part ring 0 0 1000000000000 0 1000000000000 1000000000000 0 1000000000000" ["1 area 12309072020"];
  check "grids that are the same" ("intensity 0 1 gap-known steps 1000000 " ^ sh ^ mp 1 "8 6" ^ mp 1 "8 6") ["1 year 1 1000000 500000 10000"; "1 year 2 1000000 500000 10000"] ~all:true;
  List.iter (fun g -> refused ("another grid: " ^ g) "other-grid" ("intensity 0 1 gap-known steps 1000000 " ^ sh ^ mp 1 "8 6" ^ " map " ^ g))
    ["1 1000000 500000 1000000 1 2 1 row 8 6"; "0 999999 500000 1000000 1 2 1 row 8 6"; "0 1000000 500001 1000000 1 2 1 row 8 6"; "0 1000000 500000 1000001 1 2 1 row 8 6"; "0 1000000 500000 1000000 2 2 1 row 8 6 row 8 6"; "0 1000000 500000 1000000 1 3 1 row 8 6 8"];
  check "blank rock is the largest polygon" ("rocks 14 by-polygon steps 1000000" ^ pl 0 0 60 ^ pl 14 60 100 ^ sh) ["1 class alluvium"; "1 none 600000"; "1 tie no"];
  check "blank stage is the largest polygon" ("stage 0 1 steps 1000000" ^ pl 0 0 60 ^ pl 3 60 100 ^ sh) ["1 class 0"; "1 tie no"];
  check "stage with a class is the largest polygon" ("stage 0 1 steps 1000000" ^ pl 0 0 40 ^ pl 3 40 100 ^ sh) ["1 class 3"; "1 tie no"];
  check "an empty yield is no yield" ("yield 0 1 steps 1000000" ^ pl (-1) 0 60 ^ pl 0 60 80 ^ pl 500 80 100 ^ sh) ["1 whole 10000"; "1 known 400000"; "1 over-known 25000"];
  List.iter (fun (c, l) -> check ("the surface of " ^ c) (c ^ " degrees 1000000" ^ l) ["1 whole 500000"; "1 known 500000"] ~all:false)
    ["yield 0 1", " polygon 10000 " ^ high 4_500_000_000 4_550_000_000 ^ wide];
  check "the surface of a mean" ("mean 0 1 degrees 1000000 " ^ wide ^ "map 0 4600000000 1000000 50000000 2 1 1 row 0 row 1") ["1 mean 5000"];
  check "the surface of an intensity" ("intensity 0 1 gap-known degrees 1000000 " ^ wide ^ "map 0 4600000000 1000000 50000000 2 1 1 row 0 row 8") ["1 year 1 500000 500000 10000"];
  check "codes in whole units" ("intensity 0 1 gap-known steps 1000000 " ^ sh ^ mp 1 "8 8") ["1 year 1 1000000 1000000 10000"] ~all:true;
  List.iter (fun t -> refused "codes in parts of a unit" "codes" ("intensity 0 1 gap-known steps 1000000 " ^ sh ^ t))
    [mp 2 "16 16"; mp 2 "8 8"; mp 1 "8 8" ^ mp 2 "8 8"; mp 1_000_000 "8 8"; " map 0 6000000001 500000 1000000 1 2 2 row 8 8"; mp 3 "8 8" ^ mp 1 "8 8"];
  refused "a map without a unit" "no-pixel" ("intensity 0 1 gap-known steps 1000000 " ^ sh ^ mp 0 "8 8");
  refused "a map for shares" "unreadable" ("shares steps 1000000 " ^ sh ^ mp 1 "8 8");
  List.iter (fun c -> check ("a polygon beside " ^ c) (c ^ " steps 1000000" ^ pl 7 0 50 ^ " " ^ sh ^ mp 1 "8 8") ["1 " ^ (if c = "mean 0 1" then "mean 80000" else "year 1 1000000 1000000 10000")]) ["mean 0 1"; "intensity 0 1 gap-known"];
  (* {1 Every name that is written} *)
  List.iter (fun (k, c) -> check c ("rocks 14 by-rock steps 1000000" ^ k ^ sh) ["1 class " ^ c]) [pl 14 0 100, "alluvium"; pl 2 0 100, "hard-rock"; "  ", "no-data"];
  Printf.printf "%d checks, %d failed\n" !done_ !failed; exit (if !failed = 0 then 0 else 1)
