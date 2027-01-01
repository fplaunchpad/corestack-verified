(* The examples of section 11 of the rule and values at the edges, through the whole program: a line of input and the line that has
   to come out. This is a test. "edges list" prints each input and what has to come out, for runner_test.py. *)
let bad = ref 0
let ran = ref 0

let output s =
  let b = Buffer.create 100 in
  let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) = match Program.next s p with
    | Program.Done -> ()
    | Program.Line (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in
  go (Program.first s); Buffer.contents b
let check name input want =
  incr ran; let got = output (input ^ "\n") in
  if Array.length Sys.argv > 1 then Printf.printf "%S %S\n" input want;
  if got <> want ^ "\n" then begin incr bad; Printf.printf "%s: %S and not %S\n" name got want end

let n = string_of_int
let words = String.concat " "
let counted l = words (n (List.length l) :: l)
let run l = counted (List.map (fun (x, y) -> words [ n x; n y ]) l)
let runs l = counted (List.map run l)                 (* a line, or a part of an outline *)
let outline l = counted (List.map runs l)
let outlines l = counted (List.map outline l)

(* {1 Lines that touch}  Positions in 10^-9 degrees. *)
let e9 = 1_000_000_000
let q x y s = [ [ [ (x, y); (x + (2 * s), y); (x + (2 * s), y + s); (x, y + s) ] ] ]
let q9 = q (78 * e9) (13 * e9) 1_000_000
let p9 a b = ((78 * e9) + a, (13 * e9) + b)
let hole = [ p9 200_000 200_000; p9 600_000 200_000; p9 600_000 600_000; p9 200_000 600_000 ]
let h9 = [ List.hd q9 @ [ hole ] ]
let lines body l = words [ "1"; n e9; counted (List.map runs l); outlines [ body ] ]

let () =
  check "1" (lines q9 [ [ [ p9 2_000_000 1_000_000; p9 3_000_000 2_000_000 ] ] ]) "0 0 1";
  check "2" (lines q9 [ [ [ p9 0 1_000_000; p9 2_000_000 1_000_000 ] ] ]) "0 0 1";
  check "3" (lines q9 [ [ [ p9 0 1_000_001; p9 2_000_000 1_000_001 ] ] ]) "0 0 0";
  check "4" (lines q9 [ [ [ p9 500_000 500_000; p9 600_000 500_000 ] ] ]) "0 0 1";
  check "5" (lines h9 [ [ [ p9 300_000 300_000; p9 500_000 500_000 ] ] ]) "0 0 0";
  check "a line through the body, without a corner in it" (lines q9 [ [ [ p9 (-1) 500_000; p9 3_000_000 500_000 ] ] ]) "0 0 1";
  check "a point on the edge of the hole" (lines h9 [ [ [ p9 600_000 400_000 ] ] ]) "0 0 1";
  check "a point in the hole" (lines h9 [ [ [ p9 599_999 400_000 ] ] ]) "0 0 0";
  check "the second line, second part" (lines q9 [ [ [ p9 9_000_000 0 ] ]; [ [ p9 9_000_000 0 ]; [ p9 0 0 ] ] ]) "0 0 1";
  check "no line" (lines q9 []) "0 0 0";
  check "no body" (words [ "1"; n e9; "0"; "0" ]) "0"

(* {1 Types}  Over 1000 ky, so that a level line can be at a whole number of millimetres north of the body. *)
let ky = 110_630_490
let u = 1000 * ky
let qu = q (78 * u) (13 * u) ky
let level mm = [ [ (78 * u, (13 * u) + ky + (mm * 1000)); ((78 * u) + ky, (13 * u) + ky + (mm * 1000)) ] ]
let feature ?(name = "7") ?(number = "8") ?(code = "9") mm = words [ "0"; name; number; code; runs (level mm) ]
let nameless mm = feature ~name:"-1" ~number:"-1" mm
let types ?(partial = "0") ?(pick = "0") ?(unnamed = "0") ?(limit = 500) rivers canals =
  let list = function None -> "-1" | Some l -> counted l in
  words [ "2"; n u; n limit; partial; pick; unnamed; list rivers; list canals; outlines [ qu ] ]
let none = "-1 -1 -1 -1 -1 -1 -1 -1"

let () =
  check "3, as a river: apart and given 0 mm" (words [ "2"; n e9; "500"; "0"; "0"; "0"; counted [ words [ "0"; "7"; "8"; "9"; runs [ [ p9 0 1_000_001; p9 2_000_000 1_000_001 ] ] ] ]; "0"; outlines [ q9 ] ]) "0 1 1 0 1 0 7 8 9 -1 -1 -1 0 1";
  check "6" (types (Some [ feature 500_000 ]) (Some [])) "0 1 1 0 1 0 7 8 9 -1 -1 -1 500000 1";
  check "7" (types (Some [ feature 500_001 ]) (Some [])) ("0 1 1 0 3 " ^ none ^ " 1");
  check "8" (types (Some [ feature 400_000 ]) (Some [ feature 50_000 ])) "0 1 1 0 1 0 7 8 9 -1 -1 -1 400000 1";
  check "9" (types (Some [ feature 400_000; feature ~name:"5" 100_000 ]) None) "0 1 0 0 1 1 5 8 9 -1 -1 -1 100000 1";
  check "10" (types ~pick:"1" (Some [ feature 400_000; feature ~name:"5" 100_000 ]) (Some [])) "0 1 1 0 1 0 7 8 9 -1 -1 -1 400000 1";
  check "11" (types (Some [ nameless 100_000; feature 200_000 ]) (Some [])) "0 1 1 0 1 0 -1 -1 9 -1 -1 -1 100000 1";
  check "12" (types ~unnamed:"1" (Some [ nameless 100_000; feature 200_000 ]) (Some [])) "0 1 1 0 1 1 7 8 9 -1 -1 -1 200000 1";
  check "13" (types ~unnamed:"1" (Some [ nameless 100_000 ]) (Some [ feature 300_000 ])) "0 1 1 0 2 0 -1 -1 -1 7 8 9 300000 1";
  check "14" (types (Some [ feature 100_000; feature ~name:"5" 100_000 ]) (Some [])) "0 1 1 0 1 0 7 8 9 -1 -1 -1 100000 1";
  check "15" (types (Some []) (Some [])) ("0 1 1 0 3 " ^ none ^ " 1");
  check "16" (types None None) ("0 0 0 0 0 " ^ none ^ " 1");
  check "17" (types None (Some [ feature 600_000 ])) ("0 0 1 0 3 " ^ none ^ " 1");
  check "17, unknown" (types ~partial:"1" None (Some [ feature 600_000 ])) ("0 0 1 0 0 " ^ none ^ " 1");
  check "rivers absent, unknown, a near canal" (types ~partial:"1" None (Some [ feature 100_000 ])) ("0 0 1 0 0 " ^ none ^ " 1");
  check "canals absent, unknown, a near river" (types ~partial:"1" (Some [ feature 100_000 ]) None) "0 1 0 0 1 0 7 8 9 -1 -1 -1 100000 1";
  check "canals absent, unknown, no near river" (types ~partial:"1" (Some []) None) ("0 1 0 0 0 " ^ none ^ " 1");
  check "canals absent, unknown, a near river without a name" (types ~partial:"1" ~unnamed:"1" (Some [ nameless 100_000 ]) None) ("0 1 0 0 0 " ^ none ^ " 1");
  check "a number alone is enough" (types ~unnamed:"1" (Some [ feature ~name:"-1" 100_000 ]) (Some [])) "0 1 1 0 1 0 -1 8 9 -1 -1 -1 100000 1";
  check "limit 0, touching" (types ~limit:0 (Some [ feature 0 ]) (Some [])) "0 1 1 0 1 0 7 8 9 -1 -1 -1 0 1";
  check "limit 0, 1 mm away" (types ~limit:0 (Some [ feature 1 ]) (Some [])) ("0 1 1 0 3 " ^ none ^ " 1");
  check "a river around the body" (types ~limit:0 (Some [ words [ "1 1 2 3"; outline (q ((78 * u) - ky) ((13 * u) - ky) (4 * ky)) ] ]) (Some [])) "0 1 1 0 1 0 1 2 3 -1 -1 -1 0 1"

(* {1 Best years} *)
let list l = counted (List.map n l)
let shares (k, kr, krz) = words [ list k; list kr; list krz ]
let years score layer l = words [ "4"; score; layer; counted (List.map shares l) ]
let line18 = ([ 10000; 9000; 10000 ], [ 5000; 8000; 8000 ], [ 0; 100; 0 ])
let line19 = ([ 10000; 9000; 10000 ], [ 5000; 8000; 8000 ], [ 0; 0; 0 ])
let line20 = ([ 0; 0; 0 ], [ 0; 0; 0 ], [ 0; 0; 0 ])
let line21 = ([ -1; 3000; 3000 ], [ 0; 0; 0 ], [ 0; 0; 0 ])
let only k = (k, [ 0; 0; 0 ], [ 0; 0; 0 ])

let () =
  check "18" (years "0" "0" [ line18 ]) "0 1 1 100"; check "18, sum" (years "1" "0" [ line18 ]) "0 2 2 18000";
  check "19" (years "0" "0" [ line19 ]) "0 1 1 8000"; check "19, sum" (years "1" "0" [ line19 ]) "0 2 2 18000";
  check "20" (years "0" "0" [ line20 ]) "0 -1 -1 -1"; check "20, sum" (years "1" "1" [ line20 ]) "0 -1 -1 -1";
  check "21" (years "0" "0" [ line21 ]) "0 1 1 3000"; check "21, sum" (years "1" "0" [ line21 ]) "0 1 1 3000";
  check "38" (years "0" "0" [ line19; only [ 3000; 0; 0 ]; only [ 2000; 1000; 0 ] ]) "0 1 1 8000 0 3000 0 2000";
  check "38, votes" (years "0" "1" [ line19; only [ 3000; 0; 0 ]; only [ 2000; 1000; 0 ] ]) "0 0 1 8000 0 3000 0 2000";
  check "as many votes" (years "0" "1" [ only [ 0; 5 ]; only [ 5; 0 ] ] |> fun _ -> years "0" "1" [ line19; only [ 3000; 0; 0 ] ]) "0 0 1 8000 0 3000";
  check "as high a score" (years "0" "0" [ only [ 0; 5; 0 ]; only [ 5; 0; 0 ] ]) "0 1 1 5 0 5";
  check "one of three missing" (years "1" "0" [ ([ 9; 1 ], [ -1; 1 ], [ 9; 1 ]) ]) "0 1 1 3";
  check "no body" "4 0 1 0" "0 -1"; check "no year" "4 0 1 1 0 0 0" "0 -1 -1 -1";
  check "lengths" "4 0 1 1 1 5 0 1 5" "10"; check "share" "4 0 1 1 1 10001 1 0 1 0" "11"; check "share -2" "4 0 1 1 1 0 1 -2 1 0" "11"; check "largest share" "4 0 1 1 1 10000 1 -1 1 0" "0 0 0 10000"

(* {1 Farthest corners} *)
let corners ?(u = e9) parts l = words [ "5"; n u; parts; outlines l ]
let second = [ [ p9 4_000_000 0; p9 5_000_000 0; p9 5_000_000 1_000_000; p9 4_000_000 1_000_000 ] ]
let () =
  check "22" (corners "0" [ q9 ]) "0 0 0 0 78000000000 13000000000 121773 1";
  check "23" (corners "0" [ q9 @ [ second ] ]) "0 0 1 1 78005000000 13000000000 312310 1";
  check "23, first" (corners "1" [ q9 @ [ second ] ]) "0 0 0 0 78000000000 13000000000 241471 1"

(* {1 Nearest water} *)
let map5 wet = words ("5 5" :: List.concat (List.init 5 (fun r -> List.init 5 (fun c -> if List.mem (r, c) wet then "3" else "1"))))
let e8 = 100_000_000
let near ?(limit = 1500) ?(need = 1) ?maps wet (x, y) =
  words [ "6"; n e8; n x; n y; n limit; n need; n (78 * e8); n (1350 * 1_000_000); "10000"; "10000"; counted (match maps with None -> [ map5 wet ] | Some m -> m) ]
let m = (7_800_025_000, 1_349_975_000)
let () =
  check "24" (near [ (2, 2) ] (7_800_021_000, 1_349_979_000)) "0 1 0 1 0 2 2 15600042000 2699958000";
  check "25" (near [ (0, 2); (2, 0) ] m) "0 2 0 1 21653 2 0 15600010000 2699950000";
  check "26" (near [ (1, 2); (2, 1); (2, 3); (3, 2) ] m) "0 2 0 1 10826 2 1 15600030000 2699950000";
  check "27" (near [] m) "0 0 0 1 -1 -1 -1 -1 -1";
  check "28" (near ~limit:30 [ (0, 0) ] m) "0 0 0 1 -1 -1 -1 -1 -1";
  check "28, limit 31" (near ~limit:31 [ (0, 0) ] m) "0 2 0 1 30959 0 0 15600010000 2699990000";
  check "29" (near [ (0, 0) ] (7_800_110_000, 1_349_890_000)) "0 2 0 1 162534 0 0 15600010000 2699990000";
  check "30" (near [ (2, 2) ] (7_800_030_000, 1_349_980_000)) "0 2 0 1 7740 2 2 15600050000 2699950000";
  check "31" (near [ (2, 3) ] (7_800_030_000, 1_349_980_000)) "0 1 0 1 0 2 3 15600060000 2699960000";
  check "reaches" (near ~limit:27 [ (2, 2) ] m) "0 1 1 1 0 2 2 15600050000 2699950000";
  check "reaches, 28 m" (near ~limit:28 [ (2, 2) ] m) "0 1 0 1 0 2 2 15600050000 2699950000";
  check "two of three" (near ~need:2 ~maps:[ map5 [ (2, 2); (2, 1) ]; map5 [ (2, 1) ]; map5 [ (0, 0) ] ] [] m) "0 2 0 1 10826 2 1 15600030000 2699950000";
  check "no row" (near ~maps:[ "0 5" ] [] m) "0 0 0 1 -1 -1 -1 -1 -1";
  check "no map" (near ~maps:[] [] m) "7"; check "other size" (near ~maps:[ "1 1 3"; "1 2 3 3" ] [] m) "8";
  check "need 2 of 1" (near ~need:2 [] m) "9"; check "need 0" (near ~need:0 [] m) "9"; check "limit" (near ~limit:10001 [] m) "4"; check "limit -1" (near ~limit:(-1) [] m) "4";
  check "point" (near [] (18_000_000_001, 0)) "5"; check "point, south" (near [] (0, -6_000_000_001)) "5"

(* {1 Watersheds}  Over kx = 108,484,539 times 1000, so that a point can be at a whole number of millimetres. *)
let kx = 108_484_539
let ux = 1000 * kx
let sheds ?(limit = 1500) u (x, y) l = words [ "7"; n u; n x; n y; n limit; outlines l ]
let () =
  let body = q (78 * ux) (13 * ux) kx in
  let at mm = ((78 * ux) + (2 * kx) + (1000 * mm), (13 * ux) + (kx / 2) + 1) in
  check "32" (sheds e9 (p9 2_000_000 500_000) [ q9 ]) "0 1 0 0 0";
  check "33" (sheds ux (at 1_500_000) [ body ]) "0 1 0 0 1500000"; check "33, not" (sheds ux (at 1_500_001) [ body ]) "0 1";
  check "34" (sheds e9 (p9 400_000 400_000) [ h9 ]) "0 1 0 0 21697";
  check "none" (sheds e9 (p9 0 0) []) "0 1";
  check "one refused" (sheds e9 (p9 0 0) [ q9; [ [ [ p9 0 0; p9 1 1 ] ] ]; q9 ]) "0 1 0 0 0 1 13 -1 2 0 0"

(* {1 Largest numbers}  Over 10^4: small pixels of 1, large ones of 3. *)
let small = "780000 135000 1 1"
let big ?(mark = "0") l = words ("1 2 780000 135000 3 3" :: mark :: l)
let largest ?(fine = "0") ?(orders = big [ "1"; "5" ]) ?(catchments = big [ "9"; "100" ]) b = words [ "3"; "10000"; fine; small; orders; catchments; "1"; b ]
let () =
  check "35" (largest "0 1 0 2") "0 0 1 9 1"; check "35, coarse" (largest ~fine:"1" "0 1 0 2") "0 0 -1 -1 -1";
  check "36" (largest "0 2 0 2 0 3") "0 0 5 100 0";
  check "37" (largest ~orders:(big ~mark:"1 5" [ "1"; "5" ]) "0 1 0 4") "0 0 -1 100 -1"; check "37, -1" (largest ~orders:(big [ "1"; "-1" ]) "0 1 0 4") "0 0 -1 100 -1";
  check "order 5 needs 144" (largest ~catchments:(big [ "0"; "144" ]) "0 1 0 3") "0 0 5 144 1"; check "143" (largest ~catchments:(big [ "0"; "143" ]) "0 1 0 3") "0 0 5 143 0";
  check "a very large order" (largest ~orders:(big [ "0"; "99999999999999999999" ]) "0 1 0 3") "0 0 99999999999999999999 100 0";
  check "outside" (largest "0 1 0 6") "0 0 -1 -1 -1"; check "outside, west" (largest "0 1 0 -1") "0 0 -1 -1 -1";
  check "coarse, a centre in the body" (largest ~fine:"1" "0 1 1 1") "0 0 1 9 1";
  check "fine for an outline" (largest ("1 " ^ outline [ [ [ (780000, 135000); (780003, 135000); (780003, 134990) ] ] ])) "0 17 -1 -1 -1";
  (* Pixels that are not square: with width and height exchanged in any of the three grids, or in the one below, the answer is another. *)
  check "width and height, section 5" "3 1000 0 0 0 2 3 2 2 0 0 2 1 0 4 5 6 7 1 4 0 0 1 2 0 1 2 3 4 1 0 1 0 1" "0 0 7 4 0";
  check "width and height, section 8" "6 1000 3 -4 0 1 0 0 2 3 1 2 2 1 1 1 3" "0 1 1 1 0 1 1 6 -8";
  check "no pixel" (largest "0 0") "0 12 -1 -1 -1"; check "0 is present" (largest ~orders:(big [ "0"; "0" ]) "0 1 0 0") "0 0 0 9 -1"; check "-2 is present" (largest ~orders:(big [ "-2"; "0" ]) "0 1 0 0") "0 0 -2 9 -1"

(* {1 What is refused} *)
let () =
  check "no part" "5 1 0 1 0" "0 12 -1 -1 -1 -1 -1 -1"; check "part without a ring" "5 1 0 1 1 0" "0 12 -1 -1 -1 -1 -1 -1"; check "two corners" "5 1 0 1 1 1 2 0 0 1 0" "0 13 -1 -1 -1 -1 -1 -1";
  check "corner" "5 1 0 1 1 1 3 180 0 181 0 180 1" "0 14 -1 -1 -1 -1 -1 -1"; check "the last corner in range" "5 1 0 1 1 1 3 179 59 180 59 180 60" "0 0 0 2 180 60 76652447 1";
  check "wide" "5 1 0 1 1 1 3 0 0 3 0 0 1" "0 15 -1 -1 -1 -1 -1 -1"; check "tall" "5 1 0 1 1 1 3 0 0 1 0 0 3" "0 15 -1 -1 -1 -1 -1 -1";
  check "no area" "5 1 0 1 1 1 3 0 0 1 1 0 0" "0 16 -1 -1 -1 -1 -1 -1"; check "a body without an area touches" "1 1 1 1 1 0 0 1 1 1 3 0 0 1 1 0 0" "0 0 1";
  check "line without a part" "1 1 1 0 1 1 1 3 0 0 1 0 0 1" "0 18 -1"; check "part without a corner" "1 1 1 1 0 1 1 1 3 0 0 1 0 0 1" "0 18 -1"; check "corner of a line" "1 1 1 1 1 0 61 1 1 1 3 0 0 1 0 0 1" "0 19 -1";
  check "the others are not affected" "5 1 0 2 0 1 1 3 0 0 1 0 0 1" "0 12 -1 -1 -1 -1 -1 -1 0 0 1 1 0 82860746 1";
  check "unit" "5 0 0 0" "3"; check "pixel" "3 1 0 0 0 0 1 0 0 0 0 1 1 0 0 0 0 0 1 1 0 0" "6";
  check "word" "5 1 0 x" "1"; check "+" "5 +1 0 0" "1"; check "-" "5 1 0 -" "1"; check "5-" "5- 1 0 0" "1"; check "empty line" "" "2"; check "kind" "8 1" "2"; check "one more" "5 1 0 0 0" "2"; check "one less" "5 1 0" "2"; check "choice" "5 1 2 0" "2";
  check "blanks" "  5\t1  0\r 0 " "0"; check "zeros in front" "005 0001 -0 00" "0";
  incr ran; if output "5 1 0 0\n\n8" <> "0\n2\n2\n" || output "" <> "" then begin incr bad; print_endline "lines" end

(* A degree to the north is 7.5 * 10^-7 mm longer than a half: far more than the 10^-9 of the bounds, so [sure] is 1. *)
let () = check "sure beside a half" "7 1000000000000 0 20080019335588 0 0" "0 1"

let () = Printf.(if Array.length Sys.argv > 1 then eprintf else printf) "%d examples, %d wrong\n" !ran !bad; if !bad > 0 then exit 1
