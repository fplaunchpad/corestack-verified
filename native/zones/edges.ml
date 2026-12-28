(* The examples of the rule, those of its section 11, and values at both ends of each range and just beyond. They are run through the
   whole program, from the characters of an input file to the lines. This is a test and no proof. *)

let failed = ref 0 and done_ = ref 0
(* The characters that are printed, cut into lines. *)
let show (r : Program.result) =
  let page = List.concat_map (fun l -> Print.line_text l []) r.output.lines in
  match List.rev (String.split_on_char '\n' (String.of_seq (Seq.map Char.chr (List.to_seq page)))) with "" :: back -> List.rev back | _ -> [ "no line feed at the end" ]
let expect name got want =
  incr done_;
  if got <> want then begin incr failed; Printf.printf "%s:\n  got  %s\n  want %s\n" name (String.concat " | " got) (String.concat " | " want) end
let run ?(inside = "") ?(maps = []) lines =
  let plan = Program.plan (String.concat "\n" lines ^ "\n") inside in Program.run inside plan maps (Fill.blank plan.places 7)

(* {1 Maps}  The columns that the rule does not give are left out of the comparison. *)
let bytes l = String.of_seq (Seq.map Char.chr (List.to_seq l))
let bodies ?(x0 = "78") ?(y0 = "13.5") ?(dx = "0.0001") ?(dy = "0.0001") ?(years = "all") ?(gap = "ignore") ?(join = "8") ?(least = "1") ?inside rows cols areas maps =
  let inside = match inside with Some i -> bytes i | None -> String.make (rows * cols) '\001' in
  run ~inside ~maps:(List.map bytes maps) ([ "bodies"; string_of_int rows; string_of_int cols; x0; y0; dx; dy; years; gap; join; least; "none" ] @ List.map string_of_int areas)
let short r = List.map (fun l -> match String.split_on_char ' ' l with "body" :: rest -> String.concat " " ("body" :: List.filteri (fun i _ -> i < 5) rest) | _ -> l) (show r)
let numbers (r : Program.result) = match r.output.numbers with Some a -> [ String.concat " " (List.map string_of_int (Iarray.to_list a)) ] | None -> [ "none" ]
let areas3 = [ 1_200_000; 1_200_001; 1_200_002 ]
let one = [ 2; 6; 6; 8; 6; 3; 6; 6; 6; 6; 6; 4 ]
let () =
  let r = bodies 3 4 areas3 [ one ] in
  expect "1" (short r) [ "accepted"; "body 0 2 2400001 78000100000 13499900000"; "body 1 1 1200002 78000350000 13499750000" ];
  expect "1, numbers" (numbers r) [ "0 -1 -1 -1 -1 0 -1 -1 -1 -1 -1 1" ];
  expect "2" (numbers (bodies ~join:"4" 3 4 areas3 [ one ])) [ "0 -1 -1 -1 -1 1 -1 -1 -1 -1 -1 2" ];
  expect "3" (numbers (bodies ~least:"2" 3 4 areas3 [ one ])) [ "0 -1 -1 -1 -1 0 -1 -1 -1 -1 -1 -1" ];
  let three = [ [ 2; 6; 6; 6 ]; [ 6; 6; 6; 6 ]; [ 6; 6; 6; 4 ] ] in
  expect "4" (numbers (bodies 1 4 [ 1_200_000 ] three)) [ "0 -1 -1 1" ];
  expect "5" (numbers (bodies ~years:"but_last" 1 4 [ 1_200_000 ] three)) [ "0 -1 -1 -1" ];
  expect "but_last with one map" (numbers (bodies ~years:"but_last" 1 4 [ 1_200_000 ] [ [ 2; 6; 6; 6 ] ])) [ "0 -1 -1 -1" ];
  let two = [ [ 2; 2 ]; [ 0; 6 ] ] in
  expect "6" (short (bodies 1 2 [ 1_200_000 ] two)) [ "accepted"; "body 0 2 2400000 78000100000 13499950000" ];
  expect "7" (numbers (bodies ~gap:"strict" 1 2 [ 1_200_000 ] two)) [ "-1 0" ];
  expect "8" (numbers (bodies ~inside:[ 1; 0; 1 ] 1 3 [ 1_200_000 ] [ [ 2; 2; 2 ] ])) [ "0 -1 1" ];
  expect "9" (show (bodies 1 4 [ 1_200_000 ] [ [ 1; 5; 6; 13 ] ])) [ "accepted" ];
  expect "13 is known, 14 and 0 are not" (numbers (bodies ~gap:"strict" 1 4 [ 1 ] [ [ 2; 2; 2; 2 ]; [ 1; 13; 14; 0 ] ])) [ "0 0 -1 -1" ];
  expect "one body around the others" (numbers (bodies 5 5 [ 1; 1; 1; 1; 1 ] [ [ 2;2;2;2;2; 2;6;6;6;2; 2;6;2;6;2; 2;6;6;6;2; 2;2;2;2;2 ] ])) [ "0 0 0 0 0 0 -1 -1 -1 0 0 -1 1 -1 0 0 -1 -1 -1 0 0 0 0 0 0" ];
  expect "a U is one body" (numbers (bodies ~join:"4" 3 3 [ 1; 1; 1 ] [ [ 2;6;3; 4;6;2; 2;2;2 ] ])) [ "0 -1 0 0 -1 0 0 0 0" ];
  expect "9, numbers" (numbers (bodies 1 4 [ 1_200_000 ] [ [ 1; 5; 6; 13 ] ])) [ "-1 -1 -1 -1" ];
  expect "whole line of a body" (show (bodies 1 1 [ 1_000_000 ] [ [ 2 ] ])) [ "accepted"; "body 0 1 1000000 78000050000 13499950000 108263497 110634813 1 26723 1 22 0 1" ];
  expect "more decimals in dy" (short (bodies ~dx:"0.001" ~dy:"0.0005" 1 1 [ 1 ] [ [ 2 ] ])) [ "accepted"; "body 0 1 1 78000500000 13499750000" ];
  (* refusals *)
  let refused name r why = expect name (show r) [ "refused " ^ why ] in
  refused "no map" (bodies 1 1 [ 1 ] []) "no_map";
  refused "short map" (bodies 1 2 [ 1 ] [ [ 2 ] ]) "do_not_fit";
  refused "second map short" (bodies 1 2 [ 1 ] [ [ 2; 2 ]; [ 2 ] ]) "do_not_fit";
  refused "short inside" (bodies ~inside:[ 1 ] 1 2 [ 1 ] [ [ 2; 2 ] ]) "do_not_fit";
  refused "areas" (bodies 1 2 [ 1; 1 ] [ [ 2; 2 ] ]) "do_not_fit";
  refused "no row" (bodies 0 1 [] [ [] ]) "do_not_fit";
  refused "50001 columns" (bodies 1 50_001 [ 1 ] [ List.init 50_001 (fun _ -> 6) ]) "do_not_fit";
  expect "50000 columns" (show (bodies 1 50_000 [ 1 ] [ List.init 50_000 (fun _ -> 6) ])) [ "accepted" ];
  refused "dx 0" (bodies ~dx:"0" 1 1 [ 1 ] [ [ 2 ] ]) "step"; refused "dy below 0" (bodies ~dy:"-1" 1 1 [ 1 ] [ [ 2 ] ]) "step";
  let edge ~x0 ~y0 = bodies ~x0 ~y0 ~dx:"1" ~dy:"1" 1 1 [ 1 ] [ [ 2 ] ] in
  expect "south-east corner" (short (edge ~x0:"179" ~y0:"-59")) [ "accepted"; "body 0 1 1 179500000000 -59500000000" ];
  expect "north-west corner" (short (edge ~x0:"-180" ~y0:"60")) [ "accepted"; "body 0 1 1 -179500000000 59500000000" ];
  List.iter (fun (x0, y0) -> refused ("beyond " ^ x0 ^ " " ^ y0) (edge ~x0 ~y0) "grid_out_of_range") [ "179.0001", "0"; "-180.0001", "0"; "0", "60.0001"; "0", "-59.0001" ];
  refused "pixel area 0" (bodies 1 1 [ 0 ] [ [ 2 ] ]) "pixel_area"; refused "pixel area" (bodies 1 1 [ 2_000_000_001 ] [ [ 2 ] ]) "pixel_area";
  expect "largest pixel" (short (bodies 1 1 [ 2_000_000_000 ] [ [ 2 ] ])) [ "accepted"; "body 0 1 2000000000 78000050000 13499950000" ];
  refused "least 0" (bodies ~least:"0" 1 1 [ 1 ] [ [ 2 ] ]) "least";
  refused "pixel area before least" (bodies ~least:"0" 1 1 [ 0 ] [ [ 2 ] ]) "pixel_area"; refused "step before range" (bodies ~dx:"-1" ~y0:"70" 1 1 [ 0 ] [ [ 2 ] ]) "step";
  refused "range before pixel area" (bodies ~y0:"70" 1 1 [ 0 ] [ [ 2 ] ]) "grid_out_of_range";
  (* section 11, point 3 *)
  expect "two degrees" (short (bodies ~dx:"1" 1 3 [ 1 ] [ [ 2; 2; 6 ] ])) [ "accepted"; "body 0 2 2 79000000000 13499950000" ];
  expect "more than two" (short (bodies ~dx:"1.0000001" 2 3 [ 1; 1 ] [ [ 2; 2; 6; 6; 6; 6 ]; [ 6; 6; 6; 6; 6; 6 ] ])) [ "accepted"; "too_wide 0 2" ];
  expect "higher than two" (short (bodies ~dy:"0.7" 3 2 [ 1; 1; 1 ] [ [ 2; 6; 2; 6; 2; 6 ] ])) [ "accepted"; "too_wide 0 3" ];
  expect "more than 10^15" (short (bodies ~dx:"0.001" ~dy:"0.001" 708 709 (List.init 708 (fun _ -> 2_000_000_000)) [ List.init (708 * 709) (fun i -> if i = 500_001 then 6 else if i < 500_001 then 2 else 6) ])) [ "accepted"; "too_large 0 500001" ];
  expect "10^15" (List.map (fun l -> String.sub l 0 (min 28 (String.length l))) (short (bodies ~dx:"0.001" ~dy:"0.001" 708 709 (List.init 708 (fun _ -> 2_000_000_000)) [ List.init (708 * 709) (fun i -> if i < 500_000 then 2 else 6) ])))
    [ "accepted"; "body 0 500000 10000000000000" ];
  expect "the others keep their numbers" (numbers (bodies ~dx:"0.7" ~join:"4" 3 3 [ 1; 1; 1 ] [ [ 2; 2; 2; 6; 6; 6; 2; 6; 2 ] ])) [ "0 0 0 -1 -1 -1 1 -1 2" ]

(* {1 Outlines} *)
let corner (x, y) = [ x; y ]
let ring l = string_of_int (List.length l) :: List.concat_map corner l
let part l = string_of_int (List.length l) :: List.concat_map ring l
let outline ?(head = [ "body"; "shape"; "none"; "-" ]) parts = head @ (string_of_int (List.length parts) :: List.concat_map part parts)
let several l = show (run ("outlines" :: string_of_int (List.length l) :: List.concat l))
let first_five l = List.map (fun l -> match String.split_on_char ' ' l with "zone" :: rest -> String.concat " " ("zone" :: List.filteri (fun i _ -> i < 5) rest) | _ -> l) l
let q = [ "78", "13"; "78.002", "13"; "78.002", "13.001"; "78", "13.001" ]
let box a b c d = [ a, b; c, b; c, d; a, d ]
let () =
  let check name parts want = expect name (first_five (several [ outline parts ])) [ "accepted"; want ] in
  let zone x y a = Printf.sprintf "zone 0 %d %d %d %d" x y a a in
  check "10" [ [ q ] ] (zone 78001000000 13000500000 240033954); check "10, the other way" [ [ List.rev q ] ] (zone 78001000000 13000500000 240033954);
  check "10, first corner repeated" [ [ q @ [ List.hd q ] ] ] (zone 78001000000 13000500000 240033954);
  check "11" [ [ q; box "78.0002" "13.0002" "78.0006" "13.0006" ] ] (zone 78001052174 13000508696 220831230);
  check "12" [ [ q ]; [ box "78.004" "13" "78.005" "13.001" ] ] (zone 78002166667 13000500000 360050931);
  check "13" [ [ [ "78", "13"; "78.001", "13"; "78", "13.001" ] ] ] (zone 78000333333 13000333333 60008528);
  check "14" [ [ [ "78", "13"; "78.001", "13"; "78.002", "13" ] ] ] "refused no_area 0";
  let eight = [ "78", "13"; "78.001", "13.001"; "78.001", "13"; "78", "13.001" ] in
  check "15" [ [ eight ] ] "refused no_area 0";
  check "16" [ [ [ "78", "13"; "78.002", "13.001"; "78.002", "13"; "78", "13.0005" ] ] ] (zone 78002000000 13000500000 60008489);
  check "section 11, 1" [ [ q ]; [ eight ] ] (zone 78001000000 13000500000 240033954);
  check "section 11, 2" [ [ [ "0", "0"; "2", "2"; "2", "0"; "0", "1.999999" ] ] ] "refused corner_out_of_range 0";
  check "section 11, 9" [ []; [ q ] ] (zone 78001000000 13000500000 240033954); check "no part" [] "refused no_area 0"; check "only an empty part" [ [] ] "refused no_area 0";
  check "two corners" [ [ [ "78", "13"; "79", "14" ] ] ] "refused few_corners 0"; check "a corner twice" [ [ [ "78", "13"; "79", "14"; "78", "13" ] ] ] "refused few_corners 0";
  check "the hole as large as the part" [ [ q; List.rev q ] ] "refused no_area 0";
  check "181 degrees" [ [ box "179.5" "0" "180.0001" "1" ] ] "refused corner_out_of_range 0"; check "61 degrees" [ [ box "0" "59" "1" "60.0001" ] ] "refused corner_out_of_range 0";
  check "2.1 degrees wide" [ [ box "0" "0" "2.0000001" "0.1" ] ] "refused too_wide 0"; check "2.1 degrees high" [ [ box "0" "0" "0.1" "2.0000001" ] ] "refused too_wide 0";
  expect "2 degrees at the corner of the range" (several [ outline ~head:[ "watershed"; "-"; "-"; "-" ] [ [ box "178" "58" "180" "60" ] ]; outline ~head:[ "watershed"; "-"; "-"; "-" ] [ [ box "-180" "-60" "-178" "-58" ] ] ])
    [ "accepted"; "centre 0 179000000000 59000000000"; "centre 1 -179000000000 -59000000000" ];
  check "area below 1" [ [ box "0" "0" "0.000000001" "0.000000001" ] ] "refused area_out_of_range 0";
  expect "section 11, 10" (several [ outline ~head:[ "watershed"; "-"; "-"; "-" ] [ [ box "0" "0" "0.0000001" "0.0000000001" ] ] ]) [ "accepted"; "centre 0 50 0" ];
  expect "others are not affected" (first_five (several [ outline [ [ eight ] ]; outline [ [ q ] ] ])) [ "accepted"; "refused no_area 0"; "zone 1 78001000000 13000500000 240033954 240033954" ];
  expect "whole line of an outline" (several [ outline ~head:[ "body"; "shape"; "whole"; "-" ] [ [ q ] ] ]) [ "accepted"; "zone 0 78001000000 13000500000 240033954 240033954 108484539 110630490 1 625000 1 12272 0 1" ];
  check "two holes" [ [ q; box "78.0002" "13.0002" "78.0006" "13.0006"; box "78.001" "13.0002" "78.0014" "13.0006" ] ] (zone 78001038095 13000519048 201628507);
  check "too wide before no area" [ [ box "0" "0" "0" "3" ] ] "refused too_wide 0"; check "out of range before too wide" [ [ box "0" "0" "0" "61" ] ] "refused corner_out_of_range 0";
  check "few corners before out of range" [ [ [ "0", "0"; "0", "61" ] ] ] "refused few_corners 0";
  expect "scales of the latitude of an outline" (several [ outline [ [ box "78" "13" "78.5" "13.000001931" ] ] ]) [ "accepted"; "zone 0 78250000000 13000000966 115876618 115876618 108484755 110630486 1 526544 1 8710 0 1" ];
  (* stored areas *)
  let stored ?(prefer = "stored") text = List.nth (String.split_on_char ' ' (List.nth (several [ outline ~head:[ "body"; prefer; "none"; "=" ^ text ] [ [ q ] ] ]) 1)) 5 in
  let shape = "240033954" in
  List.iter (fun (text, want) -> expect ("stored " ^ text) [ stored text ] [ want ])
    [ "0.5222651771", "52226518"; "0.000000005", "1"; "0.000000004", shape; "N/A", shape; "", shape; "0", shape; "-1", shape; "1,2", shape; "nan", shape; "inf", shape; "1e-3", "100000";
      "  1  ", "100000000"; "+1.", "100000000"; ".5", "50000000"; ".", shape; "1E+2", "10000000000"; "1e", shape; "1e+", shape; "e1", shape; "1.2.3", shape; "1 2", shape; "0.123456785", "12345679"; "0x10", shape;
      "1_0", shape; "10000000", "1000000000000000"; String.make 39 ' ' ^ "1", "100000000"; String.make 40 ' ' ^ "1", shape; "0.00000000000000000000000000000000000001", shape; "1e-99999999999999999999999999999999999999", shape;
      "0e99999999999999999999999999999999999999", shape ];
  expect "shape is preferred" [ stored ~prefer:"shape" "0.5" ] [ shape ];
  let odd text = several [ outline ~head:[ "body"; "stored"; "none"; "=" ^ text ] [ [ q ] ] ] in
  expect "stored, above 10^15" (odd "10000000.00000001") [ "accepted"; "refused area_out_of_range 0" ]; expect "stored, far above" (odd "1e99999999999999999999") [ "accepted"; "refused area_out_of_range 0" ];
  expect "section 11, 5" (List.map (fun l -> String.sub l 0 6) (several [ outline ~head:[ "body"; "stored"; "none"; "=1" ] [ [ box "0" "0" "0.000000001" "0.000000001" ] ] ])) [ "accept"; "zone 0" ]

(* {1 Zones} *)
let circle ?(round = "none") ?(x = "78001000000") ?(y = "13000500000") ?(points = []) area =
  show (run ([ "circle"; x; y; area; round; string_of_int (List.length points) ] @ List.concat_map corner points))
let () =
  List.iter (fun (area, none, second, whole, beyond) ->
    List.iter (fun (round, (r, z), beyond) ->
      expect (area ^ " " ^ round) (List.map (fun l -> String.concat " " (List.filteri (fun i _ -> i <> 1 && i <> 2 && (i <> 7 || beyond <> None)) (String.split_on_char ' ' l))) [ List.hd (circle ~round area) ])
        [ Printf.sprintf "circle 1 %d 1 %d%s 1" r z (match beyond with Some b -> if b then " 1" else " 0" | None -> "") ])
      [ "none", none, Some beyond; "second", second, None; "whole", whole, None ])
    [ "1", (3595, 0), (3591, 0), (4000, 1), false; "970000", (26087, 21), (26079, 21), (26000, 21), false; "10000000", (143551, 647), (143983, 651), (144000, 651), false;
      "19317544", (244868, 1884), (245365, 1891), (245000, 1886), false; "19340929", (245273, 1890), (244856, 1884), (245000, 1886), false; "20000000", (256826, 2072), (256866, 2073), (257000, 2075), false;
      "100000000", (506831, 8070), (507000, 8075), (507000, 8075), false; "5000000000", (1047823, 34493), (1048000, 34504), (1048000, 34504), false;
      "61400000000", (1398811, 61471), (1399000, 61487), (1399000, 61487), false; "61500000000", (1399038, 61491), (1399000, 61487), (1399000, 61487), true;
      "1000000000000000", (2756533, 238713), (2757000, 238794), (2757000, 238794), true ];
  expect "area 0" (circle "0") [ "refused area_out_of_range" ]; expect "area above 10^15" (circle "1000000000000001") [ "refused area_out_of_range" ];
  expect "centre" (circle ~y:"60000000001" "1") [ "refused centre_out_of_range" ]; expect "centre, west" (circle ~x:"-180000000001" "1") [ "refused centre_out_of_range" ];
  List.iter (fun (y, kx, ky) -> expect ("scales at " ^ y) (List.map (fun l -> String.concat " " (List.filteri (fun i _ -> i < 4) (String.split_on_char ' ' l))) [ List.hd (circle ~y "1") ]) [ Printf.sprintf "circle %d %d 1" kx ky ])
    [ "0", 111319491, 110574276; "13500000000", 108263475, 110634813; "-13500000000", 108263475, 110634813; "28600000000", 97811668, 110829194; "60000000000", 55800002, 111412287; "-60000000000", 55800002, 111412287; "13000500000", 108484539, 110630490 ];
  let s = Zone.scales 13_000_500_000Z in
  let inside r x y = Zone_spec.in_zone s 78_001_000_000Z 13_000_500_000Z r 10_000Z x y in
  let yes b = [ string_of_bool b ] in
  expect "31" (yes (inside 110_630Z 780_010Z 130_015Z)) [ "false" ]; expect "31, one more" (yes (inside 110_631Z 780_010Z 130_015Z)) [ "true" ];
  expect "31, on the circle" (yes (inside 110_630_490Z 780_010Z 140_005Z)) [ "true" ]; expect "31, one less" (yes (inside 110_630_489Z 780_010Z 140_005Z)) [ "false" ];
  (* 3 mm to the east and 4 mm to the north, and the other way round to the west and the south. *)
  let u = Bigint.mul s.east s.north in let near r e n = Zone_spec.in_zone s 78_000_000_000Z 13_000_500_000Z r (Bigint.mul 10_000Z u) (Bigint.mul 10_000Z (Bigint.add (Bigint.mul 78Z u) (Bigint.mul e s.north))) (Bigint.add (Bigint.mul 130_005Z u) (Bigint.mul 10_000Z (Bigint.mul n s.east))) in
  expect "off the axes, on the circle" (yes (near 5Z 3Z 4Z) @ yes (near 5Z (-4Z) (-3Z))) [ "true"; "true" ]; expect "off the axes, outside" (yes (near 4Z 3Z 4Z) @ yes (near 5Z 4Z 4Z) @ yes (near 5Z (-4Z) 4Z)) [ "false"; "false"; "false" ];
  expect "beyond, whole" (circle ~x:"0" ~y:"0" ~round:"whole" "61487500000") [ "circle 111319491 110574276 1 1399000 1 61487 1 1"; "inside" ];
  expect "off the axes" (List.tl (circle ~x:"78000000000" ~y:"13000000000" ~points:[ "78.004204719", "13.004123166"; "78.003", "13.003"; "78.0000000000000000000000001", "13" ] "100000000")) [ "inside 0 1 1" ];
  expect "points" (List.tl (circle ~points:[ "78.001", "13.0005"; "78.001", "13.005"; "78.001", "13.0051"; "78.0056", "13.0005"; "78.0057", "13.0005" ] "100000000")) [ "inside 1 1 0 1 0" ]

(* {1 Windows} *)
let date d = if d = "" then [ "none"; "none"; "none" ] else String.split_on_char '-' d
let window ?(y1 = "none") ?(y2 = "none") a b partly = show (run (("window" :: date a) @ (y1 :: date b) @ [ y2; partly ]))
let () =
  let check name a b (accept, whole, refuse) = expect (name ^ " accept") (window a b "accept") [ accept ]; expect (name ^ " whole") (window a b "whole") [ whole ]; expect (name ^ " refuse") (window a b "refuse") [ refuse ] in
  let no_year = "refused no_full_year" and not_full = "refused not_full_years" and after = "refused first_after_last" in
  check "32" "2017-07-01" "2018-06-30" ("years 2017 2017", "years 2017 2017", "years 2017 2017"); check "33" "2018-06-30" "2018-07-01" ("years 2017 2018", no_year, not_full);
  check "34" "2017-07-01" "2017-07-01" ("years 2017 2017", no_year, not_full); check "35" "2017-08-01" "2020-06-29" ("years 2017 2019", "years 2018 2018", not_full);
  check "36" "2018-07-01" "2018-06-30" (after, after, after);
  let bad = "refused not_a_date" in
  List.iter (fun d -> expect d (window d "9999-12-31" "accept") [ bad ]) [ "2019-02-29"; "1900-02-29"; "2019-04-31"; "2019-13-01"; "2019-00-01"; "2019-01-00"; "2019-01-32"; "0-07-01"; "10000-01-01" ];
  expect "2000-02-29" (window "2000-02-29" "2000-02-29" "accept") [ "years 1999 1999" ]; expect "both ends" (window "1-01-01" "9999-12-31" "accept") [ "years 0 9999" ];
  expect "years" (window ~y1:"2017" ~y2:"2019" "" "" "refuse") [ "years 2017 2019" ]; expect "year 9999" (window ~y1:"9998" ~y2:"9999" "" "" "accept") [ bad ];
  expect "section 11, 6" (window ~y1:"zero" ~y2:"-5" "2017-07-01" "2018-06-30" "refuse") [ "years 2017 2017" ];
  expect "no end" (window ~y1:"2017" "" "" "accept") [ "refused missing_end" ]; expect "no begin" (window "" "2018-06-30" "accept") [ "refused missing_end" ];
  expect "not a file" (show (run [ "bodies"; "x" ])) [ "unreadable" ];
  Printf.printf "%d examples, %d wrong\n" !done_ !failed; if !failed > 0 then exit 1
